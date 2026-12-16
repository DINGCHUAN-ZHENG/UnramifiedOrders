#!/usr/bin/env python3
"""Audit a reviewed checkout with the pinned Lean toolchain and Git dependencies."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
BUILD = ROOT / '.lake/build/lib/lean'
SCRIPT = Path('scripts/audit.py')
CONFIG = Path('scripts/declarations.json')
LOCK = Path('scripts/reviewed.json')
METADATA = ('LICENSE', 'CITATION.cff', '.github/workflows/verify.yml',
            '.gitignore', '.gitattributes')
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}
LEAN = ['lean', '-j1', '-M6144']
FORBIDDEN = re.compile(
    r'\b(?:sorry|sorryAx|admit|proof_wanted|axiom|axioms|native_decide|unsafe|partial|initialize|'
    r'builtin_initialize|extern|implemented_by|run_tac|run_cmd|run_elab|macro|elab|'
    r'meta|set_option|ofReduceBool|ofReduceNat|addDecl|mkSorry)\b|'
    r'\+\s*native\b|^\s*#(?:eval|run|statesearch)', re.M)


class Rejected(Exception):
    pass


def require(ok, message):
    if not ok:
        raise Rejected(message)


def run(args, *, cwd=ROOT, env=None, failure=None):
    print('+', *map(str, args), flush=True)
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, encoding='utf-8')
    print(p.stdout, end='', flush=True)
    print('exit', p.returncode, flush=True)
    if failure is None:
        require(p.returncode == 0, f'command failed: {args[0]} ({p.returncode})')
    else:
        require(p.returncode == 1 and all(s in p.stdout for s in failure),
                f'expected exit 1 and diagnostic {failure}')
        print('EXPECTED_FAILURE', *failure)
    return p.stdout


def digest(p):
    require(p.is_file() and not p.is_symlink(), f'invalid file {p}')
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inputs():
    cfg = json.loads(CONFIG.read_text(encoding='utf-8'))
    name = cfg['name']
    require(re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', name), 'invalid root')
    for key in ['modules', 'core']:
        values = cfg[key]
        require(isinstance(values, list) and values and len(set(values)) == len(values),
                'empty or duplicate '+key)
    require(name in cfg['modules'] and all(
        re.fullmatch(name + r'(?:\.[A-Za-z][A-Za-z0-9]*)*', m) for m in cfg['modules']),
        'invalid modules')
    require(all(all(k.isidentifier() for k in n.split('.')) for n in cfg['core']) and cfg['mutate'] in cfg['core'],
            'invalid core target')
    expected = {Path(*m.split('.')).with_suffix('.lean'): m for m in cfg['modules']}
    found = set()

    def fail(exc):
        raise exc

    for base, dirs, files in os.walk(ROOT, onerror=fail):
        base = Path(base)
        if base == ROOT:
            dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
        for n in dirs + files:
            p = base/n
            require(not p.is_symlink(), 'unexpected link '+str(p))
        for f in files:
            require('.olean' not in f and not f.endswith(('.ilean', '.ir')), 'stray output '+f)
            if f.endswith('.lean'):
                found.add((base/f).relative_to(ROOT))
    require(found == set(expected), 'module inventory mismatch '+str(found ^ set(expected)))
    for path, mod in expected.items():
        bad = FORBIDDEN.search(path.read_text(encoding='utf-8'))
        if bad:
            raise Rejected(f'prohibited syntax in {mod}: {bad.group().strip()}')
    # Review pins detect drift. The Git commit remains the external trust anchor.
    lock = json.loads(LOCK.read_text(encoding='utf-8'))
    required = found | set(map(Path, METADATA)) | {CONFIG, Path('lakefile.toml'), Path('lean-toolchain'),
                        Path('lake-manifest.json'), Path('scripts/Inspect.lean.in'),
                        Path('scripts/audit.py'), Path('README.md')}
    require(set(lock) == {p.as_posix() for p in required}, 'invalid review inventory')
    for f in sorted(required):
        require(digest(f) == lock[f.as_posix()], f'review digest mismatch: {f}')
    return cfg


def packages(existing_only=False):
    for entry in json.loads(Path('lake-manifest.json').read_text())['packages']:
        p = ROOT/'.lake/packages'/entry['name']
        if existing_only and not p.exists():
            continue
        require(entry['type'] == 'git' and (p/'.git').exists(), 'missing package '+str(p))
        git = ['git', '--no-optional-locks', '-C', str(p)]
        rev = run(git+['rev-parse', 'HEAD']).strip()
        require(rev == entry['rev'], 'unexpected dependency revision '+entry['name'])
        status = run(git+['status', '--porcelain', '--untracked-files=normal'])
        require(not status.strip(), 'dirty dependency '+entry['name'])


def objects(cfg, build=BUILD):
    expected = set()
    for m in cfg['modules']:
        prefix = build / Path(*m.split('.'))
        for suffix in ['.olean', '.olean.server', '.olean.private']:
            obj = prefix.with_suffix(suffix)
            require(obj.is_file() and not obj.is_symlink() and obj.stat().st_size > 0,
                    'missing object '+str(obj))
            expected.add(obj)
            print('OBJECT', m, suffix, digest(obj))
    require(set(build.rglob('*.olean*')) - set(build.rglob('*.hash')) == expected,
            'unexpected object inventory')


def axiom_policy(log, targets):
    for name in targets:
        pattern = r"^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$"
        hits = list(re.finditer(pattern, log, re.M))
        require(len(hits) == 1, 'missing or duplicate axiom report for '+name)
        deps = {a.strip() for a in (hits[0][1] or '').split(',') if a.strip()}
        require(deps <= ALLOWED, 'unexpected axiom for '+name+' '+repr(sorted(deps-ALLOWED)))


def inspect(cfg):
    name = cfg['name']
    core = [name+'.'+n for n in cfg['core']]
    objects(cfg)
    with tempfile.TemporaryDirectory(dir=ROOT/'.lake') as tmp:
        driver = Path(tmp)/'Inspect.lean'
        driver.write_text(Path('scripts/Inspect.lean.in').read_text().replace('@ROOT@', name))
        log = run(LEAN+[driver])
        modules = re.findall(r'^MODULE (\S+) (\d+)$', log, re.M)
        require(sorted(m for m, _ in modules) == sorted(cfg['modules']), 'unreachable module')
        owners = re.findall(r'^OWNED (\S+) (.+)$', log, re.M)
        for m, count in modules:
            require(int(count) > 0 and sum(a == m for a, _ in owners) == int(count),
                    'wrong declaration count '+m)
        require(set(core) <= {n for _, n in owners}, 'core declaration outside project')
        require(len(re.findall(r'^CLOSURE_OK '+str(len(owners))+r' \d+$', log, re.M)) == 1,
                'missing closure check')
        p = Path(tmp)/'Statements.lean'
        t = ['import '+name, 'set_option pp.universes true', 'set_option pp.fullNames true',
             'set_option pp.explicit true', 'set_option pp.proofs true',
             'set_option format.width 160', 'set_option pp.maxSteps 1000000']
        for n in core:
            t += ['#check @'+n, 'set_option pp.universes false in\n#print axioms '+n]
        p.write_text('\n'.join(t)+'\n')
        statements = run(LEAN+[p])
        axiom_policy(statements, core)
        require('sorryAx' not in statements and 'declaration uses ' not in statements,
                'untrusted dependency')
        snippets = re.findall(r'^```lean\n(.*?)^```$', Path('README.md').read_text(), re.M | re.S)
        require(snippets, 'no Lean examples')
        for code in snippets:
            p.write_text(code)
            run(LEAN+[p])
        for m in sorted(cfg['modules']):
            driver = ('import LeanChecker\n#eval do\n'
                      f'  replayFromImports "{m}".toName\n'
                      f'  IO.println "REPLAY_OK {m}"\n')
            p = Path(tmp)/'Replay.lean'
            p.write_text(driver)
            print(driver, flush=True)
            replay = run(LEAN+[p])
            require(replay.splitlines().count('REPLAY_OK '+m) == 1, 'missing replay result '+m)
    print('INSPECTION_OK', name, len(core))


def audit(cfg, fresh):
    require(not BUILD.exists(), 'use a fresh checkout without project build outputs')
    version = run(['lean', '--version'])
    require('version '+cfg['version']+',' in version and cfg['commit'] in version,
            'Lean toolchain mismatch')
    packages(existing_only=True)
    run(['lake', 'build'])
    packages()
    report = run(['lake', 'env', sys.executable, str(SCRIPT), '--inspect'])
    require(report.splitlines().count(f"INSPECTION_OK {cfg['name']} {len(cfg['core'])}") == 1,
            'missing inspection receipt')
    if fresh:
        run(['lake', 'env', 'leanchecker', '-v', '--fresh', cfg['name']])
    print('PASS: build, reachability, types, axiom policy, examples and module replay')


def negative(cfg):
    """Invoke the CLI on isolated mutations, and check the reasons for failure."""
    name, target = cfg['name'], cfg['mutate']
    objects(cfg)
    # Exercise actual object membership separately from the manifest digests.
    try:
        inspect(dict(cfg, core=cfg['core'] + ['missingAuditDeclaration']))
    except Rejected as e:
        require(str(e) == 'core declaration outside project', str(e))
        print('EXPECTED_FAILURE', e)
    else:
        raise Rejected('nonexistent declaration accepted')
    with tempfile.TemporaryDirectory(dir=ROOT/'.lake') as tmp:
        base = Path(tmp)
        tree = base/'copy'
        tree.mkdir()
        for f in (name+'.lean', 'README.md', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
            shutil.copy2(ROOT/f, tree/f)
        for d in (name, 'scripts'):
            shutil.copytree(ROOT/d, tree/d)
        (tree/'.lake').mkdir()
        (tree/'.lake/packages').symlink_to((ROOT/'.lake/packages').resolve(), target_is_directory=True)
        for f in METADATA:
            (tree/f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT/f, tree/f)
        main = tree/(name+'.lean')
        source = main.read_text()
        cli = [sys.executable, str(SCRIPT)]
        name_full = name+'.'+target

        def reject(*messages, env=None):
            run(cli, cwd=tree, env=env, failure=messages)

        def syntax(token):
            reject('REJECTED: prohibited syntax in '+name+': '+token+'\n')

        # Positive baseline. Probe commands themselves never enter the source scan.
        run(LEAN+[main.name], cwd=tree)
        # Exercise the same inventory check on a private copy of the object files.
        scratch = base/'objects'
        shutil.copytree(BUILD, scratch)
        objects(cfg, scratch)

        def reject_inventory(reason):
            try:
                objects(cfg, scratch)
            except Rejected as e:
                require(str(e).startswith(reason), str(e))
                print('EXPECTED_FAILURE', e)
            else:
                raise Rejected('incomplete or extra objects accepted')

        part = scratch/(name+'.olean.private')
        part.unlink()
        reject_inventory('missing object '+str(part))
        shutil.copy2(BUILD/part.name, part)
        shutil.copy2(part, scratch/'Unlisted.olean')
        reject_inventory('unexpected object inventory')

        # Changing publication metadata must not trigger a build.
        for f in ('CITATION.cff', '.github/workflows/verify.yml'):
            with (tree/f).open('ab') as stream:
                stream.write(b'\n')
            reject('review digest mismatch: '+f)
            shutil.copy2(ROOT/f, tree/f)

        orphan = tree/'Unimported.lean'
        orphan.write_text('theorem hidden : False := True.intro\n')
        reject('module inventory mismatch', 'Unimported.lean')
        orphan.unlink()
        for core in [[], cfg['core'][:-1], cfg['core']+[target]]:
            (tree/CONFIG).write_text(json.dumps(dict(cfg, core=core)))
            if not core or len(core) != len(set(core)):
                reject('empty or duplicate core')
            elif target in core:
                reject('review digest mismatch: scripts/declarations.json')
            else:
                reject('invalid core target')
        shutil.copy2(CONFIG, tree/CONFIG)
        start = source.index('theorem '+target)
        header = source[start:source.index(':= by', start)]
        for token, extra, proof, dep in [
                ('sorry', '', 'by sorry', 'sorryAx'),
                ('axiom', 'axiom auditFault : False\n', 'by exact False.elim auditFault', 'auditFault')]:
            mutant = source[:start]+extra+header+':= '+proof+'\nend '+name+'\n'
            main.write_text(mutant)
            syntax(token)
            main.write_text(mutant+'\n#print axioms '+name_full+'\n')
            log = run(LEAN+[main.name], cwd=tree)
            try:
                axiom_policy(log, [name_full])
            except Rejected as e:
                require('unexpected axiom for '+name_full in str(e) and dep in str(e), str(e))
                print('EXPECTED_FAILURE', e)
            else:
                raise Rejected('injected dependency passed: '+dep)
        main.write_text(source+'\nexample : 0 = (1 : Nat) := by rfl\n')
        reject('review digest mismatch: '+main.name)
        run(LEAN+[main.name], cwd=tree,
            failure=[main.name+':'+str(source.count('\n')+2)+':', 'Tactic `rfl` failed', '⊢ 0 = 1'])
        for token, code in [('native_decide', 'example : True := by native_decide'),
                            ('+native', 'theorem auxProof : True := by decide +native'),
                            ('unsafe', 'unsafe def identityControl (n : Nat) : Nat := n'),
                            ('partial', 'partial def loop (n : Nat) : Nat := loop n')]:
            main.write_text(source+'\n'+code+'\n')
            syntax(token)
        main.write_text(source)
        shims = base/'bin'
        shims.mkdir()
        shim = shims/'lake'
        shim.write_text('#!/bin/sh\necho audit-child-exit-73\nexit 73\n')
        shim.chmod(0o755)
        reject('audit-child-exit-73', 'command failed: lake (73)',
               env=dict(os.environ, PATH=str(shims)+os.pathsep+os.environ['PATH']))

        # Separately test the compiled-object policy without using the syntax guard
        # or review pins. This auxiliary theorem has its own native trust axiom.
        out = tree/'.lake/build/lib/lean'
        out.mkdir(parents=True)
        aux = tree/'ControlNative.lean'
        aux.write_text('module\npublic section\ntheorem auxProof : True := by decide +native\n')
        run(LEAN+['-o', out/'ControlNative.olean', aux.name], cwd=tree)
        driver = tree/'Check.lean'
        driver.write_text(Path('scripts/Inspect.lean.in').read_text().replace('@ROOT@', 'ControlNative'))
        env = dict(os.environ, LEAN_PATH=str(out)+os.pathsep+os.environ['LEAN_PATH'])
        run(LEAN+[driver.name], cwd=tree, env=env, failure=['local axiom', 'auxProof', '_native'])

        # A compiled control tests the declaration flags without the source guard.
        partial = tree/'ControlPartial.lean'
        partial.write_text('module\npublic section\npartial def partialLoop (n : Nat) : Nat := partialLoop n\n')
        run(LEAN+['-o', out/'ControlPartial.olean', partial.name], cwd=tree)
        driver.write_text(Path('scripts/Inspect.lean.in').read_text().replace('@ROOT@', 'ControlPartial'))
        run(LEAN+[driver.name], cwd=tree, env=env,
            failure=['partial declaration partialLoop'])

        # Check the other declaration flag on an independent, nonrecursive definition.
        unsafe = tree/'ControlUnsafe.lean'
        unsafe.write_text('module\npublic section\nunsafe def unsafeControl (n : Nat) : Nat := n\n')
        run(LEAN+['-o', out/'ControlUnsafe.olean', unsafe.name], cwd=tree)
        driver.write_text(Path('scripts/Inspect.lean.in').read_text().replace('@ROOT@', 'ControlUnsafe'))
        run(LEAN+[driver.name], cwd=tree, env=env, failure=['unsafe declaration unsafeControl'])
    print('PASS: negative controls')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    gr = ap.add_mutually_exclusive_group()
    gr.add_argument('--inspect', action='store_true', help=argparse.SUPPRESS)
    gr.add_argument('--negative', action='store_true', help='run in lake env after a successful audit')
    gr.add_argument('--fresh', action='store_true', help='also request a fresh replay of transitive imports')
    args = ap.parse_args()
    try:
        cfg = inputs()
        if args.inspect:
            inspect(cfg)
        elif args.negative:
            negative(cfg)
        else:
            audit(cfg, args.fresh)
    except (Rejected, OSError, ValueError, KeyError) as e:
        print('REJECTED:', e, file=sys.stderr)
        sys.exit(1)
