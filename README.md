# UnramifiedOrders

Two ways in which unramified maps preserve orders. The local results use general commutative rings. The global results use rings of integers of number fields.

## Ideal powers

Let K → L be an extension of number fields. Assume that for every nonzero maximal ideal p of the ring of integers of K and every maximal ideal P above p, the ramification index is 1. This includes primes above 2. There is no condition at infinity and no Galois assumption.

For any integral ideal I of the base ring and every positive natural number n,

$$
I\mathcal O_L = J^n \text{ for some ideal }J
\quad\Longleftrightarrow\quad
I = H^n \text{ for some ideal }H .
$$

[Squares](UnramifiedOrders/Squares.lean) computes the multiplicity of P using the tower formula and gives the original square and norm statements. [The main module](UnramifiedOrders.lean) uses the same calculation for arbitrary positive exponents. For each factor p of a nonzero I, choose a prime P above it. The multiplicity at p is divisible by n. Dividing all multiplicities by n produces H. The zero ideal is handled separately.

If an algebraic integer becomes an nth power, the absolute value of its integer norm is an nth power in ℕ. The proof descends the principal ideal. Neither principality of H nor an nth root of the original element in K is asserted. The rational square statement requires a positive rational norm.

## Local valuations

[Local](UnramifiedOrders/Local.lean) starts with a discrete valuation ring R, a local commutative ring S and a local homomorphism R → S. The algebra is essentially of finite type, formally unramified and flat. An image of a uniformizer generates the maximal ideal, and flatness makes it a non-zero-divisor. The proof derives that S is a domain and a discrete valuation ring. The normalized additive valuation of each element of R is preserved, including at zero. These are local results with their own hypotheses. The global ideal proof uses factorization directly.

## Scope of the two arguments

The global assumption `FiniteUnramified` is phrased entirely in terms of ideal ramification indices. No equivalence between that predicate and the hypotheses of the local result is needed or proved. In `absolute_norm_power` the exponent n must be positive. The absolute norm and its natural number root may both be zero. In `positive_norm_square` the positivity assumption is on the norm to ℚ, not on a chosen embedding of the element.

## Example

```lean
import UnramifiedOrders

open scoped NumberField
open UnramifiedOrders

example (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (hu : FiniteUnramified K L) (I : Ideal (𝓞 K)) (J : Ideal (𝓞 L))
    (h : I.map (algebraMap (𝓞 K) (𝓞 L)) = J ^ 3) :
    ∃ H : Ideal (𝓞 K), I = H ^ 3 :=
  ideal_power_descent K L hu (by decide) I J h
```

## Related work

See the Stacks Project on [extensions of discrete valuation rings](https://stacks.math.columbia.edu/tag/0EXQ) and [unramified maps at a prime](https://stacks.math.columbia.edu/tag/00UW). The two proofs use Mathlib's [maximal ideal identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Unramified/LocalRing.lean#L87) and [tower law for ramification indices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/RamificationInertia/Ramification.lean#L397), respectively. The [FltRegular development in Lean Pool](https://github.com/LeanPool/lean-pool/blob/29f0f1ef24a2f179d87623622d46b81804752e74/LeanPool/FltRegular/NumberTheory/Unramified.lean#L46) treats extension after contraction of invariant ideals under Galois and unramified hypotheses. Here the input is an ideal of the base and the property being reflected is having an ideal root.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 17 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library was extracted from earlier Lean proofs and adapted for independent use with Mathlib. The novelty of this formalization has not yet been established.

OpenAI Codex assisted with proof engineering, extraction, documentation and verification. Earlier project records also indicate assistance from Astra. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **UnramifiedOrders**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
