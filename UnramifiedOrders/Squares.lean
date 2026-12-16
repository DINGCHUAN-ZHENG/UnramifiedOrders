/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Descent of ideal squares through an everywhere finitely unramified extension
of number fields. The ramification indices are computed from actual extended
prime ideals in the rings of integers. -/
@[expose] public section
noncomputable section
open scoped NumberField
open Ideal UniqueFactorizationMonoid
namespace UnramifiedOrders

/-- At every nonzero prime and every prime above it the ideal-theoretic
ramification index is one, including above 2. -/
def FiniteUnramified (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Prop :=
  ∀ (p : Ideal (𝓞 K)) (P : Ideal (𝓞 L)), p.IsMaximal → p≠⊥ → P.IsMaximal → P.LiesOver p →
    ramificationIdx' p P = 1

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

open scoped Classical in
/-- Finite-prime orders of an ideal agree before and after extension at
unramified primes, even when the ideal itself has repeated prime factors. -/
theorem extended_order {I p : Ideal (𝓞 K)} {P : Ideal (𝓞 L)} (hI : I≠⊥) (hp : p≠⊥)
    [hpmax : p.IsMaximal] [hPmax : P.IsMaximal] [hov : P.LiesOver p] (hu : FiniteUnramified K L) :
    (normalizedFactors (I.map (algebraMap (𝓞 K) (𝓞 L)))).count P = (normalizedFactors I).count p := by
  classical
  let g := algebraMap (𝓞 K) (𝓞 L)
  have hpmap : p.map g ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
  have himap : I.map g ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hI
  have hle : p.map g ≤ P := Ideal.map_le_iff_le_comap.mpr ((P.over_def p).le)
  have hp' : P≠⊥ := ne_bot_of_le_ne_bot hpmap hle
  have h := Ideal.ramificationIdx'_algebra_tower (R := 𝓞 K) (S := 𝓞 K) (T := 𝓞 L)
    (p := I) (P := p) (Q := P) hpmap himap hle
  rw [IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count himap hPmax.isPrime hp',
    hu p P hpmax hp hPmax hov, mul_one,
    IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count (by simpa using hI) hpmax.isPrime hp,
    Algebra.algebraMap_self, Ideal.map_id] at h
  exact h

open scoped Classical in
/-- If the extension of I is a square, every prime in the factorization
of I has an even multiplicity. The lift P|p is obtained by lying over. -/
theorem even_ideal_order (hu : FiniteUnramified K L) {I : Ideal (𝓞 K)} (hI : I≠⊥)
    {J : Ideal (𝓞 L)} (hJ : I.map (algebraMap (𝓞 K) (𝓞 L)) = J^2)
    (p : Ideal (𝓞 K)) (hp : p ∈ normalizedFactors I) : Even ((normalizedFactors I).count p) := by
  classical
  have pr := (Ideal.mem_normalizedFactors_iff hI).mp hp
  have h0 : p≠⊥ := ne_bot_of_le_ne_bot hI pr.2
  let _ : p.IsMaximal := pr.1.isMaximal h0
  obtain ⟨P,hP,hlying⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  let _ := hP
  let _ := hlying
  rw [← extended_order K L (P:=P) hI h0 hu,hJ,normalizedFactors_pow,Multiset.count_nsmul]
  exact even_two_mul _

theorem ideal_square_descent (hu : FiniteUnramified K L) (I : Ideal (𝓞 K)) (J : Ideal (𝓞 L))
    (hJ : I.map (algebraMap (𝓞 K) (𝓞 L)) = J^2) : ∃ H : Ideal (𝓞 K), I=H^2 := by
  classical
  by_cases hI : I=⊥
  · exact ⟨0,by rw [hI,zero_pow (by decide)];rfl⟩
  let f := normalizedFactors I
  refine ⟨∏ p∈f.toFinset, p^(f.count p/2),?_⟩
  conv_lhs => rw [←prod_normalizedFactors_eq_self hI,Finset.prod_multiset_count]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨m,hm⟩ := even_ideal_order K L hu hI hJ p (Multiset.mem_toFinset.mp hp)
  change f.count p=m+m at hm
  rw [←pow_mul]
  congr 1
  change f.count p = f.count p/2*2
  omega

theorem principal_square_descent (hu : FiniteUnramified K L) (a : 𝓞 K) (b : 𝓞 L)
    (hsq : algebraMap (𝓞 K) (𝓞 L) a = b^2) :
    ∃ J : Ideal (𝓞 K), Ideal.span {a}=J^2 := by
  apply ideal_square_descent K L hu _ (Ideal.span {b})
  rw [Ideal.map_span,Set.image_singleton,hsq,Ideal.span_singleton_pow]

theorem absolute_norm_square (hu : FiniteUnramified K L) (a : 𝓞 K) (b : 𝓞 L)
    (hsq : algebraMap (𝓞 K) (𝓞 L) a=b^2) :
    ∃ q : ℕ, (Algebra.norm ℤ a).natAbs = q^2 := by
  obtain ⟨J,h⟩ := principal_square_descent K L hu a b hsq
  exact ⟨Ideal.absNorm J,by rw [← Ideal.absNorm_span_singleton,h,map_pow]⟩

/-- This version uses only a positive rational norm, the sign condition that
total positivity supplies in the application to the real quadratic base. -/
theorem positive_norm_square (hu : FiniteUnramified K L) (a : 𝓞 K) (b : 𝓞 L)
    (hsq : algebraMap (𝓞 K) (𝓞 L) a=b^2) (hpos : 0 < Algebra.norm ℚ (a:K)) :
    ∃ q : ℚ, 0<q ∧ Algebra.norm ℚ (a:K) = q^2 := by
  obtain ⟨q,hq⟩ := absolute_norm_square K L hu a b hsq
  rw [←Algebra.coe_norm_int] at hpos ⊢
  have hi : 0 < Algebra.norm ℤ a := by exact_mod_cast hpos
  have hcast := congrArg (fun n : ℕ => (n:ℤ)) hq
  simp only [Int.natCast_pow,Int.natCast_natAbs,abs_of_pos hi] at hcast
  refine ⟨q,?_,by exact_mod_cast hcast⟩
  have h : 0<q := by
    by_contra! hn
    have eq : q=0 := Nat.eq_zero_of_le_zero hn
    have bad : Algebra.norm ℤ a=0 := by simpa [eq] using hcast
    exact hi.ne' bad
  exact_mod_cast h

end UnramifiedOrders
