/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import UnramifiedOrders.Local
public import UnramifiedOrders.Squares

/-! # Descent of integral ideal powers via multiplicities -/
@[expose] public section
noncomputable section
open scoped NumberField
open Ideal UniqueFactorizationMonoid
namespace UnramifiedOrders

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

open scoped Classical in
/-- The multiplicity at each prime factor is divisible by the exponent. -/
theorem order_dvd (hu : FiniteUnramified K L) {n : ℕ} {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) {J : Ideal (𝓞 L)} (hJ : I.map (algebraMap (𝓞 K) (𝓞 L)) = J ^ n)
    (p : Ideal (𝓞 K)) (hp : p ∈ normalizedFactors I) :
    n ∣ (normalizedFactors I).count p := by
  classical
  have pr := (Ideal.mem_normalizedFactors_iff hI).mp hp
  have h0 : p ≠ ⊥ := ne_bot_of_le_ne_bot hI pr.2
  let _ : p.IsMaximal := pr.1.isMaximal h0
  obtain ⟨P, hm, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  let _ := hm
  let _ := hl
  rw [← extended_order K L (P := P) hI h0 hu, hJ, normalizedFactors_pow, Multiset.count_nsmul]
  exact dvd_mul_right _ _

/-- Descent works for every positive exponent, including for the zero ideal. -/
theorem ideal_power_descent (hu : FiniteUnramified K L) {n : ℕ} (hn : 0 < n)
    (I : Ideal (𝓞 K)) (J : Ideal (𝓞 L)) (hJ : I.map (algebraMap (𝓞 K) (𝓞 L)) = J ^ n) :
    ∃ H : Ideal (𝓞 K), I = H ^ n := by
  classical
  by_cases hI : I = ⊥
  · exact ⟨0, by rw [hI, zero_pow hn.ne']; rfl⟩
  let f := normalizedFactors I
  refine ⟨∏ p ∈ f.toFinset, p ^ (f.count p / n), ?_⟩
  conv_lhs => rw [← prod_normalizedFactors_eq_self hI, Finset.prod_multiset_count]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  have hd : n ∣ f.count p := order_dvd K L hu hI hJ p (Multiset.mem_toFinset.mp hp)
  rw [← pow_mul, Nat.div_mul_cancel hd]

theorem map_power_iff (hu : FiniteUnramified K L) {n : ℕ} (hn : 0 < n)
    (I : Ideal (𝓞 K)) :
    (∃ J : Ideal (𝓞 L), I.map (algebraMap (𝓞 K) (𝓞 L)) = J ^ n) ↔
      ∃ H : Ideal (𝓞 K), I = H ^ n := by
  constructor
  · rintro ⟨J, hJ⟩
    exact ideal_power_descent K L hu hn I J hJ
  · rintro ⟨H, rfl⟩
    exact ⟨_, Ideal.map_pow _ _ _⟩

/-- On a principal ideal this controls the absolute norm, without choosing
a generator for the root ideal. -/
theorem absolute_norm_power (hu : FiniteUnramified K L) {n : ℕ} (hn : 0 < n)
    (a : 𝓞 K) (b : 𝓞 L) (h : algebraMap (𝓞 K) (𝓞 L) a = b ^ n) :
    ∃ q : ℕ, (Algebra.norm ℤ a).natAbs = q ^ n := by
  have hs : (Ideal.span {a}).map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {b} ^ n := by
    rw [Ideal.map_span, Set.image_singleton, h, Ideal.span_singleton_pow]
  obtain ⟨J, hj⟩ := ideal_power_descent K L hu hn _ _ hs
  exact ⟨Ideal.absNorm J, by rw [← Ideal.absNorm_span_singleton, hj, map_pow]⟩

end UnramifiedOrders
