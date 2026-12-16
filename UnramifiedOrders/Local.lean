/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.LocalProperties.Basic
/-! Local valuation and its normalization under an essentially étale local map
over a discrete valuation ring. The target is proved to be a domain. -/
@[expose] public section
noncomputable section
open IsLocalRing
open scoped nonZeroDivisors
namespace UnramifiedOrders.Local

section Principal
variable {S:Type*} [CommRing S] [IsLocalRing S]

theorem order_factor [IsNoetherianRing S] {π:S}
    (g:maximalIdeal S=Ideal.span {π}) {x:S} (hx:x≠0):
    ∃n:ℕ,∃u:Sˣ,x=π^n*u:=by
  classical
  let m:=maximalIdeal S
  have ex:∃k:ℕ,x∉m^k:=by
    by_contra! h
    have t:x∈⨅ k:ℕ,m^k:=(Submodule.mem_iInf _).mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top] at t
    exact hx t
  let k:=Nat.find ex
  have hk:x∉m^k:=Nat.find_spec ex
  have pos:k≠0:=by rintro e; apply hk;rw [e,pow_zero,Ideal.one_eq_top];exact Submodule.mem_top
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero pos
  have prev:x∈m^n:=by
    exact Classical.byContradiction (fun h=>by
      have le:k≤n:=Nat.find_min' ex h
      omega)
  have mem_iff (j:ℕ) : x∈m^j ↔ π^j∣x:=by
    dsimp only [m];rw [g,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  obtain ⟨v,hv⟩:=(mem_iff n).mp prev
  have unit:IsUnit v:=by
    apply Classical.byContradiction
    intro hu
    have hm:v∈maximalIdeal S:=hu
    rw [g,Ideal.mem_span_singleton] at hm
    obtain ⟨z,hz⟩:=hm
    apply hk;rw [hn,mem_iff,pow_succ]
    exact ⟨z,by rw [hv,hz,mul_assoc]⟩
  exact ⟨n,unit.unit,by simpa using hv⟩

end Principal

theorem noetherian (R S:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    : IsNoetherianRing S := by
  obtain ⟨A,T,ft,loc⟩:=(Algebra.essFiniteType_iff_exists_subalgebra R S).mp (inferInstance:Algebra.EssFiniteType R S)
  let _ := ft
  let _ := loc
  exact IsLocalization.isNoetherianRing T S (Algebra.FiniteType.isNoetherianRing R A)

theorem span_image (R S:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    {π:R} (p:Irreducible π):
    maximalIdeal S=Ideal.span {algebraMap R S π}:=by
  rw [←Algebra.FormallyUnramified.map_maximalIdeal (R:=R) (S:=S),
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp p,Ideal.map_span,Set.image_singleton]

theorem regular_image (R S:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [Module.Flat R S]
    {r:R} (nr:r≠0):algebraMap R S r ∈ S⁰:=by
  have a:IsSMulRegular R r:=by
    intro x y h;exact mul_left_cancel₀ nr h
  have h:IsSMulRegular S r:=((TensorProduct.lid R S).isSMulRegular_congr r).mp (a.rTensor S)
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  exact h (by simpa [Algebra.smul_def, mul_comm] using hx)

theorem domain (R S:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [Module.Flat R S]
    : IsDomain S:=by
  let _ := noetherian R S
  obtain ⟨π,p⟩:=IsDiscreteValuationRing.exists_irreducible R
  have g:=span_image R S p
  have reg:=regular_image R S p.ne_zero
  apply (isDomain_iff_noZeroDivisors_and_nontrivial S).mpr
  refine ⟨⟨fun {x y} h=>?_⟩,inferInstance⟩
  by_cases hx:x=0
  · exact Or.inl hx
  obtain ⟨n,u,e⟩:=order_factor g hx
  have xr:x∈S⁰:=e ▸ (S⁰).mul_mem ((S⁰).pow_mem reg n) u.isUnit.mem_nonZeroDivisors
  exact Or.inr ((mem_nonZeroDivisors_iff_right.mp xr) y ((mul_comm y x).trans h))

theorem dvr (R S:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [Module.Flat R S]
    : letI:=domain R S; IsDiscreteValuationRing S:=by
  let _ := domain R S
  let _ := noetherian R S
  obtain ⟨π,p⟩:=IsDiscreteValuationRing.exists_irreducible R
  have g:=span_image R S p
  have pn:algebraMap R S π≠0:=mem_nonZeroDivisors_iff_ne_zero.mp (regular_image R S p.ne_zero)
  have nf:¬ IsField S:=by
    rw [isField_iff_maximalIdeal_eq,g,Ideal.span_singleton_eq_bot];exact pn
  have pr:(maximalIdeal S).IsPrincipal:=⟨⟨_,g⟩⟩
  exact ((IsDiscreteValuationRing.TFAE S nf).out 5 1).mp pr

theorem valuation_map (R S:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [Module.Flat R S]
    (r:R) : letI:=domain R S; letI:=dvr R S
    IsDiscreteValuationRing.addVal S (algebraMap R S r)=IsDiscreteValuationRing.addVal R r:=by
  let _ := domain R S
  let _ := dvr R S
  by_cases zr:r=0
  · simp [zr]
  obtain ⟨π,p⟩:=IsDiscreteValuationRing.exists_irreducible R
  have q:Irreducible (algebraMap R S π):=(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (span_image R S p)
  obtain ⟨n,u,e⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible zr p
  rw [IsDiscreteValuationRing.addVal_def _ u p n e]
  apply IsDiscreteValuationRing.addVal_def _ (Units.map (algebraMap R S) u) q n
  rw [e,map_mul,map_pow];rfl
end UnramifiedOrders.Local
