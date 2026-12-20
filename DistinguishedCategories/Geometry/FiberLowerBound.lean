/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import toMathlib.AltitudeFormula.Altitude
public import DistinguishedCategories.Geometry.Smooth
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# The fiber dimension theorem, lower bound (Theorem 7.3(1))

Reduce the lower bound on fiber component dimensions to a codimension estimate in affine
charts.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

export PrimeSpectrum (polynomial_maximal_height quotient_dim_eq_coheight exists_prime_cut
  exists_step altitude height_le_of_fiber_minimal)

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
lemma chart_codimension [AlgebraicGeometry.IsIntegral X] (p : X ⟶ Spec ↧K)
    [LocallyOfFiniteType p] {R : CommRingCat.{u}} (i : Spec R ⟶ X) [IsOpenImmersion i]
    (x : Spec R) :
    dim (Set.univ : Set X) = ptDim (i x) + (x.asIdeal.height.toNat : ℤ) := by
  have : Nonempty (Spec R) := ⟨x⟩
  have : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion i)
  let φ := Spec.preimage (i ≫ p)
  let _ := φ.hom.toAlgebra
  have hl : LocallyOfFiniteType (Spec.map φ) := by
    unfold φ
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType K R := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mp hl
  have he : topologicalKrullDim (closure {genericPoint (Spec R)}) = ringKrullDim R := by
    rw [genericPoint_closure]
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have h := altitude K (R := R) x
  rw [← he, ← PrimeSpectrum.height_eq_orderHeight, WithBot.coe_add,
    ← quotient_dim_eq_coheight, ← affine_locus_dimension] at h
  obtain ⟨a, ha, _⟩ := point_dimension (i ≫ p) (genericPoint (Spec R))
  obtain ⟨b, hb, _⟩ := point_dimension (i ≫ p) x
  rw [ha, hb, ← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_add,
    WithBot.coe_inj] at h
  have hh : x.asIdeal.height ≠ ⊤ := by
    intro ht
    simp [ht] at h
  have eq := congrArg ENat.toNat h
  rw [ENat.toNat_add hh (ENat.natCast_ne_top _), ENat.toNat_natCast, ENat.toNat_natCast] at eq
  rw [← ptDim_generic (genericPoint_spec X), ← genericPoint_eq_of_isOpenImmersion i,
    ← ptDim_preimmersion p, ← ptDim_preimmersion p, ptDim, ptDim, dim_of_eq ha, dim_of_eq hb]
  omega

set_option backward.isDefEq.respectTransparency.types false in
lemma codim_le_of_fiber_generic [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X)
    (hx : ∀ t, t ⤳ x → f t = f x → t = x) :
    dim (Set.univ : Set X) - ptDim x ≤ dim (Set.univ : Set Y) - ptDim (f x) := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨V, hV, hv, e⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U from hy)
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  obtain ⟨b, rfl⟩ := (show x ∈ Set.range hV.fromSpec by rwa [hV.range_fromSpec])
  let φ := f.appLE U V e
  have eq (a : Spec Γ(X, V)) : f (hV.fromSpec a) = hU.fromSpec (Spec.map φ a) := by
    rw [← Scheme.Hom.comp_apply, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e]
    rfl
  have le := height_le_of_fiber_minimal φ.hom b (by
    intro t ht he
    apply hV.fromSpec.isEmbedding.injective
    refine hx _ (((PrimeSpectrum.le_iff_specializes _ _).mp ht).map hV.fromSpec.continuous) ?_
    rw [eq, eq]
    exact congrArg hU.fromSpec he)
  have hle := ENat.toNat_le_toNat le Ideal.height_ne_top_of_isPrime
  rw [eq, chart_codimension (f ≫ p) hV.fromSpec b, chart_codimension p hU.fromSpec (Spec.map φ b)]
  simp only [add_sub_cancel_left, Int.ofNat_le]
  exact hle

/-- Theorem 7.3(1). Every component of a fiber has dimension at least
the difference of the dimensions. Dominance is unnecessary for this bound. -/
theorem fiber_component_lower_bound [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] {y : Y} {B : Set X}
    (hb : IsComponent B (f ⁻¹' {y})) :
    dim (Set.univ : Set X) - dim (Set.univ : Set Y) ≤ dim B := by
  have hc : IsComponent B (Set.univ ∩ f ⁻¹' {y}) := by rwa [Set.univ_inter]
  obtain ⟨b, _, rfl, he, hm⟩ := hc.exists_fiber_generic isClosed_univ
  have le := codim_le_of_fiber_generic p f b (fun t => hm t trivial)
  rw [he, (fiber_locus p f b).2]
  omega

end DistinguishedCategories
