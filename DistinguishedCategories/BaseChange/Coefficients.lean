/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Foundations.Special
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Fields of definition of closed sets in an affine chart

Extract finitely many coefficients from tensor products and defining ideals so that membership
in an affine closed set can be checked over an intermediate field.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L]
    {R : Type u} [CommRing R] [Algebra K R]

open scoped TensorProduct

/-- Scalar extension in the second factor of an affine coordinate ring. -/
def tensorInclusion (R : Type u) [CommRing R] [Algebra K R] (E : IntermediateField K L) :
    R ⊗[K] E →+* R ⊗[K] L :=
  (Algebra.TensorProduct.map (AlgHom.id K R) E.val).toRingHom

lemma tensor_subalgebra_coefficients (x : R ⊗[K] L) :
    ∃ s : Set L, s.Finite ∧ ∀ E : Subalgebra K L, s ⊆ E →
      x ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id K R) E.val) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨{b}, Set.finite_singleton _, fun E h => ⟨a ⊗ₜ[K] (⟨b, h rfl⟩ : E), ?_⟩⟩
    simp
  | add x y hx hy =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨t, ht, h'⟩ := hy
    refine ⟨s ∪ t, hs.union ht, fun E he => ?_⟩
    obtain ⟨a, ha⟩ := h E (Set.Subset.trans Set.subset_union_left he)
    obtain ⟨b, hb⟩ := h' E (Set.Subset.trans Set.subset_union_right he)
    exact ⟨a + b, by rw [map_add, ha, hb]⟩

lemma tensor_finite_coefficients (x : R ⊗[K] L) :
    ∃ s : Set L, s.Finite ∧ ∀ E : IntermediateField K L, s ⊆ E →
      x ∈ Set.range (tensorInclusion R E) := by
  obtain ⟨s, hs, h⟩ := tensor_subalgebra_coefficients x
  exact ⟨s, hs, fun E => h E.toSubalgebra⟩

/-- Membership in an affine closed set is determined by the contraction of the
prime to any field containing the coefficients of a finite list of equations. -/
lemma affine_finite_coefficients [Algebra.FiniteType K R]
    {V : Set (PrimeSpectrum (R ⊗[K] L))} (hv : IsClosed V) :
    ∃ s : Set L, s.Finite ∧ ∀ E : IntermediateField K L, s ⊆ E →
      ∀ a b, PrimeSpectrum.comap (tensorInclusion R E) a =
        PrimeSpectrum.comap (tensorInclusion R E) b → a ∈ V → b ∈ V := by
  have : IsNoetherianRing (L ⊗[K] R) := Algebra.FiniteType.isNoetherianRing L _
  have : IsNoetherianRing (R ⊗[K] L) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm K L R).toRingEquiv
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal V).mp hv
  obtain ⟨t, ht⟩ := I.fg_of_isNoetherianRing
  choose s hs h using fun x : R ⊗[K] L => tensor_finite_coefficients x
  refine ⟨⋃ x ∈ (t : Set _), s x, t.finite_toSet.biUnion (fun x _ => hs x), fun E he a b hab => ?_⟩
  rw [← ht, PrimeSpectrum.zeroLocus_span]
  intro ha x hx
  obtain ⟨y, hy⟩ := h x E ((Set.subset_biUnion_of_mem hx).trans he)
  have hy' : y ∈ (PrimeSpectrum.comap (tensorInclusion R E) a).asIdeal :=
    show tensorInclusion R E y ∈ a.asIdeal from hy.symm ▸ ha hx
  rw [hab] at hy'
  exact hy ▸ (show tensorInclusion R E y ∈ b.asIdeal from hy')

end DistinguishedCategories
