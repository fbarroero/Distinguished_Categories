/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.Subvariety
public import DistinguishedCategories.Optimality.Optimal
public import toMathlib.IntegralImage.Image

/-!
# Smooth restrictions of morphisms to subvarieties (Lemma 10.3)

Equip subvarieties with integral scheme structures and find dense open sets on which a
morphism restricts to a smooth map onto its image closure.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

export AlgebraicGeometry (range_imageι integral_image)

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

lemma IsSubvariety.closed_immersion [QuasiSeparatedSpace X] {V : Set X} (hv : IsSubvariety V) :
    ∃ (P : Scheme.{u}) (i : P ⟶ X), AlgebraicGeometry.IsIntegral P ∧
      IsClosedImmersion i ∧ Set.range i = V := by
  let x := hv.isIrreducible.genericPoint
  let f := X.fromSpecResidueField x
  have : AlgebraicGeometry.IsIntegral (Spec (X.residueField x)) :=
    (affine_isIntegral_iff _).mpr inferInstance
  refine ⟨_, f.imageι, integral_image f, inferInstance, ?_⟩
  rw [range_imageι, Scheme.range_fromSpecResidueField]
  exact hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed

/-- Smoothness over the closure of the image holds on a relatively open
subset of the source containing its generic point. -/
theorem IsSubvariety.exists_smooth_restriction [CharZero K] [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] {V : Set X} (hv : IsSubvariety V) :
    ∃ U : Set X, IsOpen U ∧ hv.isIrreducible.genericPoint ∈ U ∧
      ∀ W ⊆ V, (W ∩ U).Nonempty → HasSmoothRestriction f V W := by
  obtain ⟨P, i, hi, hci, hr⟩ := hv.closed_immersion
  have : CompactSpace P := i.isClosedEmbedding.compactSpace
  let g := i ≫ f
  have := integral_image g
  have : LocallyOfFiniteType g.toImage := by
    have : LocallyOfFiniteType (g.toImage ≫ g.imageι) := by
      rw [g.toImage_imageι]
      infer_instance
    exact locallyOfFiniteType_of_comp _ g.imageι
  obtain ⟨O, ho, hs, _⟩ := exists_dense_smooth_open (g.imageι ≫ p) g.toImage
  obtain ⟨U, hu, he⟩ := i.isEmbedding.isInducing.isOpen_iff.mp O.isOpen
  have hr' : Set.range (O.ι ≫ i) = V ∩ U := by
    change Set.range (i ∘ O.ι) = _
    rw [Set.range_comp, O.range_ι, ← he, Set.image_preimage_eq_inter_range, hr, Set.inter_comm]
  have hg := (genericPoint_spec P).image i.continuous
  rw [Set.image_univ, hr, hv.isClosed.closure_eq] at hg
  refine ⟨U, hu, ?_, fun W hWV hW => ?_⟩
  · rw [← hg.eq (hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed)]
    change genericPoint P ∈ i ⁻¹' U
    rw [he]
    exact ((genericPoint_spec P).mem_open_set_iff O.isOpen).mpr (by simpa using ho.nonempty)
  · refine ⟨_, _, O.ι ≫ i, g.imageι, O.ι ≫ g.toImage, inferInstance, inferInstance, hs,
      by rw [Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc], ⟨U, hu, hr'⟩,
      ⟨Set.univ, isOpen_univ, ?_⟩, ?_⟩
    · rw [range_imageι, Set.inter_univ, ← hr, ← Set.range_comp]
      rfl
    · rw [hr']
      obtain ⟨w, hw, hw'⟩ := hW
      exact ⟨w, hw, hWV hw, hw'⟩

end DistinguishedCategories
