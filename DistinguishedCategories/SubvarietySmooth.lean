/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Subvariety
public import DistinguishedCategories.Optimal

/-!
# Smooth restrictions of morphisms to subvarieties (Lemma 10.3)

Equip subvarieties with integral scheme structures and find dense open sets on which a
morphism restricts to a smooth map onto its image closure.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

lemma range_imageι (f : X ⟶ Y) [QuasiCompact f] :
    Set.range f.imageι = closure (Set.range f) := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]

/-- The scheme-theoretic image of an integral scheme is integral. -/
lemma integral_image (f : X ⟶ Y) [QuasiCompact f] [AlgebraicGeometry.IsIntegral X] :
    AlgebraicGeometry.IsIntegral f.image := by
  have hi := ((IrreducibleSpace.isIrreducible_univ X).image _
    f.toImage.continuous.continuousOn).closure
  rw [Set.image_univ, f.toImage.denseRange.closure_eq] at hi
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨(irreducibleSpace_def _).mpr hi, ⟨fun U => ?_⟩⟩
  apply isReduced_of_injective (f.toImage.app U).hom
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine f.image.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨_, ⟨_, ⟨V, hV, rfl⟩, rfl⟩, hxV, hVU⟩ :=
    (Y.isBasis_affineOpens.of_isInducing f.imageι.isEmbedding.isInducing).exists_subset_of_mem_open
      hx U.isOpen
  refine ⟨f.imageι ⁻¹ᵁ V, hVU, hxV, f.toImage_app_injective ⟨V, hV⟩ ?_⟩
  rw [← ConcreteCategory.comp_apply, f.toImage.naturality]
  simp [hs]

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

/-- Lemma 10.3. The smooth restriction has open dense source and open dense
image. Its factorization through that open image is smooth as well. -/
theorem exists_dense_smooth_open [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] [CharZero K] (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f] :
    ∃ U : X.Opens, Dense (U : Set X) ∧ Smooth (U.ι ≫ f) ∧
      IsOpen (Set.range (U.ι ≫ f)) ∧ DenseRange (U.ι ≫ f) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hg := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_eq] at hg
  have he := generic_smooth p f (hg.eq (genericPoint_spec Y))
  have hs := smooth_on_locus f
  have : Nonempty f.smoothLocus := ⟨⟨_, he⟩⟩
  have ho := (f.smoothLocus.ι ≫ f).isOpenMap
  exact ⟨_, f.smoothLocus.isOpen.dense ⟨_, he⟩, hs, ho.isOpen_range,
    ho.denseRange_of_isPreirreducibleSpace⟩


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
