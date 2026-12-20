/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Properties

/-!
# The scheme-theoretic image of an integral scheme

Identify the support of the image and prove integrality for a quasi-compact map.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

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

end AlgebraicGeometry
