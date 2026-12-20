/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange.AffineExtension
public import DistinguishedCategories.BaseChange.BaseChangeDimension
public import toMathlib.ReducedTensorProduct.Reduced

/-!
# Reducedness after extension of an algebraically closed ground field

Detect nilpotents by evaluating coefficients at rational points. Deduce that integral
varieties remain integral after extending an algebraically closed field.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

export Algebra (eq_zero_of_all_evaluations reduced_tensor)

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open CategoryTheory.Limits
open scoped TensorProduct

variable [IsAlgClosed K] (L : Type u) [Field L] [Algebra K L]

lemma reduced_extension [AlgebraicGeometry.IsReduced X] (p : X ⟶ Spec ↧K)
    [LocallyOfFiniteType p] : AlgebraicGeometry.IsReduced (pullback p (scalarMap K L)) := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨A, i, hi, hx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show pullback.fst p (scalarMap K L) x ∈ ⊤ from trivial)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (i ≫ p)
  let _ := φ.hom.toAlgebra
  have he : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)) := hφ.symm
  have hft : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have : Algebra.FiniteType K A := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mp hft
  have : _root_.IsReduced A := (affine_isReduced_iff A).mp (isReduced_of_isOpenImmersion i)
  have : AlgebraicGeometry.IsReduced (Spec ↧(A ⊗[K] L)) :=
    (affine_isReduced_iff _).mpr (reduced_tensor L)
  let b := scalarChart L p i he
  have hb : x ∈ Set.range b := by rw [range_scalarChart]; exact hx
  obtain ⟨z, rfl⟩ := hb
  exact isReduced_of_injective _ (asIso <| b.stalkMap z).commRingCatIsoToRingEquiv.injective

lemma integral_extension [AlgebraicGeometry.IsIntegral X] (p : X ⟶ Spec ↧K)
    [LocallyOfFiniteType p] : AlgebraicGeometry.IsIntegral (pullback p (scalarMap K L)) := by
  have := reduced_extension L p
  have := irreducible_extension p (scalarMap K L)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end DistinguishedCategories
