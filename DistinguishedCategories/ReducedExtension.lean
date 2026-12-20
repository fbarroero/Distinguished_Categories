/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.AffineExtension
public import DistinguishedCategories.BaseChangeDimension
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Reducedness after extension of an algebraically closed ground field

Detect nilpotents by evaluating coefficients at rational points. Deduce that integral
varieties remain integral after extending an algebraically closed field.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open CategoryTheory.Limits
open scoped TensorProduct

variable [IsAlgClosed K] {R : Type u} [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    [_root_.IsReduced R]

lemma eq_zero_of_all_evaluations {x : R} (h : ∀ φ : R →ₐ[K] K, φ x = 0) : x = 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  apply IsNilpotent.eq_zero
  change x ∈ (⊥ : Ideal R).radical
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro I ⟨_, hi⟩
  let _ := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ I)
  let a : (R ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (a.injective ((h (a.comp (Ideal.Quotient.mkₐ K I))).trans (map_zero a).symm))

variable (L : Type u) [Field L] [Algebra K L]

/-- Every coefficient of a nilpotent with respect to a basis of the extension
vanishes on all rational points, hence vanishes in the coordinate ring. -/
lemma reduced_tensor : _root_.IsReduced (R ⊗[K] L) := by
  classical
  let b := Module.Free.chooseBasis K L
  let e := TensorProduct.equivFinsuppOfBasisRight (M := R) b
  constructor
  intro x hx
  apply e.injective
  rw [map_zero]
  ext i
  apply eq_zero_of_all_evaluations (K := K)
  intro φ
  let a := Algebra.TensorProduct.lift ((Algebra.ofId K L).comp φ)
    (AlgHom.id K L) (fun _ _ => Commute.all _ _)
  have he (y : R ⊗[K] L) : φ (e y i) = b.repr (a y) i := by
    induction y using TensorProduct.inductionOn with
    | tmul r l =>
      simp only [e, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul,
        a, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply,
        AlgHom.id_apply, ← Algebra.smul_def, smul_apply, smul_eq_mul]
      exact mul_comm _ _
    | add x y h k => simp only [map_add, add_apply, h, k]
  rw [he, (hx.map a).eq_zero, map_zero, zero_apply]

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
