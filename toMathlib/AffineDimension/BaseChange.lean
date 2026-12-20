/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import toMathlib.AffineDimension.Trdeg
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Flat.Basic

/-!
# Krull dimension after extension of the ground field

Tensor a Noether normalization with the new field to compare dimensions.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Algebra

universe u

variable (K L : Type u) [Field K] [Field L]

/-- Noether normalization remains finite and injective after tensoring with a field. -/
lemma ring_dimension_baseChange [Algebra K L] (A : Type u) [CommRing A] [Nontrivial A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ringKrullDim (L ⊗[K] A) = ringKrullDim A := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin n) K
  let _ := f.toRingHom.toAlgebra
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hf
  have : Algebra.IsIntegral P A := ⟨hi⟩
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hfin : f.Finite := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨inferInstanceAs (Algebra.IsIntegral P A),
      Algebra.FiniteType.of_restrictScalars_finiteType K _ _⟩
  let g := Algebra.TensorProduct.map (AlgHom.id K L) f
  have hg : Function.Injective g := TensorProduct.map_injective_of_flat_flat
    (AlgHom.id K L).toLinearMap f.toLinearMap Function.injective_id hf
  have hfg : g.toRingHom.Finite := RingHom.Finite.tensorProductMap
    (f := AlgHom.id K L) (RingEquiv.refl _).finite hfin
  let _ := g.toRingHom.toAlgebra
  have : FaithfulSMul (L ⊗[K] P) (L ⊗[K] A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Algebra.IsIntegral (L ⊗[K] P) (L ⊗[K] A) := ⟨hfg.to_isIntegral⟩
  let e : L ⊗[K] P ≃ₐ[L] MvPolynomial (Fin n) L := MvPolynomial.scalarRTensorAlgEquiv
  rw [integral_dimension (R := L ⊗[K] P), integral_dimension (R := P) (S := A),
    ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  simp [P, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field]

end Algebra
