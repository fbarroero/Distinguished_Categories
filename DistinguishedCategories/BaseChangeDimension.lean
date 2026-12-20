/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange
public import DistinguishedCategories.SubvarietySmooth
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Invariance of dimension under extension of the ground field

Use Noether normalization on affine charts to prove that extending the ground field preserves
the dimension of a subvariety.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open CategoryTheory.Limits
open scoped TensorProduct

variable (K) (L : Type u) [Field L]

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


variable {K L}

lemma dim_univ_of_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : dim (Set.univ : Set A) = dim (Set.univ : Set B) := by
  let i := (Homeomorph.Set.univ A).trans (e.trans (Homeomorph.Set.univ B).symm)
  unfold dim
  rw [IsHomeomorph.topologicalKrullDim_eq i i.isHomeomorph]

lemma dim_open_immersion [IrreducibleSpace X] [IrreducibleSpace Y]
    (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p] (i : X ⟶ Y) [IsOpenImmersion i] :
    dim (Set.univ : Set X) = dim (Set.univ : Set Y) := by
  rw [← ptDim_generic (genericPoint_spec X), ← ptDim_generic (genericPoint_spec Y),
    ptDim_preimmersion p i, genericPoint_eq_of_isOpenImmersion]

lemma irreducible_extension [IsAlgClosed K] [IrreducibleSpace X]
    (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] (e : Spec ↧L ⟶ Spec ↧K) :
    IrreducibleSpace ↥(pullback p e : Scheme.{u}) := by
  apply (irreducibleSpace_def _).mpr
  exact extension_irreducible p e ⟨isClosed_univ, IrreducibleSpace.isIrreducible_univ _⟩

lemma dim_affine_extension {R : CommRingCat.{u}} [Nontrivial R]
    (p : Spec R ⟶ Spec ↧K) [LocallyOfFiniteType p] (e : Spec ↧L ⟶ Spec ↧K) :
    dim (Set.univ : Set ↥(pullback p e : Scheme.{u})) = dim (Set.univ : Set (Spec R)) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective p
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective e
  let _ := φ.hom.toAlgebra
  let _ := ψ.hom.toAlgebra
  have : Algebra.FiniteType K R := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mp (inferInstance : LocallyOfFiniteType (Spec.map φ))
  let i := pullbackSymmetry (Spec.map φ) (Spec.map ψ) ≪≫ pullbackSpecIso K L R
  rw [dim_univ_of_homeomorph i.hom.homeomorph]
  unfold dim
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph]
  have he (S : Type u) [CommRing S] : topologicalKrullDim (Spec ↧S) = ringKrullDim S :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  rw [he, he, ring_dimension_baseChange]

/-- The irreducible source may have nilpotents. Noether normalization
on an affine chart compares the dimensions even in this case. -/
lemma dim_irreducible_extension [IrreducibleSpace X] (p : X ⟶ Spec ↧K)
    [LocallyOfFiniteType p] (e : Spec ↧L ⟶ Spec ↧K)
    [IrreducibleSpace ↥(pullback p e : Scheme.{u})] :
    dim (Set.univ : Set ↥(pullback p e : Scheme.{u})) = dim (Set.univ : Set X) := by
  obtain ⟨R, i, hi, ⟨x, _⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show genericPoint X ∈ ⊤ from trivial)
  have : Nonempty (Spec R) := ⟨x⟩
  have : IrreducibleSpace (Spec R) := i.isOpenEmbedding.irreducibleSpace
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x⟩
  let j := pullback.map (i ≫ p) e p e i (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : Nonempty ↥(pullback (i ≫ p) e : Scheme.{u}) :=
    ⟨(extension_surjective (i ≫ p) e x).choose⟩
  have : IrreducibleSpace ↥(pullback (i ≫ p) e : Scheme.{u}) :=
    j.isOpenEmbedding.irreducibleSpace
  exact (dim_open_immersion (pullback.snd p e) j).symm.trans
    ((dim_affine_extension (i ≫ p) e).trans (dim_open_immersion p i))

lemma dim_integral_extension [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X]
    (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] (e : Spec ↧L ⟶ Spec ↧K) :
    dim (Set.univ : Set ↥(pullback p e : Scheme.{u})) = dim (Set.univ : Set X) := by
  have := irreducible_extension p e
  exact dim_irreducible_extension p e

lemma dim_range_of_embedding (f : X ⟶ Y) [IsPreimmersion f] :
    dim (Set.range f) = dim (Set.univ : Set X) := by
  let i := f.isEmbedding.toHomeomorph.symm.trans (Homeomorph.Set.univ X).symm
  unfold dim
  rw [IsHomeomorph.topologicalKrullDim_eq i i.isHomeomorph]

/-- Every subvariety has the same dimension after extending the algebraically
closed ground field. -/
theorem dim_extension [IsAlgClosed K] [QuasiSeparatedSpace X] (p : X ⟶ Spec ↧K)
    [LocallyOfFiniteType p] (e : Spec ↧L ⟶ Spec ↧K) {V : Set X} (hv : IsSubvariety V) :
    dim (pullback.fst p e ⁻¹' V) = dim V := by
  obtain ⟨P, i, hi, hci, rfl⟩ := hv.closed_immersion
  let j := pullback.lift (pullback.fst (i ≫ p) e ≫ i) (pullback.snd (i ≫ p) e)
    (show _ ≫ p = _ ≫ e by rw [Category.assoc, pullback.condition])
  have hj : IsPullback (pullback.fst (i ≫ p) e) j i (pullback.fst p e) := by
    apply IsPullback.flip
    refine IsPullback.of_right ?_ (pullback.lift_fst ..)
      (IsPullback.of_hasPullback p e).flip
    rw [show j ≫ pullback.snd p e = _ from pullback.lift_snd ..]
    exact (IsPullback.of_hasPullback (i ≫ p) e).flip
  have : IsClosedImmersion j :=
    MorphismProperty.of_isPullback hj (inferInstance : IsClosedImmersion i)
  rw [← range_of_cartesian hj, dim_range_of_embedding j, dim_range_of_embedding i]
  exact dim_integral_extension (i ≫ p) e

end DistinguishedCategories
