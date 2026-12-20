/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.Relative
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Lifting generalizations under smooth maps

Lift generalizations along smooth morphisms with control of point dimensions, using polynomial
fibers and local charts.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- A generalization can be lifted without decreasing relative point dimension. -/
def HasDimensionLifts (f : X ⟶ Y) : Prop :=
  ∀ x : X, ∀ y : Y, y ⤳ f x → ∃ t, t ⤳ x ∧ f t = y ∧
    ptDim x - ptDim (f x) ≤ ptDim t - ptDim y

lemma HasDimensionLifts.comp {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : HasDimensionLifts g) (hf : HasDimensionLifts f) : HasDimensionLifts (f ≫ g) := by
  intro x z hz
  rw [Scheme.Hom.comp_apply] at hz
  obtain ⟨y, hy, he, hd⟩ := hg _ _ hz
  obtain ⟨t, ht, ht', hd'⟩ := hf _ _ hy
  exact ⟨t, ht, by rw [Scheme.Hom.comp_apply, ht', he], by rw [Scheme.Hom.comp_apply]; omega⟩

lemma UniformFibers.dimensionLifts {f : X ⟶ Y} [Flat f] {d : ℤ}
    (h : UniformFibers f Set.univ d) : HasDimensionLifts f := by
  intro x y hy
  obtain ⟨t, ht, rfl⟩ := Flat.generalizingMap f hy
  obtain ⟨a, _, ha, he, hd⟩ := h.lift t trivial
  have := h.bound x trivial
  exact ⟨a, ha.trans ht, he, by omega⟩

lemma ptDim_preimmersion (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p] (i : X ⟶ Y)
    [IsPreimmersion i] [LocallyOfFiniteType i] (x : X) : ptDim x = ptDim (i x) :=
  HasFiniteFibers.ptDim_eq (fun y => (Set.finite_singleton y).preimage
    i.isEmbedding.injective.injOn) p x

attribute [local instance] MvPolynomial.algebraMvPolynomial

set_option backward.isDefEq.respectTransparency.types false in
lemma polynomial_fiber (R : CommRingCat.{u}) (n : ℕ) (y : Spec R) :
    let f := Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))
    IrreducibleSpace (f.fiber y) ∧ topologicalKrullDim (f.fiber y) = n := by
  intro f
  let k := (Spec R).residueField y
  let φ := Spec.preimage ((Spec R).fromSpecResidueField y)
  let _ : Algebra R k := φ.hom.toAlgebra
  have hb := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R (MvPolynomial (Fin n) R) k (MvPolynomial (Fin n) k))
  change IsPullback _ _ f (Spec.map φ) at hb
  rw [Spec.map_preimage] at hb
  let e : (Spec ↧(MvPolynomial (Fin n) k)) ≃ₜ f.fiber y :=
    hb.isoPullback.hom.homeomorph
  refine ⟨e.irreducibleSpace_iff.mp inferInstance, ?_⟩
  rw [← IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin n) k)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

set_option backward.isDefEq.respectTransparency.types false in
lemma standardSmooth_dimensionLifts {A B : CommRingCat.{u}} (p : Spec A ⟶ Spec ↧K)
    [LocallyOfFiniteType p] (φ : A ⟶ B) (hφ : φ.hom.IsStandardSmooth) :
    HasDimensionLifts (Spec.map φ) := by
  obtain ⟨n, g, hg, he⟩ := hφ.exists_etale_mvPolynomial
  let P := MvPolynomial (Fin n) A
  let a := Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* P))
  let b := Spec.map (CommRingCat.ofHom g)
  have eq : Spec.map φ = b ≫ a := by
    unfold b a
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hg, CommRingCat.ofHom_hom]
  have ha : LocallyOfFiniteType a := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType A P)
  have hfa : Flat a := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A P))
  let _ : Algebra P B := g.toAlgebra
  have : Algebra.Etale P B := he
  have hb : LocallyOfFiniteType b := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (inferInstance : Algebra.FiniteType P B)
  have hfb : Flat b := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat P B))
  have hq : LocallyQuasiFinite b := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)]
    exact (inferInstance : Algebra.QuasiFinite P B)
  have hfin : HasFiniteFibers b := b.finite_preimage_singleton
  rw [eq]
  apply (uniform_of_irreducible p a n (polynomial_fiber A n)).dimensionLifts.comp
  intro x y hy
  obtain ⟨t, ht, rfl⟩ := Flat.generalizingMap b hy
  exact ⟨t, ht, rfl, by rw [hfin.ptDim_eq (a ≫ p) x, hfin.ptDim_eq (a ≫ p) t]; omega⟩

/-- Transport the dimension comparison through a chart in the source and target. -/
lemma dimensionLift_of_chart {A B : Scheme.{u}} (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (i : A ⟶ X) (j : B ⟶ Y)
    [IsPreimmersion i] [IsPreimmersion j] [LocallyOfFiniteType i] [LocallyOfFiniteType j]
    (a : A ⟶ B) (comm : a ≫ j = i ≫ f) (h : HasDimensionLifts a)
    {x : X} {y : Y} (hx : x ∈ Set.range i) (hy : y ∈ Set.range j) (he : y ⤳ f x) :
    ∃ t ∈ Set.range i, t ⤳ x ∧ f t = y ∧ ptDim x - ptDim (f x) ≤ ptDim t - ptDim y := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  have eq (u) : f (i u) = j (a u) := by
    rw [← Scheme.Hom.comp_apply, ← comm, Scheme.Hom.comp_apply]
  rw [eq] at he
  obtain ⟨t, ht, heq, hd⟩ := h x y (j.isEmbedding.isInducing.specializes_iff.mp he)
  refine ⟨i t, Set.mem_range_self t, ht.map i.continuous, by rw [eq, heq], ?_⟩
  rw [eq, ← ptDim_preimmersion (f ≫ p) i, ← ptDim_preimmersion p j,
    ← ptDim_preimmersion (f ≫ p) i, ← ptDim_preimmersion p j]
  exact hd

/-- Smooth morphisms lift generalizations with the required dimension inequality.
Use an étale map to affine space over an affine neighborhood of the image. -/
theorem smooth_dimensionLifts (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [Smooth f] : HasDimensionLifts f := by
  intro x y he
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  have hv : x ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  have hu : y ∈ Set.range hU.fromSpec :=
    he.mem_open hU.fromSpec.isOpenEmbedding.isOpen_range (by rw [hU.range_fromSpec]; exact e hx)
  obtain ⟨t, _, ht⟩ := dimensionLift_of_chart p f hV.fromSpec hU.fromSpec _
    (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e)
    (standardSmooth_dimensionLifts (hU.fromSpec ≫ p) _ hs) hv hu he
  exact ⟨t, ht⟩

end DistinguishedCategories
