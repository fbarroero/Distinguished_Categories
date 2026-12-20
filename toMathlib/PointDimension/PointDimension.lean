/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import toMathlib.AffineDimension.Trdeg
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.LocalAtTarget

/-!
# Dimension of a scheme point and its dimension in a fiber

Compute the dimension of a point closure from the transcendence degree of its residue field,
first in affine charts and then on schemes.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace RingHom

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Transcendence degree attached to a ring map, for use with residue field maps. -/
noncomputable def mapTrdeg (f : R →+* S) : Cardinal.{u} :=
  letI := f.toAlgebra
  Algebra.trdeg R S

lemma mapTrdeg_comp [Nontrivial R] [IsDomain T] (f : R →+* S) (g : S →+* T)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    mapTrdeg (g.comp f) = mapTrdeg f + mapTrdeg g := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hf
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).mpr hg
  exact (trdeg_add_eq R S (A := T)).symm

lemma mapTrdeg_of_surjective [Nontrivial R] [IsDomain S] (f : R →+* S)
    (hf : Function.Surjective f) : mapTrdeg f = 0 := by
  let _ := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨f.isIntegral_of_surjective hf⟩
  exact trdeg_eq_zero

/-- The residue field at a prime is the fraction field of the quotient domain. -/
lemma quotient_dimension_trdeg (K : Type u) [Field K] (A : Type u) [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (p : Ideal A) [p.IsPrime] :
    ∃ n : ℕ, ringKrullDim (A ⧸ p) = n ∧ mapTrdeg (algebraMap K p.ResidueField) = n := by
  obtain ⟨n, hd, he⟩ := Algebra.dimension_trdeg K (A ⧸ p)
  refine ⟨n, hd, ?_⟩
  change Algebra.trdeg K p.ResidueField = _
  rw [← trdeg_add_eq K (A ⧸ p), trdeg_eq_zero (R := A ⧸ p), add_zero, he]

end RingHom

namespace AlgebraicGeometry

open RingHom

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- The transcendence degree of a point over the base field. -/
def pointTrdeg (p : X ⟶ Spec ↧K) (x : X) : Cardinal.{u} :=
  mapTrdeg (Spec.preimage (X.fromSpecResidueField x ≫ p)).hom

lemma pointTrdeg_preimmersion (p : Y ⟶ Spec ↧K) (j : X ⟶ Y)
    [IsPreimmersion j] (x : X) : pointTrdeg (j ≫ p) x = pointTrdeg p (j x) := by
  have hs : Function.Surjective (j.residueFieldMap x).hom := by
    intro a
    obtain ⟨b, rfl⟩ := X.residue_surjective x a
    obtain ⟨c, rfl⟩ := j.stalkMap_surjective x b
    exact ⟨Y.residue (j x) c, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.residue_residueFieldMap j x)) c⟩
  unfold pointTrdeg
  rw [← Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    Category.assoc, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
    mapTrdeg_comp _ _ (RingHom.injective _) (RingHom.injective _),
    mapTrdeg_of_surjective _ hs, add_zero]

lemma pointTrdeg_fiber (p : Y ⟶ Spec ↧K) (f : X ⟶ Y) (y : Y) (x : f.fiber y) :
    pointTrdeg (f ≫ p) (f.fiberι y x) =
      pointTrdeg p y + pointTrdeg (f.fiberToSpecResidueField y) x := by
  rw [← pointTrdeg_preimmersion, ← Category.assoc, Scheme.Hom.fiber_fac]
  unfold pointTrdeg
  rw [Category.assoc, ← Category.assoc, Spec.preimage_comp, CommRingCat.hom_comp,
    mapTrdeg_comp _ _ (RingHom.injective _) (RingHom.injective _)]
  rfl

/-- Dimension of the closure of a point in an affine chart. -/
lemma affine_locus_dimension (R : CommRingCat.{u}) (x : Spec R) :
    topologicalKrullDim (closure {x}) = ringKrullDim (R ⧸ x.asIdeal) := by
  let f := Ideal.Quotient.mk x.asIdeal
  have hr : Set.range (PrimeSpectrum.comap f) = closure {x} := by
    rw [range_comap_of_surjective _ f Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.closure_singleton (R := R) x).symm
  have e := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ f
    Ideal.Quotient.mk_surjective).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm.trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

set_option backward.isDefEq.respectTransparency.types false in
lemma affine_point_dimension (R : CommRingCat.{u}) (p : Spec R ⟶ Spec ↧K)
    [LocallyOfFiniteType p] (x : Spec R) :
    ∃ n : ℕ, topologicalKrullDim (closure {x}) = n ∧ pointTrdeg p x = n := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective p
  let _ := φ.hom.toAlgebra
  have : Algebra.FiniteType K R := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mp (inferInstance : LocallyOfFiniteType (Spec.map φ))
  obtain ⟨n, hd, he⟩ := quotient_dimension_trdeg K R x.asIdeal
  refine ⟨n, ?_, ?_⟩
  · exact (affine_locus_dimension R x).trans hd
  · unfold pointTrdeg
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
      Category.assoc, ← Spec.map_comp, Spec.preimage_comp, Spec.preimage_map,
      Spec.preimage_map, CommRingCat.hom_comp, mapTrdeg_comp _ _ (RingHom.injective _)
      (RingHom.injective _), mapTrdeg_of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.Spec.residueFieldIso R x).inv).2, add_zero]
    exact he

/-- An upper bound for dimension can be checked on open charts. -/
lemma dimension_le_of_charts {A : Type u} [TopologicalSpace A] (n : ℕ)
    (h : ∀ a : A, ∃ (B : Type u) (_ : TopologicalSpace B) (j : B → A),
      Topology.IsOpenEmbedding j ∧ a ∈ Set.range j ∧ topologicalKrullDim B ≤ n) :
    topologicalKrullDim A ≤ n := by
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨a, ha⟩ := Z.isIrreducible'.nonempty
  obtain ⟨B, t, j, hj, ⟨b, rfl⟩, hb⟩ := h a
  obtain ⟨U, hu⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding j hj).surjective
    ⟨Z, b, ha⟩
  have he : TopologicalSpace.IrreducibleCloseds.map j hj.continuous U = Z :=
    congrArg Subtype.val hu
  rw [← he, hj.coheight_map]
  exact (Order.coheight_le_krullDim U).trans hb

lemma chart_point_dimension (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] (x : X)
    (a : closure {x}) :
    ∃ (n : ℕ) (B : Type u) (_ : TopologicalSpace B) (j : B → closure {x}),
      Topology.IsOpenEmbedding j ∧ a ∈ Set.range j ∧ topologicalKrullDim B = n ∧
        pointTrdeg p x = n := by
  obtain ⟨R, f, hf, ⟨b, hb⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show a.val ∈ ⊤ from trivial)
  have ho := f.isOpenEmbedding
  obtain ⟨y, rfl⟩ := (isGenericPoint_closure (x := x)).specializes a.property
    |>.mem_open ho.isOpen_range (show a.val ∈ Set.range f from ⟨b, hb⟩)
  obtain ⟨n, hd, ht⟩ := affine_point_dimension R (f ≫ p) y
  have he : f ⁻¹' closure {f y} = closure {y} := by
    rw [ho.isEmbedding.closure_eq_preimage_closure_image {y}, Set.image_singleton]
  refine ⟨n, _, _, _, ho.restrictPreimage (closure {f y}),
    ⟨⟨b, show f b ∈ closure {f y} from hb.symm ▸ a.property⟩, Subtype.ext hb⟩, ?_, ?_⟩
  · rwa [he]
  · rwa [pointTrdeg_preimmersion] at ht

/-- Dimension of the closure of a point on a scheme locally of finite type
over an arbitrary field. No irreducibility hypothesis on the scheme is needed. -/
lemma point_dimension (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] (x : X) :
    ∃ n : ℕ, topologicalKrullDim (closure {x}) = n ∧ pointTrdeg p x = n := by
  obtain ⟨n, B, _, j, hj, _, hd, ht⟩ := chart_point_dimension p x ⟨x, subset_closure rfl⟩
  refine ⟨n, le_antisymm (dimension_le_of_charts n ?_) (hd ▸ hj.isInducing.topologicalKrullDim_le),
    ht⟩
  intro a
  obtain ⟨m, D, _, k, hk, ha, he, hm⟩ := chart_point_dimension p x a
  have : m = n := by exact_mod_cast hm.symm.trans ht
  subst m
  exact ⟨D, _, k, hk, ha, he.le⟩

end AlgebraicGeometry
