/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.Subvariety
public import DistinguishedCategories.Optimality.WeakFiniteness

/-!
# Dimension bounds under extension of the ground field (Lemma 10.2)

Bound the dimension of the closure of a projection by the dimension upstairs plus the
transcendence degree of the field extension.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open CategoryTheory.Limits

variable {L : Type u} [Field L] [Algebra K L]

/-- Over an extension, the point dimension in the source plus the transcendence
degree of the ground field extension bounds the dimension of its image. -/
lemma ptDim_le_of_extension (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec ↧L) [LocallyOfFiniteType q] (i : Y ⟶ X)
    (hi : i ≫ p = q ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)))
    {n : ℕ} (ht : Algebra.trdeg K L ≤ n) (y : Y) : ptDim (i y) ≤ ptDim y + n := by
  obtain ⟨a, ha, ea⟩ := point_dimension p (i y)
  obtain ⟨b, hb, eb⟩ := point_dimension q y
  have he : pointTrdeg p (i y) + mapTrdeg (i.residueFieldMap y).hom =
      Algebra.trdeg K L + pointTrdeg q y := by
    have e : Spec.map (i.residueFieldMap y) ≫ X.fromSpecResidueField (i y) ≫ p =
        (Y.fromSpecResidueField y ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      rw [← Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
        Category.assoc, hi, Category.assoc]
    have eq := congrArg (fun h => (Spec.preimage h).hom) e
    dsimp only at eq
    rw [Spec.preimage_comp, Spec.preimage_comp (Y.fromSpecResidueField y ≫ q),
      Spec.preimage_map, Spec.preimage_map, CommRingCat.hom_comp, CommRingCat.hom_comp] at eq
    have h := congrArg mapTrdeg eq
    rw [mapTrdeg_comp _ _ (RingHom.injective _) (RingHom.injective _),
      mapTrdeg_comp _ _ (RingHom.injective _) (RingHom.injective _)] at h
    exact h
  rw [ea, eb] at he
  have le : (a : Cardinal.{u}) ≤ n + (b : Cardinal.{u}) :=
    (le_self_add.trans_eq he).trans (add_le_add_left ht _)
  have : a ≤ n + b := by exact_mod_cast le
  rw [ptDim, ptDim, dim_of_eq ha, dim_of_eq hb]
  omega

/-- Lemma 10.2, with any finite bound on transcendence degree. The closure
of the projection is the least subvariety whose base change contains `W`. -/
theorem IsSubvariety.descend (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p]
    {n : ℕ} (ht : Algebra.trdeg K L ≤ n)
    {W : Set ↥(pullback p (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u})}
    (hw : IsSubvariety W) :
    ∃ V : Set X, IsSubvariety V ∧ dim V ≤ dim W + n ∧
      W ⊆ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹' V := by
  let e := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let i := pullback.fst p e
  have hg := hw.isIrreducible.isGenericPoint_genericPoint hw.isClosed
  refine ⟨_, hw.imageClosure i, ?_, Set.image_subset_iff.mp subset_closure⟩
  rw [← ptDim_generic (hg.image i.continuous), ← ptDim_generic hg]
  exact ptDim_le_of_extension p (pullback.snd p e) i pullback.condition ht _

end DistinguishedCategories
