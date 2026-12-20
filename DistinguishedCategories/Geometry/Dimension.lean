/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import toMathlib.PointDimension.PointDimension
public import DistinguishedCategories.Foundations.Closure
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Dimensions of varieties and fibers

Define dimension for subsets and relate the dimension of a point to those of its image and its
position in the fiber. Introduce the uniform fiber property.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

export AlgebraicGeometry (pointTrdeg pointTrdeg_preimmersion pointTrdeg_fiber affine_locus_dimension
  affine_point_dimension dimension_le_of_charts chart_point_dimension point_dimension)

export RingHom (mapTrdeg mapTrdeg_comp mapTrdeg_of_surjective quotient_dimension_trdeg)

export Algebra (integral_dimension dimension_trdeg)

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- Krull dimension as an integer, used for nonempty finite-dimensional spaces. -/
def dim {A : Type*} [TopologicalSpace A] (S : Set A) : ℤ :=
  ((topologicalKrullDim S).unbotD 0).toNat

/-- Dimension of the closure of a scheme point. -/
def ptDim {A : Type*} [TopologicalSpace A] (x : A) : ℤ := dim (closure {x})

lemma dim_of_eq {A : Type*} [TopologicalSpace A] {S : Set A} {n : ℕ}
    (h : topologicalKrullDim S = n) : dim S = n := by
  unfold dim
  rw [h, ← WithBot.coe_natCast, WithBot.unbotD_coe, ENat.toNat_natCast]

lemma ptDim_mono (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] {x y : X}
    (h : x ⤳ y) : ptDim y ≤ ptDim x := by
  obtain ⟨m, hm, _⟩ := point_dimension p x
  obtain ⟨n, hn, _⟩ := point_dimension p y
  have le := (Topology.IsEmbedding.inclusion h.closure_subset).isInducing.topologicalKrullDim_le
  rw [hn, hm] at le
  unfold ptDim
  rw [dim_of_eq hn, dim_of_eq hm]
  exact_mod_cast le

lemma dim_mono (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] {S T : Set X}
    (hS : IsSubvariety S) (hT : IsSubvariety T) (h : S ⊆ T) : dim S ≤ dim T := by
  have a := hS.isIrreducible.isGenericPoint_genericPoint hS.isClosed
  have b := hT.isIrreducible.isGenericPoint_genericPoint hT.isClosed
  simpa only [ptDim, a.def, b.def] using ptDim_mono p (b.specializes (h a.mem))

lemma fiber_point_dimension (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y) (x : f.fiber y) :
    ptDim (f.fiberι y x) = ptDim y + ptDim x := by
  have hfib : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField y)))
  obtain ⟨a, ha, ea⟩ := point_dimension (f ≫ p) (f.fiberι y x)
  obtain ⟨b, hb, eb⟩ := point_dimension p y
  obtain ⟨c, hc, ec⟩ :=
    point_dimension (K := ↑(Y.residueField y)) (f.fiberToSpecResidueField y) x
  rw [pointTrdeg_fiber, eb] at ea
  erw [ec] at ea
  have e : b + c = a := by exact_mod_cast ea
  unfold ptDim
  rw [dim_of_eq ha, dim_of_eq hb, dim_of_eq hc, ← e, Nat.cast_add]

lemma ptDim_image_le (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) : ptDim (f x) ≤ ptDim x := by
  have h := fiber_point_dimension p f _ (f.asFiber x)
  rw [Scheme.Hom.fiberι_asFiber] at h
  have hn : 0 ≤ ptDim (f.asFiber x) := Int.natCast_nonneg _
  omega

lemma HasFiniteFibers.ptDim_eq {f : X ⟶ Y} [LocallyOfFiniteType f]
    (hf : HasFiniteFibers f) (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p] (x : X) :
    ptDim x = ptDim (f x) := by
  let y := f x
  have hfib : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField y)))
  have hj : JacobsonSpace (f.fiber y) :=
    LocallyOfFiniteType.jacobsonSpace (f.fiberToSpecResidueField y)
  have : Finite (f.fiber y) := (f.fiberHomeo y).finite_iff.mpr (hf y).to_subtype
  obtain ⟨n, hn, _⟩ :=
    point_dimension (K := ↑(Y.residueField y)) (f.fiberToSpecResidueField y) (f.asFiber x)
  have h := fiber_point_dimension p f y (f.asFiber x)
  rw [Scheme.Hom.fiberι_asFiber, ptDim, ptDim, ptDim, dim_of_eq hn] at h
  have hle := (topologicalKrullDim_subspace_le _ (closure {f.asFiber x})).trans
    (topologicalKrullDim_zero_of_discreteTopology _)
  rw [hn] at hle
  have : n ≤ 0 := by exact_mod_cast hle
  simpa [Nat.eq_zero_of_le_zero this, y, ptDim] using h

/-- The rank bound and existence of a generic point above each point of a fiber.
The second condition uses generalization in the source, keeping the image fixed. -/
structure UniformFibers (f : X ⟶ Y) (S : Set X) (d : ℤ) : Prop where
  bound : ∀ x ∈ S, ptDim x ≤ ptDim (f x) + d
  lift : ∀ x ∈ S, ∃ t ∈ S, t ⤳ x ∧ f t = f x ∧ ptDim t = ptDim (f x) + d

lemma uniform_of_irreducible (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (d : ℕ)
    (h : ∀ y, IrreducibleSpace (f.fiber y) ∧ topologicalKrullDim (f.fiber y) = d) :
    UniformFibers f Set.univ d := by
  have aux (x : X) : ∃ t, t ⤳ x ∧ f t = f x ∧ ptDim t = ptDim (f x) + d := by
    obtain ⟨hi, hd⟩ := h (f x)
    have hg := (IrreducibleSpace.isIrreducible_univ (f.fiber (f x))).isGenericPoint_genericPoint
      isClosed_univ
    generalize (IrreducibleSpace.isIrreducible_univ (f.fiber (f x))).genericPoint = a at hg
    refine ⟨f.fiberι _ a, ?_, (f.fiberHomeo _ a).property, ?_⟩
    · simpa only [Scheme.Hom.fiberι_asFiber] using (hg.specializes
        (Set.mem_univ (f.asFiber x))).map (f.fiberι _).continuous
    · rw [fiber_point_dimension p]
      congr 1
      unfold ptDim
      apply dim_of_eq
      rw [hg.def, ← IsHomeomorph.topologicalKrullDim_eq
        (Homeomorph.Set.univ _).symm (Homeomorph.Set.univ _).symm.isHomeomorph, hd]
  constructor
  · intro x _
    obtain ⟨t, ht, _, he⟩ := aux x
    exact (ptDim_mono (f ≫ p) ht).trans_eq he
  · intro x _
    obtain ⟨t, ht⟩ := aux x
    exact ⟨t, trivial, ht⟩

end DistinguishedCategories
