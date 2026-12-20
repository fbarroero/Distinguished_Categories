/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.Uniform

/-!
# Relative dimension and subvarieties (Lemma 7.6)

Use uniform fiber dimensions to compute dimensions of irreducible components over a subvariety
of the target.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

variable {f : X ⟶ Y} {S T : Set X} {d e : ℤ}

/-- The dimension of a generic point is the dimension of its closure. -/
lemma ptDim_generic {x : X} (h : IsGenericPoint x S) : ptDim x = dim S := by
  rw [ptDim, h.def]

lemma ptDim_le_dim (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (hs : IsSubvariety S) {x : X} (hx : x ∈ S) : ptDim x ≤ dim S := by
  have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  exact (ptDim_mono p (hg.specializes hx)).trans_eq (ptDim_generic hg)

lemma isSubvariety_closure_point (x : X) : IsSubvariety (closure {x}) :=
  ⟨isClosed_closure, isIrreducible_singleton.closure⟩

lemma IsSubvariety.imageClosure (hs : IsSubvariety S) (f : X ⟶ Y) :
    IsSubvariety (closure (f '' S)) :=
  ⟨isClosed_closure, (hs.isIrreducible.image _ f.continuous.continuousOn).closure⟩

lemma UniformFibers.mono (h : UniformFibers f S d) (h' : UniformFibers f T e)
    (hs : S.Nonempty) (hst : S ⊆ T) : d ≤ e := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨t, ht, _, he, hd⟩ := h.lift x hx
  have le := h'.bound t (hst ht)
  rw [he] at le
  omega

/-- The irreducible locus of a point in its fiber is its closure in the
source intersected with the fiber. Its dimension is the difference of the
dimensions of the point and its image. -/
lemma fiber_locus (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p] (f : X ⟶ Y)
    [LocallyOfFiniteType f] (x : X) :
    IsIrreducible (closure {x} ∩ f ⁻¹' {f x}) ∧
      dim (closure {x} ∩ f ⁻¹' {f x}) = ptDim x - ptDim (f x) := by
  let i := f.fiberι (f x)
  have he : i '' closure {f.asFiber x} = closure {x} ∩ f ⁻¹' {f x} := by
    rw [i.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton,
      Set.image_preimage_eq_inter_range, Scheme.Hom.range_fiberι, Scheme.Hom.fiberι_asFiber]
  have e := i.isEmbedding.homeomorphImage (closure {f.asFiber x})
  have h := fiber_point_dimension p f _ (f.asFiber x)
  rw [Scheme.Hom.fiberι_asFiber] at h
  rw [← he]
  refine ⟨isIrreducible_singleton.closure.image i i.continuous.continuousOn, ?_⟩
  have hd : dim (i '' closure {f.asFiber x}) = ptDim (f.asFiber x) := by
    unfold ptDim dim
    rw [← IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph]
  omega

/-- A component of a restricted fiber admits a generic point which has no
proper generalization in that fiber. -/
lemma IsComponent.exists_fiber_generic (ht : IsClosed T)
    {y : Y} {B : Set X} (hb : IsComponent B (T ∩ f ⁻¹' {y})) :
    ∃ b ∈ T, f b = y ∧ B = closure {b} ∩ f ⁻¹' {y} ∧
      ∀ t ∈ T, t ⤳ b → f t = f b → t = b := by
  obtain ⟨x, hx⟩ := hb.1.1.nonempty
  have hi := hb.1.1.isGenericPoint_genericPoint_closure
  let b := hb.1.1.genericPoint
  have hb' : b ∈ T := (hi.mem_closed_set_iff ht).mpr
    (closure_minimal (hb.1.2.trans Set.inter_subset_left) ht)
  have he : f b = y := by
    have hc : closure (f '' B) = closure {y} := by
      have : f '' B = {y} := Set.Subset.antisymm
        (Set.image_subset_iff.mpr (hb.1.2.trans Set.inter_subset_right))
        (Set.singleton_subset_iff.mpr ⟨x, hx, (hb.1.2 hx).2⟩)
      rw [this]
    have hg := hi.image f.continuous
    rw [closure_image_closure f.continuous, hc] at hg
    exact hg.eq isGenericPoint_closure
  have hB (t : X) (ht' : t ∈ T) (htb : t ⤳ b) (hft : f t = f b) :
      B = closure {t} ∩ f ⁻¹' {y} := by
    let A := closure {t} ∩ f ⁻¹' {y}
    have ha : IsIrreducible A := by
      rw [← isIrreducible_iff_closure]
      have : closure A = closure {t} := Set.Subset.antisymm
        (closure_minimal Set.inter_subset_left isClosed_closure)
        (closure_mono (Set.singleton_subset_iff.mpr ⟨subset_closure rfl, hft.trans he⟩))
      rw [this]
      exact isIrreducible_singleton.closure
    have hba : B ⊆ A := fun u hu =>
      ⟨(htb.trans (hi.specializes (subset_closure hu))).mem_closure, (hb.1.2 hu).2⟩
    exact Set.Subset.antisymm hba (hb.2 ⟨ha, fun u hu => ⟨(closure_minimal
      (Set.singleton_subset_iff.mpr ht') ht) hu.1, hu.2⟩⟩ hba)
  refine ⟨b, hb', he, hB b hb' specializes_rfl rfl, fun t ht' htb hft => ?_⟩
  have htB : t ∈ B := (hB t ht' htb hft).symm ▸ ⟨subset_closure rfl, hft.trans he⟩
  exact (Specializes.antisymm htb (hi.specializes (subset_closure htB))).eq

/-- Every component is the locus in the fiber of a point attaining the
relative dimension bound. -/
lemma UniformFibers.exists_generic (h' : UniformFibers f T e) (ht : IsClosed T)
    {y : Y} {B : Set X} (hb : IsComponent B (T ∩ f ⁻¹' {y})) :
    ∃ t ∈ B, f t = y ∧ ptDim t = ptDim y + e ∧ B = closure {t} ∩ f ⁻¹' {y} := by
  obtain ⟨b, hbt, rfl, hB, hmax⟩ := hb.exists_fiber_generic ht
  obtain ⟨t, ht', htb, hft, hd⟩ := h'.lift b hbt
  rw [hmax t ht' htb hft] at hd
  exact ⟨b, hB.symm ▸ ⟨subset_closure rfl, rfl⟩, rfl, hd, hB⟩

/-- The common dimension is the Krull dimension of every component of every
fiber, including those over nonclosed points. -/
lemma UniformFibers.dim_component [LocallyOfFiniteType f] (h : UniformFibers f S d)
    (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p] (hs : IsClosed S)
    {y : Y} {B : Set X} (hb : IsComponent B (S ∩ f ⁻¹' {y})) : dim B = d := by
  obtain ⟨t, _, he, hd, heq⟩ := h.exists_generic hs hb
  subst y
  rw [heq, (fiber_locus p f t).2]
  omega

/-- Equality in the relative dimension bound if the smaller set contains
a whole component of a fiber of the larger one. -/
lemma UniformFibers.eq_of_component (h : UniformFibers f S d) (h' : UniformFibers f T e)
    (hst : S ⊆ T) (ht : IsClosed T) {y : Y} {B : Set X}
    (hb : IsComponent B (T ∩ f ⁻¹' {y})) (hbs : B ⊆ S) : d = e := by
  obtain ⟨t, htB, rfl, hd, _⟩ := h'.exists_generic ht hb
  have le := h.bound t (hbs htB)
  exact le_antisymm (h.mono h' ⟨t, hbs htB⟩ hst) (by omega)

/-- Lemma 7.6. For a component dominating the chosen subvariety, the generic
lift stays in the component by maximality. -/
lemma UniformFibers.component_dimension (h : UniformFibers f S d)
    (hs : IsSubvariety S) {V : Set Y} (hv : IsSubvariety V)
    (ht : IsComponent T (S ∩ f ⁻¹' V)) (hdom : closure (f '' T) = V) :
    dim T - dim V = dim S - dim (closure (f '' S)) := by
  have hc := hs.isClosed.inter (hv.isClosed.preimage f.continuous)
  have ht' := ht.isSubvariety hc
  have hg := ht'.isIrreducible.isGenericPoint_genericPoint ht'.isClosed
  obtain ⟨t, hts, he, hf, hd⟩ := h.lift _ (ht.1.2 hg.mem).1
  have hsub : closure {t} ⊆ S ∩ f ⁻¹' V :=
    closure_minimal (Set.singleton_subset_iff.mpr
      ⟨hts, show f t ∈ V from hf.symm ▸ (ht.1.2 hg.mem).2⟩) hc
  have hgen : IsGenericPoint t T := by
    have hle : T ⊆ closure {t} := hg.def ▸ he.closure_subset
    exact Set.Subset.antisymm (ht.2 ⟨isIrreducible_singleton.closure, hsub⟩ hle) hle
  rw [ptDim_generic hgen, ptDim_generic (hg.image f.continuous), hdom, h.eq_dim_sub hs] at hd
  omega

end DistinguishedCategories
