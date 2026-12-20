/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Foundations.FiberImage

/-!
# Preimages and intersections (Lemmas 6.7 and 6.8)

Prove that irreducible components of inverse images and intersections preserve both
specialness and weak specialness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {S : Set (F.obj X).left} {T : Set (F.obj Y).left}

/-- Find a special piece through a given point of a relative intersection. -/
lemma IsSpecial.inter_preimage_through (hS : IsSpecial F S) (hT : IsSpecial F T)
    (f : X ⟶ Y) (x : (F.obj X).left) (hx : x ∈ S ∩ (F.map f).left ⁻¹' T) :
    ∃ U, IsSpecial F U ∧ x ∈ U ∧ U ⊆ S ∩ (F.map f).left ⁻¹' T := by
  obtain ⟨A, a, rfl⟩ := hS
  obtain ⟨B, b, rfl⟩ := hT
  obtain ⟨⟨u, rfl⟩, v, hv⟩ := hx
  obtain ⟨W, p, q, w, hw, _, e⟩ := exists_span F (a ≫ f) b u v
    ((map_comp_apply ..).trans hv.symm)
  refine ⟨_, isSpecial_range F (p ≫ a), ⟨w, by rw [map_comp_apply, hw]⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine ⟨⟨(F.map p).left t, (map_comp_apply ..).symm⟩, (F.map q).left t, ?_⟩
  simpa only [map_comp_apply] using (e t).symm

/-- Two fiber conditions can be imposed simultaneously by pairing their target points. -/
lemma IsWeaklySpecial.inter_preimage_through (hS : IsWeaklySpecial F S)
    (hT : IsWeaklySpecial F T) (f : X ⟶ Y) (x : (F.obj X).left)
    (hx : x ∈ S ∩ (F.map f).left ⁻¹' T) :
    ∃ U, IsWeaklySpecial F U ∧ x ∈ U ∧ U ⊆ S ∩ (F.map f).left ⁻¹' T := by
  obtain ⟨A, P, a, g, z, _, rfl⟩ := hS.presentation
  obtain ⟨B, Q, b, h, z', _, rfl⟩ := hT.presentation
  obtain ⟨⟨u, hu, rfl⟩, v, hv, he⟩ := hx
  obtain ⟨W, p, q, w, hp, hq, e⟩ := exists_span F (a ≫ f) b u v
    ((map_comp_apply ..).trans he.symm)
  obtain ⟨t, ht⟩ := exists_pair_point F z z'
  let k := prod.lift (p ≫ g) (q ≫ h)
  have cond (s : (F.obj W).left) : (F.map k).left s = t.val ↔
      (F.map g).left ((F.map p).left s) = z.val ∧
      (F.map h).left ((F.map q).left s) = z'.val := by
    rw [ht, ← map_comp_apply, ← map_comp_apply F k prod.snd]
    unfold k
    rw [prod.lift_fst, prod.lift_snd, map_comp_apply, map_comp_apply]
  obtain ⟨U, hU, hmem, hsub⟩ := exists_presentation_through F (p ≫ a) k t
    ((F.map a).left u) ⟨w, (cond w).mpr (by rw [hp, hq]; exact ⟨hu, hv⟩),
      by rw [map_comp_apply, hp]⟩
  refine ⟨U, hU.isWeaklySpecial, hmem, hsub.trans ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨hs₁, hs₂⟩ := (cond s).mp hs
  refine ⟨⟨(F.map p).left s, hs₁, (map_comp_apply ..).symm⟩, (F.map q).left s, hs₂, ?_⟩
  simpa only [map_comp_apply] using (e s).symm

/-- A subvariety inside a relative intersection lies in a special piece. -/
lemma IsSpecial.inter_preimage_piece (hS : IsSpecial F S) (hT : IsSpecial F T)
    (f : X ⟶ Y) {V : Set (F.obj X).left} (hV : IsSubvariety V)
    (hv : V ⊆ S ∩ (F.map f).left ⁻¹' T) :
    ∃ U, IsSpecial F U ∧ V ⊆ U ∧ U ⊆ S ∩ (F.map f).left ⁻¹' T := by
  apply hV.exists_piece hv
  intro x hx
  obtain ⟨U, hu, h⟩ := hS.inter_preimage_through hT f x hx
  exact ⟨U, hu, hu.isSubvariety.isClosed, h⟩

/-- A subvariety inside a relative intersection lies in a weakly special piece. -/
lemma IsWeaklySpecial.inter_preimage_piece (hS : IsWeaklySpecial F S)
    (hT : IsWeaklySpecial F T) (f : X ⟶ Y) {V : Set (F.obj X).left} (hV : IsSubvariety V)
    (hv : V ⊆ S ∩ (F.map f).left ⁻¹' T) :
    ∃ U, IsWeaklySpecial F U ∧ V ⊆ U ∧ U ⊆ S ∩ (F.map f).left ⁻¹' T := by
  apply hV.exists_piece hv
  intro x hx
  obtain ⟨U, hu, h⟩ := hS.inter_preimage_through hT f x hx
  exact ⟨U, hu, hu.1.isClosed, h⟩

/-- Lemma 6.7 for special subvarieties. -/
lemma IsSpecial.preimage_component (hT : IsSpecial F T) (f : X ⟶ Y)
    (hc : IsComponent S ((F.map f).left ⁻¹' T)) : IsSpecial F S := by
  have hs := hc.isSubvariety (hT.isSubvariety.isClosed.preimage (F.map f).left.continuous)
  obtain ⟨U, hu, hsu, hus⟩ := (isSpecial_univ F X).inter_preimage_piece hT f hs
    (Set.subset_inter (Set.subset_univ _) hc.1.2)
  rwa [Set.Subset.antisymm hsu
    (hc.2 ⟨hu.isSubvariety.isIrreducible, hus.trans Set.inter_subset_right⟩ hsu)]

/-- A special piece containing a specified irreducible closed subset. -/
lemma IsSpecial.inter_piece {T V : Set (F.obj X).left} (hS : IsSpecial F S) (hT : IsSpecial F T)
    (hV : IsSubvariety V) (hv : V ⊆ S ∩ T) :
    ∃ U, IsSpecial F U ∧ V ⊆ U ∧ U ⊆ S ∩ T := by
  have e : (F.map (𝟙 X)).left ⁻¹' T = T := by rw [F.map_id, Over.id_left]; rfl
  simpa only [e] using hS.inter_preimage_piece hT (𝟙 X) hV (by rwa [e])

/-- Lemma 6.8 for special subvarieties. -/
lemma IsSpecial.inter_component {T V : Set (F.obj X).left} (hS : IsSpecial F S)
    (hT : IsSpecial F T) (hc : IsComponent V (S ∩ T)) : IsSpecial F V := by
  have hv := hc.isSubvariety (hS.isSubvariety.isClosed.inter hT.isSubvariety.isClosed)
  obtain ⟨U, hu, hvu, hus⟩ := hS.inter_piece hT hv hc.1.2
  rwa [Set.Subset.antisymm hvu (hc.2 ⟨hu.isSubvariety.isIrreducible, hus⟩ hvu)]

/-- Lemma 6.7 for weakly special subvarieties. -/
lemma IsWeaklySpecial.preimage_component (hT : IsWeaklySpecial F T) (f : X ⟶ Y)
    (hc : IsComponent S ((F.map f).left ⁻¹' T)) : IsWeaklySpecial F S := by
  have hs := hc.isSubvariety (hT.1.isClosed.preimage (F.map f).left.continuous)
  obtain ⟨U, hu, hsu, hus⟩ := (isSpecial_univ F X).isWeaklySpecial.inter_preimage_piece hT f hs
    (Set.subset_inter (Set.subset_univ _) hc.1.2)
  rwa [Set.Subset.antisymm hsu
    (hc.2 ⟨hu.1.isIrreducible, hus.trans Set.inter_subset_right⟩ hsu)]

/-- A weakly special piece containing a specified irreducible closed subset. -/
lemma IsWeaklySpecial.inter_piece {T V : Set (F.obj X).left} (hS : IsWeaklySpecial F S)
    (hT : IsWeaklySpecial F T)
    (hV : IsSubvariety V) (hv : V ⊆ S ∩ T) :
    ∃ U, IsWeaklySpecial F U ∧ V ⊆ U ∧ U ⊆ S ∩ T := by
  have e : (F.map (𝟙 X)).left ⁻¹' T = T := by rw [F.map_id, Over.id_left]; rfl
  simpa only [e] using hS.inter_preimage_piece hT (𝟙 X) hV (by rwa [e])

/-- Lemma 6.8 for weakly special subvarieties. -/
lemma IsWeaklySpecial.inter_component {T V : Set (F.obj X).left} (hS : IsWeaklySpecial F S)
    (hT : IsWeaklySpecial F T) (hc : IsComponent V (S ∩ T)) : IsWeaklySpecial F V := by
  have hv := hc.isSubvariety (hS.1.isClosed.inter hT.1.isClosed)
  obtain ⟨U, hu, hvu, hus⟩ := hS.inter_piece hT hv hc.1.2
  rwa [Set.Subset.antisymm hvu (hc.2 ⟨hu.1.isIrreducible, hus⟩ hvu)]

end DistinguishedCategories
