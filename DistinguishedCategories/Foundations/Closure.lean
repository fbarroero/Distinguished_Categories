/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Foundations.Intersection
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Special and weakly special closures (Definition 7.1)

Construct the smallest special and weakly special subvarieties containing a given subvariety
and show how these closures behave under distinguished maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}

variable
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]
in
instance (X : C) : AlgebraicGeometry.IsNoetherian (F.obj X).left :=
  @AlgebraicGeometry.IsNoetherian.mk _ (LocallyOfFiniteType.isLocallyNoetherian (F.obj X).hom)
    (QuasiCompact.compactSpace_of_compactSpace (F.obj X).hom)

/-- In a Noetherian space, a family of closed supersets which can be refined
inside every binary intersection has a least member. -/
lemma sInter_mem_of_refines {A : Type*} [TopologicalSpace A] [TopologicalSpace.NoetherianSpace A]
    {P : Set A → Prop} (htop : P Set.univ) (hc : ∀ S, P S → IsClosed S)
    (hi : ∀ S T, P S → P T → ∃ U, P U ∧ U ⊆ S ∩ T) : P (⋂₀ {S | P S}) := by
  obtain ⟨S, hS, hmin⟩ := WellFoundedLT.exists_minimal inferInstance
    {S : TopologicalSpace.Closeds A | P S} ⟨⊤, htop⟩
  have he : ⋂₀ {T | P T} = (S : Set A) := by
    refine Set.Subset.antisymm (Set.sInter_subset_of_mem hS) (Set.subset_sInter fun T hT => ?_)
    obtain ⟨U, hU, hu⟩ := hi S T hS hT
    have le : S ≤ (⟨U, hc U hU⟩ : TopologicalSpace.Closeds A) :=
      hmin hU (hu.trans Set.inter_subset_left)
    exact Set.Subset.trans le (hu.trans Set.inter_subset_right)
  rw [he]
  exact hS

variable {V W : Set (F.obj X).left}

/-- The special closure, defined by intersection. -/
def specialClosure (V : Set (F.obj X).left) : Set (F.obj X).left :=
  ⋂₀ {S | IsSpecial F S ∧ V ⊆ S}

lemma subset_specialClosure (V : Set (F.obj X).left) : V ⊆ specialClosure F V :=
  Set.subset_sInter fun _ h => h.2

variable {F} in
lemma IsSpecial.closure_subset (h : IsSpecial F W) (hV : V ⊆ W) :
    specialClosure F V ⊆ W :=
  Set.sInter_subset_of_mem ⟨h, hV⟩

lemma specialClosure_mono (h : V ⊆ W) : specialClosure F V ⊆ specialClosure F W :=
  Set.subset_sInter fun _ hS => IsSpecial.closure_subset hS.1 (h.trans hS.2)

variable
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]
in
lemma IsSubvariety.specialClosure (h : IsSubvariety V) :
    IsSpecial F (DistinguishedCategories.specialClosure F V) := by
  apply And.left (b := V ⊆ DistinguishedCategories.specialClosure F V)
  apply sInter_mem_of_refines (P := fun S => IsSpecial F S ∧ V ⊆ S)
  · exact ⟨(isSpecial_univ F X), Set.subset_univ _⟩
  · exact fun _ hS => hS.1.isSubvariety.isClosed
  · intro S T hS hT
    obtain ⟨U, hu, hv, he⟩ := hS.1.inter_piece hT.1 h (Set.subset_inter hS.2 hT.2)
    exact ⟨U, ⟨hu, hv⟩, he⟩

variable {F} in
lemma IsSpecial.closure_eq (h : IsSpecial F V) : specialClosure F V = V :=
  Set.Subset.antisymm (h.closure_subset Set.Subset.rfl) (subset_specialClosure F V)

variable
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]
in
/-- Distinguished images commute with special closure after taking Zariski
closure on the target. -/
lemma specialClosure_image (f : X ⟶ Y) (h : IsSubvariety V) :
    specialClosure F (closure ((F.map f).left '' V)) =
      (F.map f).left '' specialClosure F V := by
  have hi := (h.specialClosure F).image f
  refine Set.Subset.antisymm (hi.closure_subset
    (closure_minimal (Set.image_mono (subset_specialClosure F V)) hi.isSubvariety.isClosed)) ?_
  have hv : IsSubvariety (closure ((F.map f).left '' V)) :=
    ⟨isClosed_closure, (h.isIrreducible.image _ (F.map f).left.continuous.continuousOn).closure⟩
  obtain ⟨U, hu, hsu, hus⟩ := (isSpecial_univ F X).inter_preimage_piece
    (hv.specialClosure F) f h (Set.subset_inter (Set.subset_univ _)
      (Set.image_subset_iff.mp (subset_closure.trans (subset_specialClosure F _))))
  exact Set.image_subset_iff.mpr ((hu.closure_subset hsu).trans (hus.trans Set.inter_subset_right))

/-- The weakly special closure, defined by intersection. -/
def weaklySpecialClosure (V : Set (F.obj X).left) : Set (F.obj X).left :=
  ⋂₀ {S | IsWeaklySpecial F S ∧ V ⊆ S}

lemma subset_weaklySpecialClosure (V : Set (F.obj X).left) : V ⊆ weaklySpecialClosure F V :=
  Set.subset_sInter fun _ h => h.2

variable {F} in
lemma IsWeaklySpecial.closure_subset (h : IsWeaklySpecial F W) (hV : V ⊆ W) :
    weaklySpecialClosure F V ⊆ W :=
  Set.sInter_subset_of_mem ⟨h, hV⟩

lemma weaklySpecialClosure_mono (h : V ⊆ W) : weaklySpecialClosure F V ⊆ weaklySpecialClosure F W :=
  Set.subset_sInter fun _ hS => IsWeaklySpecial.closure_subset hS.1 (h.trans hS.2)

variable
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]
in
lemma IsSubvariety.weaklySpecialClosure (h : IsSubvariety V) :
    IsWeaklySpecial F (DistinguishedCategories.weaklySpecialClosure F V) := by
  apply And.left (b := V ⊆ DistinguishedCategories.weaklySpecialClosure F V)
  apply sInter_mem_of_refines (P := fun S => IsWeaklySpecial F S ∧ V ⊆ S)
  · exact ⟨(isSpecial_univ F X).isWeaklySpecial, Set.subset_univ _⟩
  · exact fun _ hS => hS.1.1.isClosed
  · intro S T hS hT
    obtain ⟨U, hu, hv, he⟩ := hS.1.inter_piece hT.1 h (Set.subset_inter hS.2 hT.2)
    exact ⟨U, ⟨hu, hv⟩, he⟩

variable {F} in
lemma IsWeaklySpecial.closure_eq (h : IsWeaklySpecial F V) : weaklySpecialClosure F V = V :=
  Set.Subset.antisymm (h.closure_subset Set.Subset.rfl) (subset_weaklySpecialClosure F V)

variable
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]
in
/-- Distinguished images commute with weakly special closure after taking Zariski
closure on the target. -/
lemma weaklySpecialClosure_image (f : X ⟶ Y) (h : IsSubvariety V) :
    weaklySpecialClosure F (closure ((F.map f).left '' V)) =
      (F.map f).left '' weaklySpecialClosure F V := by
  have hi := (h.weaklySpecialClosure F).image f
  refine Set.Subset.antisymm (hi.closure_subset
    (closure_minimal (Set.image_mono (subset_weaklySpecialClosure F V)) hi.1.isClosed)) ?_
  have hv : IsSubvariety (closure ((F.map f).left '' V)) :=
    ⟨isClosed_closure, (h.isIrreducible.image _ (F.map f).left.continuous.continuousOn).closure⟩
  obtain ⟨U, hu, hsu, hus⟩ := (isSpecial_univ F X).isWeaklySpecial.inter_preimage_piece
    (hv.weaklySpecialClosure F) f h (Set.subset_inter (Set.subset_univ _)
      (Set.image_subset_iff.mp (subset_closure.trans (subset_weaklySpecialClosure F _))))
  exact Set.image_subset_iff.mpr ((hu.closure_subset hsu).trans (hus.trans Set.inter_subset_right))

variable
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

lemma weaklySpecialClosure_subset_specialClosure (h : IsSubvariety V) :
    weaklySpecialClosure F V ⊆ specialClosure F V :=
  (h.specialClosure F).isWeaklySpecial.closure_subset (subset_specialClosure F V)

lemma specialClosure_weaklySpecialClosure (h : IsSubvariety V) :
    specialClosure F (weaklySpecialClosure F V) = specialClosure F V :=
  Set.Subset.antisymm
    ((h.specialClosure F).closure_subset (weaklySpecialClosure_subset_specialClosure F h))
    (specialClosure_mono F (subset_weaklySpecialClosure F V))

end DistinguishedCategories
