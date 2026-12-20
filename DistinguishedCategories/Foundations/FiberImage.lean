/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Foundations.Products

/-!
# Irreducible presentations of weakly special subvarieties (Lemma 6.6)

Present a weakly special subvariety as the image of an entire irreducible fiber. This also
proves that distinguished maps preserve weakly special subvarieties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- A component is a maximal irreducible subset, even when the ambient set is reducible. -/
abbrev IsComponent {T : Type*} [TopologicalSpace T] (S A : Set T) :=
  Maximal (fun U => IsIrreducible U ∧ U ⊆ A) S

lemma IsComponent.isSubvariety {T : Scheme} {S A : Set T} (h : IsComponent S A)
    (hA : IsClosed A) : IsSubvariety S := by
  have hc := h.2 ⟨h.1.1.closure, closure_minimal h.1.2 hA⟩ subset_closure
  exact ⟨isClosed_of_closure_subset hc, h.1.1⟩

/-- An irreducible closed subset is contained in any closed piece containing its
generic point. This lets us work with covers without choosing component indices. -/
lemma IsSubvariety.exists_piece {T : Scheme} {S A : Set T} (h : IsSubvariety S)
    (hs : S ⊆ A) {P : Set T → Prop}
    (cover : ∀ x ∈ A, ∃ U, P U ∧ IsClosed U ∧ x ∈ U ∧ U ⊆ A) :
    ∃ U, P U ∧ S ⊆ U ∧ U ⊆ A := by
  have hg := h.isIrreducible.isGenericPoint_genericPoint h.isClosed
  obtain ⟨U, hU, hc, hx, hu⟩ := cover _ (hs hg.mem)
  exact ⟨U, hU, (hg.mem_closed_set_iff hc).mp hx, hu⟩

/-- A presentation by the image of one irreducible fiber. -/
def HasPresentation (S : Set (F.obj X).left) : Prop :=
  ∃ (Y Z : C) (f : Y ⟶ X) (g : Y ⟶ Z) (z : Point F Z),
    IsIrreducible ((F.map g).left ⁻¹' {z.val}) ∧
    (F.map f).left '' ((F.map g).left ⁻¹' {z.val}) = S

variable {F} {S : Set (F.obj X).left}

lemma HasPresentation.isWeaklySpecial (h : HasPresentation F S) : IsWeaklySpecial F S := by
  obtain ⟨Y, Z, f, g, z, hi, rfl⟩ := h
  have hirr := hi.image _ (F.map f).left.continuous.continuousOn
  exact ⟨⟨isClosed_fiberImage F f g z, hirr⟩, Y, Z, f, g, z,
    ⟨hirr, Set.Subset.rfl⟩, fun _ hT _ => hT.2⟩

/-- A finite fiber over a closed point consists of closed points. -/
lemma HasFiniteFibers.isClosed_of_apply {A B : Scheme} [JacobsonSpace A] {f : A ⟶ B}
    (hf : HasFiniteFibers f) (x : A) (hx : IsClosed {f x}) : IsClosed {x} := by
  let s := f ⁻¹' {f x}
  have he := (hx.preimage f.continuous).isClosedEmbedding_subtypeVal
  have : JacobsonSpace s := JacobsonSpace.of_isClosedEmbedding he
  have : Finite s := (hf _).to_subtype
  exact (mem_closedPoints_iff.mp (show (⟨x, rfl⟩ : s) ∈ Subtype.val ⁻¹' closedPoints A by
    rw [he.preimage_closedPoints]
    exact isClosed_singleton))

variable (F) in
/-- The factorization in (A4) provides a closed irreducible piece through every
point of an image of a fiber. -/
lemma exists_presentation_through (f : Y ⟶ X) (g : Y ⟶ Z) (z : Point F Z)
    (x : (F.obj X).left) (hx : x ∈ (F.map f).left '' ((F.map g).left ⁻¹' {z.val})) :
    ∃ U, HasPresentation F U ∧ x ∈ U ∧
      U ⊆ (F.map f).left '' ((F.map g).left ⁻¹' {z.val}) := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨W, T, p, q, r, comm, _, hp, hr, _, d, hd⟩ :=
    IsDistinguished.factorization (F := F) g
  obtain ⟨w, rfl⟩ := (F.map p).left.surjective y
  have eq (a : (F.obj W).left) :
      (F.map r).left ((F.map q).left a) = (F.map g).left ((F.map p).left a) := by
    rw [← map_comp_apply, ← map_comp_apply, comm]
  have hw : (F.map r).left ((F.map q).left w) = z.val := (eq w).trans hy
  let t : Point F T := ⟨(F.map q).left w, hr.isClosed_of_apply _ (hw.symm ▸
    (show IsClosed {z.val} from z.property))⟩
  have hi : IsIrreducible ((F.map q).left ⁻¹' {t.val}) :=
    isIrreducible_iff_irreducibleSpace.mpr
      (((F.map q).left.fiberHomeo t.val).irreducibleSpace_iff.mp (hd t.val).1)
  refine ⟨_, ⟨W, T, p ≫ f, q, t, hi, rfl⟩, ⟨w, rfl, map_comp_apply ..⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨(F.map p).left a, (eq a).symm.trans ((congrArg (F.map r).left ha).trans hw),
    (map_comp_apply ..).symm⟩

/-- Lemma 6.6, with the additional irreducibility of the presenting fiber. -/
lemma IsWeaklySpecial.presentation (h : IsWeaklySpecial F S) : HasPresentation F S := by
  obtain ⟨hs, Y, Z, f, g, z, hc⟩ := h
  have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  obtain ⟨U, hu, hx, hU⟩ := exists_presentation_through F f g z _ (hc.1.2 hg.mem)
  have hv := hu.isWeaklySpecial.1
  have hsu := (hg.mem_closed_set_iff hv.isClosed).mp hx
  rwa [Set.Subset.antisymm hsu (hc.2 ⟨hv.isIrreducible, hU⟩ hsu)]

/-- Image assertion of Lemma 6.7. -/
lemma IsWeaklySpecial.image (h : IsWeaklySpecial F S) (a : X ⟶ Y) :
    IsWeaklySpecial F ((F.map a).left '' S) := by
  obtain ⟨W, T, f, g, z, hi, rfl⟩ := h.presentation
  apply HasPresentation.isWeaklySpecial
  refine ⟨W, T, f ≫ a, g, z, hi, ?_⟩
  rw [F.map_comp, Over.comp_left, Set.image_image]
  rfl

end DistinguishedCategories
