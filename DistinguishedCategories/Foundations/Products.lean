/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Foundations.Special

/-!
# Products, slices and images of fibers (Section 6)

Realize categorical products as scheme pullbacks. Use rational slices to prove closedness of
fiber images and lift pairs of points with matching images.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- The projections in (A1) form a pullback over the base field. -/
lemma product_isPullback (X Y : C) :
    IsPullback (F.map (prod.fst : X ⨯ Y ⟶ X)).left (F.map prod.snd).left
      (F.obj X).hom (F.obj Y).hom :=
  Over.isPullback_of_binaryFan_isLimit _ (isLimitOfHasBinaryProductOfPreservesLimit F X Y)

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F] in
/-- Evaluation of a distinguished composite on scheme points. -/
@[simp]
lemma map_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : (F.obj X).left) :
    (F.map (f ≫ g)).left x = (F.map g).left ((F.map f).left x) := by
  rw [F.map_comp, Over.comp_left, Scheme.Hom.comp_apply]

/-- Over a rational second coordinate the two projections determine a point uniquely.
The inverse to the first projection on this slice is continuous. -/
lemma exists_slice (X : C) (y : Point F Y) :
    ∃ i : (F.obj X).left ⟶ (F.obj (X ⨯ Y)).left,
      i ≫ (F.map prod.fst).left = 𝟙 _ ∧
      (∀ x, (F.map prod.fst).left (i x) = x) ∧
      (∀ x, (F.map prod.snd).left (i x) = y.val) ∧
      ∀ t, (F.map prod.snd).left t = y.val → i ((F.map prod.fst).left t) = t := by
  let p := pointOfClosedPoint (F.obj Y).hom y.val y.property
  have hp : p ≫ (F.obj Y).hom = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have h := product_isPullback F X Y
  let i := h.lift (𝟙 _) ((F.obj X).hom ≫ p) (by simp [hp])
  have hi : i ≫ (F.map prod.fst).left = 𝟙 _ := h.lift_fst ..
  have hj : i ≫ (F.map prod.snd).left = (F.obj X).hom ≫ p := h.lift_snd ..
  have fst (x) : (F.map prod.fst).left (i x) = x := by
    rw [← Scheme.Hom.comp_apply, hi]
    rfl
  refine ⟨i, hi, fst, fun x => ?_, fun t ht => ?_⟩
  · rw [← Scheme.Hom.comp_apply, hj, Scheme.Hom.comp_apply]
    exact pointOfClosedPoint_apply ..
  · have hs : IsPullback i (F.obj X).hom (F.map prod.snd).left p :=
      IsPullback.of_right (by rw [hi, hp]; exact .id_horiz _) hj h
    obtain ⟨x, rfl, _⟩ := Scheme.exists_preimage_of_isPullback hs t
      (IsLocalRing.closedPoint K) (ht.trans (pointOfClosedPoint_apply _ _ _ _).symm)
    rw [fst]

/-- Pairing two rational points cuts out simultaneous fibers by one fiber. -/
lemma exists_pair_point (x : Point F X) (y : Point F Y) :
    ∃ t : Point F (X ⨯ Y), ∀ u, u = t.val ↔
      (F.map prod.fst).left u = x.val ∧ (F.map prod.snd).left u = y.val := by
  obtain ⟨i, _, hi, hj, hk⟩ := exists_slice F X y
  have e : {i x.val} = (F.map prod.fst).left ⁻¹' {x.val} ∩
      (F.map prod.snd).left ⁻¹' {y.val} := by
    ext u
    exact ⟨fun h => h ▸ ⟨hi _, hj _⟩, fun ⟨a, b⟩ => (hk u b).symm.trans (congrArg i a)⟩
  have hc : IsClosed {i x.val} := by
    rw [e]
    exact (IsClosed.preimage (F.map prod.fst).left.continuous x.property).inter
      (IsClosed.preimage (F.map prod.snd).left.continuous y.property)
  exact ⟨⟨_, hc⟩, fun u => Set.ext_iff.mp e u⟩

/-- Lemma 6.2. Pull the distinguished image of the paired morphism back along
the slice with second coordinate `z`. -/
lemma isClosed_fiberImage (f : X ⟶ Y) (g : X ⟶ Z) (z : Point F Z) :
    IsClosed ((F.map f).left '' ((F.map g).left ⁻¹' {z.val})) := by
  obtain ⟨i, _, hi, hj, hk⟩ := exists_slice F Y z
  let a := (F.map (prod.lift f g)).left
  have e : (F.map f).left '' ((F.map g).left ⁻¹' {z.val}) = i ⁻¹' Set.range a := by
    have e₁ (x) : (F.map prod.fst).left (a x) = (F.map f).left x := by
      unfold a
      rw [← map_comp_apply, prod.lift_fst]
    have e₂ (x) : (F.map prod.snd).left (a x) = (F.map g).left x := by
      unfold a
      rw [← map_comp_apply, prod.lift_snd]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by rw [← e₁, hk _ ((e₂ x).trans hx)]⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (e₂ x).symm.trans (hx ▸ hj y), (e₁ x).symm.trans (hx ▸ hi y)⟩
  rw [e]
  exact (IsDistinguished.closedRange (F := F) (prod.lift f g)).preimage i.continuous

/-- Every pair with matching images lifts to a distinguished span whose
two composites agree on all points. The chosen pair need not consist of closed points. -/
lemma exists_span (f : X ⟶ Z) (g : Y ⟶ Z) (x : (F.obj X).left) (y : (F.obj Y).left)
    (hxy : (F.map f).left x = (F.map g).left y) :
    ∃ (W : C) (a : W ⟶ X) (b : W ⟶ Y) (w : (F.obj W).left),
      (F.map a).left w = x ∧ (F.map b).left w = y ∧
      ∀ t, (F.map (a ≫ f)).left t = (F.map (b ≫ g)).left t := by
  let p := pullback.fst (F.map f).left (F.map g).left
  let q := pullback.snd (F.map f).left (F.map g).left
  have hpq : p ≫ (F.map f).left = q ≫ (F.map g).left := pullback.condition
  have hbase : p ≫ (F.obj X).hom = q ≫ (F.obj Y).hom := by
    simpa only [Category.assoc, Over.w] using congrArg (· ≫ (F.obj Z).hom) hpq
  have h := product_isPullback F X Y
  let l := h.lift p q hbase
  have hl : l ≫ (F.map prod.fst).left = p := h.lift_fst ..
  have hr : l ≫ (F.map prod.snd).left = q := h.lift_snd ..
  let u := (F.map (prod.fst ≫ f : X ⨯ Y ⟶ Z)).left
  let v := (F.map (prod.snd ≫ g : X ⨯ Y ⟶ Z)).left
  have he : l ≫ u = l ≫ v := by
    unfold u v
    rw [F.map_comp, F.map_comp, Over.comp_left, Over.comp_left, ← Category.assoc, hl,
      ← Category.assoc, hr, hpq]
  obtain ⟨t, ht, ht'⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  have hm : l t ∈ fiberProductLocus F f g :=
    ⟨equalizer.lift l he t, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩
  obtain ⟨n, W, k, hk⟩ := IsDistinguished.fiberProducts (F := F) f g
  rw [← hk, Set.mem_iUnion] at hm
  obtain ⟨i, w, hw⟩ := hm
  refine ⟨W i, k i ≫ prod.fst, k i ≫ prod.snd, w, ?_, ?_, fun s => ?_⟩
  · rw [map_comp_apply, hw, ← Scheme.Hom.comp_apply, hl]
    exact ht
  · rw [map_comp_apply, hw, ← Scheme.Hom.comp_apply, hr]
    exact ht'
  · have hs : (F.map (k i)).left s ∈ fiberProductLocus F f g := by
      rw [← hk]
      exact Set.mem_iUnion.mpr ⟨i, s, rfl⟩
    obtain ⟨a, ha⟩ := hs
    rw [Category.assoc, Category.assoc, map_comp_apply F (k i), map_comp_apply F (k i), ← ha,
      ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, equalizer.condition]

end DistinguishedCategories
