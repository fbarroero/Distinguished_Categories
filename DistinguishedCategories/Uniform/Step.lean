/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Uniform.Fiber
public import DistinguishedCategories.Uniform.Generic

/-!
# The defect estimate for one more coordinate

Following Gabriel Dill's adaptation of OpenAI, Lemma 3.2, compare an optimal
subvariety in a fiber with an irreducible component containing it. We record
the defect of the ground-field locus of the prefix. This avoids any assumption
that special closures of tuples are products.

If t is the new tuple obtained from x by adjoining a point of A, we choose
it so that its ground-field locus is that of the entire slice of A over x.
Consequently every ground-field subvariety through t contains that slice
after base change. Moreover, `relative_ptDim_le` shows that the dimension of
the locus has increased by at least dim A. These are the two properties of
the generic choice used in the induction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

namespace Uniform

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- The fiber as a subset of the new coordinate. -/
def fiber (S : Set (F.obj (X ⨯ Y)).left) (y : Point F Y) : Set (F.obj X).left :=
  (F.map prod.fst).left '' (S ∩ (F.map prod.snd).left ⁻¹' {y.val})

variable {F}

lemma slice_le_iff {S : Set (F.obj (X ⨯ Y)).left} {y : Point F Y}
    {A : Set (F.obj X).left} : sliceAt A y ⊆ S ↔ A ⊆ fiber F S y := by
  obtain ⟨i, _, hi, hj, hk⟩ := exists_slice F X y
  constructor
  · intro h a ha
    exact ⟨i a, ⟨h ⟨by rw [Set.mem_preimage, hi]; exact ha, hj a⟩, hj a⟩, hi a⟩
  · intro h t ht
    obtain ⟨u, ⟨hu, he⟩, he'⟩ := h ht.1
    rwa [← hk t ht.2, ← he', hk u he]

lemma fiber_closed {S : Set (F.obj (X ⨯ Y)).left} (hs : IsClosed S) (y : Point F Y) :
    IsClosed (fiber F S y) := by
  obtain ⟨i, _, hi, hj, hk⟩ := exists_slice F X y
  have he : fiber F S y = i ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, he⟩, rfl⟩
      rwa [Set.mem_preimage, hk t he]
    · exact fun hz => ⟨i z, ⟨hz, hj z⟩, hi z⟩
  rw [he]
  exact hs.preimage i.continuous

/-- Failure to recover Z from S costs at least one unit of defect. -/
lemma defect_step {S : Set (F.obj (X ⨯ Y)).left} (hs : IsSubvariety S)
    {A V : Set (F.obj X).left} (ha : OptimalIn F A V) {y : Point F Y}
    (hsub : A ⊆ fiber F S y) (hle : fiber F S y ⊆ V)
    (hn : ¬IsComponent A (fiber F S y)) :
    defect F (closure ((F.map prod.snd).left '' S)) +
      dim (specialClosure F (sliceAt A y)) - dim (specialClosure F {y.val}) - dim A + 1 ≤
      defect F S := by
  obtain ⟨B, hb, hab⟩ := exists_component_over (fiber_closed hs.isClosed y) ha.subvariety hsub
  have hB := hb.isSubvariety (fiber_closed hs.isClosed y)
  have hlt := ha.lt B hB ⟨hab, fun h => hn ((Set.Subset.antisymm hab h).symm ▸ hb)⟩
    (hb.1.2.trans hle)
  have hc := (sliceAt_component_iff (F := F) (x := y) (B := S)).mpr hb
  have hd := component_dimension_lower (F.obj Y).hom (F.map prod.snd).left hs y.property hc
  rw [dim_slice hB] at hd
  have h₁ := specialClosure_dimension_drop_mono F prod.snd (hB.slice y) hs
    (hc.1.2.trans Set.inter_subset_left)
  rw [snd_slice hB, (show IsClosed {y.val} from y.property).closure_eq] at h₁
  have h₂ := specialClosure_dimension_drop_mono F prod.fst (ha.subvariety.slice y) (hB.slice y)
    (slice_mono y hab)
  rw [fst_slice, fst_slice, ha.subvariety.isClosed.closure_eq, hB.isClosed.closure_eq] at h₂
  unfold defect at *
  omega

variable (F)
variable (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] [CharZero L]

/-- Defect over K of the locus of an L-point. -/
def locusDefect (x : Point (baseChange F L) X) : ℤ :=
  dim (specialClosure (baseChange F L) {x.val}) - ptDim (projection F L X x.val)

omit [IsAlgClosed L] [CharZero L] in
lemma locusDefect_eq (x : Point (baseChange F L) X) :
    locusDefect F L x = defect F (closure {projection F L X x.val}) := by
  have hs := (isWeaklySpecial_singleton x).1
  unfold locusDefect defect ptDim
  rw [specialClosure_projection F L hs, Set.image_singleton,
    dim_extend F L ((isSubvariety_closure_point _).specialClosure F).isSubvariety]

/-- Every subvariety through x in the extended ambient set has defect
at least the defect of its locus minus r. -/
def Bound (V : Set (F.obj X).left) (x : Point (baseChange F L) X) (r : ℤ) : Prop :=
  ∀ T, IsSubvariety T → x.val ∈ T → T ⊆ projection F L X ⁻¹' V →
    locusDefect F L x ≤ defect (baseChange F L) T + r

omit [IsAlgClosed L] [CharZero L] in
lemma Bound.nonneg {V : Set (F.obj X).left} (hv : IsClosed V)
    {x : Point (baseChange F L) X} (hx : projection F L X x.val ∈ V)
    {r : ℤ} (h : Bound F L V x r) : 0 ≤ r := by
  have ha := isSubvariety_closure_point (projection F L X x.val)
  have le := h _ (ha.extend F L) (subset_closure rfl)
    (Set.preimage_mono (closure_minimal (Set.singleton_subset_iff.mpr hx) hv))
  rw [locusDefect_eq, defect_extend F L ha] at le
  omega

/-- Recovery from an optimal subvariety defined over the ground field. -/
def Recovers (S : Set (F.obj (X ⨯ Y)).left) (x : Point (baseChange F L) Y)
    (A : Set ((baseChange F L).obj X).left) : Prop :=
  ∃ W, OptimalIn F W S ∧ IsComponent A
    (fiber (baseChange F L) (projection F L (X ⨯ Y) ⁻¹' W) x)

/-- If one optimal subvariety is missed, adjoining a generic point of it
improves the bound simultaneously for all subvarieties through the new tuple. -/
lemma improve_bound (hL : Cardinal.aleph0 ≤ Algebra.trdeg K L)
    {V : Set (F.obj Y).left} (hv : IsClosed V)
    {S : Set (F.obj (X ⨯ Y)).left} (hs : IsClosed S)
    (hp : S ⊆ (F.map prod.snd).left ⁻¹' V)
    {x : Point (baseChange F L) Y} {r : ℤ} (h : Bound F L V x r)
    {A : Set ((baseChange F L).obj X).left}
    (ha : OptimalIn (baseChange F L) A
      (fiber (baseChange F L) (projection F L (X ⨯ Y) ⁻¹' S) x))
    (hn : ¬Recovers F L S x A) :
    ∃ t : Point (baseChange F L) (X ⨯ Y),
      ((baseChange F L).map prod.snd).left t.val = x.val ∧
      projection F L (X ⨯ Y) t.val ∈ S ∧ Bound F L S t (r - 1) := by
  let G := baseChange F L
  let p := (G.map (prod.snd : X ⨯ Y ⟶ Y)).left
  let q := projection F L (X ⨯ Y)
  have hc := ha.subvariety.slice x
  obtain ⟨t, ht, he⟩ := exists_generic_point_over L F hL hc
  have ht' : p t.val = x.val := ht.2
  have hq : q t.val ∈ S := (slice_le_iff.mpr ha.subset) ht
  have hsc : specialClosure G {t.val} = specialClosure G (sliceAt A x) := by
    rw [specialClosure_projection F L (isWeaklySpecial_singleton t).1,
      specialClosure_projection F L hc, Set.image_singleton, he]
  have sq := map_cartesian F L (prod.snd : X ⨯ Y ⟶ Y)
  have comm (z) : (F.map prod.snd).left (q z) = projection F L Y (p z) :=
    congrArg (fun f => f z) sq.w
  have hd : dim A ≤ ptDim (q t.val) - ptDim (projection F L Y x.val) := by
    have hg := hc.isIrreducible.isGenericPoint_genericPoint hc.isClosed
    let z := hc.isIrreducible.genericPoint
    have hz : p z = x.val := hg.mem.2
    have le := relative_ptDim_le sq (F.obj Y).hom (G.obj Y).hom z
    have ez : q t.val = q z := isGenericPoint_closure.eq
      (show IsGenericPoint (q z) (closure {q t.val}) by rw [he]; exact hg.image q.continuous)
    change ptDim z - ptDim (p z) ≤ ptDim (q z) - ptDim ((F.map prod.snd).left (q z)) at le
    rw [comm, hz, ptDim_point, sub_zero, ptDim_generic hg, dim_slice ha.subvariety, ← ez] at le
    exact le
  refine ⟨t, ht', hq, fun T hT htT hTS => ?_⟩
  obtain ⟨U, hu, htu, hdu⟩ := exists_optimalIn (F := G) hT hTS
  obtain ⟨W, hw, rfl⟩ := (optimalIn_extension_iff F L hs).mp hu
  have hA : sliceAt A x ⊆ q ⁻¹' W := by
    apply Set.image_subset_iff.mp
    refine subset_closure.trans ?_
    rw [← he]
    exact closure_minimal (Set.singleton_subset_iff.mpr (htu htT)) hw.subvariety.isClosed
  have inc : fiber G (q ⁻¹' W) x ⊆ fiber G (q ⁻¹' S) x :=
    Set.image_mono (Set.inter_subset_inter (Set.preimage_mono hw.subset) Set.Subset.rfl)
  have le := defect_step hu.subvariety ha (slice_le_iff.mp hA) inc
    (fun hcomp => hn ⟨W, hw, hcomp⟩)
  have hpv : p '' (q ⁻¹' W) ⊆ projection F L Y ⁻¹' V := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Set.mem_preimage, ← comm]
    exact hp (hw.subset hz)
  have prev := h _ (hu.subvariety.imageClosure p) (subset_closure ⟨t.val, htu htT, ht'⟩)
    (closure_minimal hpv (hv.preimage (projection F L Y).continuous))
  unfold locusDefect at *
  rw [hsc]
  dsimp only [p, q, G] at hd hdu prev ⊢
  omega

end Uniform
end DistinguishedCategories
