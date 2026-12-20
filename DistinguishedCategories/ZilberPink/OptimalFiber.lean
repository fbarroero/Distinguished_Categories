/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.ZilberPink.FiniteFibers
public import DistinguishedCategories.ZilberPink.ZeroDefect
public import DistinguishedCategories.Optimality.WeakFiniteness

/-!
# Optimal subvarieties in a fixed family of fibers (Theorem 10.7)

Control optimal subvarieties arising from one family of fibers by lifting components and
applying finiteness in lower dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {V W : Set (F.obj X).left} {m d : ℕ}

lemma dim_singleton (y : Point F Y) : dim {y.val} = 0 := by
  obtain ⟨n, hn, _⟩ := point_dimension (F.obj Y).hom y.val
  rw [(show IsClosed {y.val} from y.property).closure_eq] at hn
  have he := hn.ge.trans (topologicalKrullDim_zero_of_discreteTopology _)
  have : n ≤ 0 := by exact_mod_cast he
  rw [dim_of_eq hn, Nat.eq_zero_of_le_zero this, Nat.cast_zero]

lemma weaklySpecialClosure_subset_fiber (h : IsSubvariety W) (f : X ⟶ Y)
    (y : Point F Y) (hw : W ⊆ (F.map f).left ⁻¹' {y.val}) :
    weaklySpecialClosure F W ⊆ (F.map f).left ⁻¹' {y.val} := by
  obtain ⟨U, hu, hwU, he⟩ := (isSpecial_univ F X).isWeaklySpecial.inter_preimage_piece
    (isWeaklySpecial_singleton y) f h (Set.subset_inter (Set.subset_univ _) hw)
  exact (hu.closure_subset hwU).trans (he.trans Set.inter_subset_right)

lemma IsWeaklyOptimal.fiber_component (h : IsWeaklyOptimal F W V) (f : X ⟶ Y)
    (y : Point F Y) (hc : IsComponent (weaklySpecialClosure F W) ((F.map f).left ⁻¹' {y.val})) :
    IsComponent W (V ∩ (F.map f).left ⁻¹' {y.val}) := by
  have hw := (subset_weaklySpecialClosure F W).trans hc.1.2
  refine ⟨⟨h.subvariety.isIrreducible, Set.subset_inter h.subset hw⟩, fun T ht hwt => ?_⟩
  have hu : IsSubvariety (closure T) := ⟨isClosed_closure, ht.1.closure⟩
  have hle := closure_minimal ht.2 (h.ambient.isClosed.inter
    ((show IsClosed {y.val} from y.property).preimage (F.map f).left.continuous))
  have hs := weaklySpecialClosure_subset_fiber hu f y (hle.trans Set.inter_subset_right)
  have hg := hu.weaklySpecialClosure F |>.1
  have hx := hg.isIrreducible.isGenericPoint_genericPoint hg.isClosed
  obtain ⟨e, he⟩ := uniform_univ F f
  have hd := he.bound _ (Set.mem_univ hg.isIrreducible.genericPoint)
  rw [ptDim_generic hx, show (F.map f).left _ = y.val from hs hx.mem] at hd
  have heq := he.dim_component (F.obj Y).hom isClosed_univ (y := y.val)
    (B := weaklySpecialClosure F W) (by rwa [Set.univ_inter])
  have hy : ptDim y.val = 0 := by
    rw [ptDim, (show IsClosed {y.val} from y.property).closure_eq]
    exact dim_singleton y
  by_contra hn
  have hwu : W ⊂ closure T := ⟨hwt.trans subset_closure, fun he => hn (subset_closure.trans he)⟩
  have lt := h.lt _ hu hwu (hle.trans Set.inter_subset_left)
  have le := dim_mono (F.obj X).hom h.subvariety hu hwu.1
  unfold weakDefect at lt
  omega

/-- A component in (A5) lifts to a whole fiber component of the parameter map. -/
lemma FiberFamily.lift_component (A : FiberFamily X)
    (hf : HasFiniteFibers (F.map A.projection).left) (z : Point F A.parameter)
    (h : IsSubvariety W) (hc : IsComponent (weaklySpecialClosure F W) (A.member F z)) :
    ∃ T : Set (F.obj A.source).left, IsSubvariety T ∧
      closure ((F.map A.projection).left '' T) = W ∧
      IsComponent (weaklySpecialClosure F T) ((F.map A.index).left ⁻¹' {z.val}) := by
  let f := (F.map A.projection).left
  let g := (F.map A.index).left
  have hg := h.isIrreducible.isGenericPoint_genericPoint h.isClosed
  obtain ⟨x, hx, he⟩ := hc.1.2 (subset_weaklySpecialClosure F W hg.mem)
  have ht := isSubvariety_closure_point x
  have eq : closure (f '' closure {x}) = W := by
    rw [closure_image_closure f.continuous, Set.image_singleton, he, hg.def]
  have hz := (show IsClosed {z.val} from z.property).preimage g.continuous
  have hs := weaklySpecialClosure_subset_fiber ht A.index z
    (closure_minimal (Set.singleton_subset_iff.mpr hx) hz)
  have hu := (ht.weaklySpecialClosure F).1
  have him : f '' weaklySpecialClosure F (closure {x}) = weaklySpecialClosure F W :=
    (weaklySpecialClosure_image F A.projection ht).symm.trans (congrArg (weaklySpecialClosure F) eq)
  refine ⟨_, ht, eq, ⟨hu.isIrreducible, hs⟩, fun B hb hsub => ?_⟩
  have hB : IsSubvariety (closure B) := ⟨isClosed_closure, hb.1.closure⟩
  have le := hsub.trans subset_closure
  have hB' := closure_minimal hb.2 hz
  have hwe : weaklySpecialClosure F W ⊆ f '' closure B := him.ge.trans (Set.image_mono le)
  have hWB := hc.2 ⟨hB.isIrreducible.image f f.continuous.continuousOn,
    Set.image_mono hB'⟩ hwe
  have heq : f '' closure B = f '' weaklySpecialClosure F (closure {x}) :=
    (Set.Subset.antisymm hWB hwe).trans him.symm
  have hd := hf.dim_imageClosure (F.obj X).hom hB
  rw [heq, hf.dim_imageClosure (F.obj X).hom hu] at hd
  by_contra hn
  exact (dim_strict (F.obj A.source).hom hu hB
    ⟨le, fun h' => hn (Set.Subset.trans subset_closure h')⟩).ne hd

/-- In a smooth restriction meeting a positive-dimensional subvariety mapped
to a point, the dimension of the image drops. -/
lemma image_dimension_drop (h : IsOptimal F W V) (f : X ⟶ Y)
    (hs : HasSmoothRestriction (F.map f).left V W) (y : Point F Y)
    (he : closure ((F.map f).left '' W) = {y.val}) (hp : 0 < dim W) :
    dim (closure ((F.map f).left '' V)) < dim V := by
  let g := (F.map f).left
  have le : closure (g '' W) ⊆ closure (g '' V) := closure_mono (Set.image_mono h.subset)
  have he' : dim (closure (g '' W)) = 0 := by rw [he, dim_singleton y]
  rcases le.eq_or_ssubset with eq|lt
  · rw [← eq, he']
    exact hp.trans_le (dim_mono (F.obj X).hom h.subvariety h.ambient h.subset)
  obtain ⟨U, hu, _, huv, _, hd⟩ := hs.lift (F.obj Y).hom h.subvariety h.ambient h.subset
    (h.ambient.imageClosure g) lt Set.Subset.rfl
  have := dim_mono (F.obj X).hom hu h.ambient huv
  rw [he'] at hd
  change _ - _ ≤ dim U - dim (closure (g '' V)) at hd
  change dim (closure (g '' V)) < _
  omega

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F] in
/-- On a proper closed subset, finiteness in smaller dimension suffices. -/
lemma ZP.finite_on_proper_closed [TopologicalSpace.NoetherianSpace (F.obj X).left]
    [LocallyOfFiniteType (F.obj X).hom] (h : ZP F X m d) (hv : IsSubvariety V)
    (hm : dim V ≤ (m : ℤ) + 1) {T : Set (F.obj X).left} (ht : IsClosed T) (hne : ¬ V ⊆ T) :
    {W ∈ boundedOptimal F V d | W ⊆ T}.Finite := by
  obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover (hv.isClosed.inter ht)
  have hall : (⋃ U ∈ C, boundedOptimal F (X := X) U d).Finite := by
    refine hc.biUnion fun U hu => ?_
    obtain ⟨hU, hle⟩ := hcl U hu
    have lt := dim_strict (F.obj X).hom hU hv
      ⟨hle.trans Set.inter_subset_left, fun he => hne (he.trans (hle.trans Set.inter_subset_right))⟩
    exact h U hU (by omega)
  refine hall.subset fun W hw => ?_
  obtain ⟨U, hu, hwu⟩ := he W hw.1.1.subvariety (Set.subset_inter hw.1.1.subset hw.2)
  obtain ⟨hU, hle⟩ := hcl U hu
  exact Set.mem_biUnion hu ⟨hw.1.1.restrict hU hwu (hle.trans Set.inter_subset_left), hw.1.2⟩

/-- For a fixed parameter map, the positive-dimensional optimal subvarieties
whose weak closures are fiber components form a finite set. -/
lemma finite_optimal_fiber (hX : ZP F X m d) (hY : ZP F Y m d) (hv : IsSubvariety V)
    (hm : dim V ≤ (m : ℤ) + 1) (f : X ⟶ Y) :
    {W ∈ boundedOptimal F V d | 0 < dim W ∧ ∃ y : Point F Y,
      IsComponent (weaklySpecialClosure F W) ((F.map f).left ⁻¹' {y.val})}.Finite := by
  let g := (F.map f).left
  obtain ⟨U, hu, hx, hr⟩ := hv.exists_smooth_restriction (F.obj Y).hom g
  have hbad := hX.finite_on_proper_closed hv hm hu.isClosed_compl (fun h =>
    h (hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed).mem hx)
  let A := {T ∈ boundedOptimal F (closure (g '' V)) d | dim (closure (g '' V)) ≤ m}
  have ha : A.Finite := by
    by_cases h : dim (closure (g '' V)) ≤ m
    · exact (hY _ (hv.imageClosure g) h).subset (fun _ hw => hw.1)
    · simp [A, h]
  have hgood := ha.biUnion fun T ht => finite_components
    (hv.isClosed.inter (ht.1.1.subvariety.isClosed.preimage g.continuous))
  refine (hbad.union hgood).subset ?_
  rintro W ⟨⟨hw, hd⟩, hp, y, hc⟩
  by_cases hwu : (W ∩ U).Nonempty
  · have hs := hr W hw.subset hwu
    have he : closure (g '' W) = {y.val} := by
      have hle : g '' W ⊆ {y.val} :=
        Set.image_subset_iff.mpr ((subset_weaklySpecialClosure F W).trans hc.1.2)
      obtain ⟨x, hx⟩ := hw.subvariety.isIrreducible.nonempty
      have eq := Set.Subset.antisymm hle
        (Set.singleton_subset_iff.mpr ⟨x, hx, hle (Set.mem_image_of_mem g hx)⟩)
      rw [eq, (show IsClosed {y.val} from y.property).closure_eq]
    obtain ⟨hd', ho⟩ := hw.imageClosure f hs hc
      (weaklySpecialClosure_subset_specialClosure F hw.subvariety)
    have lt := image_dimension_drop hw f hs y he hp
    change dim (closure (g '' V)) < _ at lt
    have hy : closure (g '' W) ∈ A := ⟨⟨ho, hd'.trans hd⟩, by omega⟩
    rw [he] at hy
    exact Or.inr (Set.mem_biUnion hy (hw.weaklyOptimal.fiber_component f y hc))
  · exact Or.inl ⟨⟨hw, hd⟩, fun w hw' hu' => hwu ⟨w, hw', hu'⟩⟩

end DistinguishedCategories
