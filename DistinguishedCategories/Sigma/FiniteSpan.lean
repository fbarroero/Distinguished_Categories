/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.ZilberPink.OptimalFiber

/-!
# Finite fibers and spans of distinguished morphisms for Σ-orbits

Use uniform fiber dimensions to detect finite fibers at one point. Lift rational points with
equal images to a common source while preserving the required finiteness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F}

/-- A distinguished map with no dimension drop at any scheme point has
finite fibers. Each point over `y` is generic in a component over its closure. -/
lemma finiteFibers_of_ptDim_le (f : X ⟶ Y)
    (h : ∀ t, ptDim t ≤ ptDim ((F.map f).left t)) : HasFiniteFibers (F.map f).left := by
  intro y
  let g := (F.map f).left
  obtain ⟨S, hs, hc, he⟩ := finite_subvariety_cover (isClosed_closure (s := {y}) |>.preimage
    g.continuous)
  suffices sub : (fun x => closure {x}) '' (g ⁻¹' {y}) ⊆ S by
    exact (hs.subset sub).of_finite_image (fun x _ z _ he =>
      isGenericPoint_closure.eq (show IsGenericPoint z (closure {x}) from he.symm))
  rintro _ ⟨x, hx, rfl⟩
  have hw : IsSubvariety (closure {x}) := ⟨isClosed_closure, isIrreducible_singleton.closure⟩
  obtain ⟨U, hu, hxu⟩ := he _ hw (closure_minimal (Set.singleton_subset_iff.mpr
    (show g x ∈ closure {y} from subset_closure hx)) (isClosed_closure.preimage g.continuous))
  obtain ⟨hU, hut⟩ := hc U hu
  have hg := hU.isIrreducible.isGenericPoint_genericPoint hU.isClosed
  have hle := ptDim_mono (F.obj Y).hom (specializes_iff_mem_closure.mpr (hut hg.mem))
  have hl := (h _).trans hle
  rw [ptDim_generic hg, ← show g x = y from hx] at hl
  have le := hl.trans (ptDim_image_le (F.obj Y).hom g x)
  have heq : closure {x} = U := Set.Subset.antisymm hxu (by
    by_contra hn
    exact (dim_strict (F.obj X).hom hw hU ⟨hxu, hn⟩).not_ge le)
  change closure {x} ∈ S
  rwa [heq]

/-- By uniformity, a single closed point admitting no proper generalization
in its fiber is enough to detect finite fibers. -/
lemma finiteFibers_of_generalizations (f : X ⟶ Y) (x : Point F X)
    (h : ∀ t, t ⤳ x.val → (F.map f).left t = (F.map f).left x.val → t = x.val) :
    HasFiniteFibers (F.map f).left := by
  obtain ⟨d, hd⟩ := uniform_univ F f
  obtain ⟨t, _, ht, he, ht'⟩ := hd.lift x.val trivial
  rw [h t ht he, ptDim, (show IsClosed {x.val} from x.property).closure_eq, dim_singleton x] at ht'
  have hn : 0 ≤ ptDim ((F.map f).left x.val) := Int.natCast_nonneg _
  exact finiteFibers_of_ptDim_le f fun t => (hd.bound t trivial).trans (by omega)

lemma HasFiniteFibers.eq_of_specializes (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left)
    {t x} (ht : t ⤳ x) (he : (F.map f).left t = (F.map f).left x) : t = x := by
  by_contra hn
  have lt := ptDim_strict (F.obj X).hom ht hn
  rw [hf.ptDim_eq (F.obj Y).hom, hf.ptDim_eq (F.obj Y).hom, he] at lt
  exact lt_irrefl _ lt

/-- Lift a pair of rational points with equal images. If the second arrow has
finite fibers, we can choose the arrow back to the first source with finite
fibers. This is the common construction in Propositions 3.2–3.4. -/
lemma exists_finite_span (f : X ⟶ Z) (g : Y ⟶ Z) (hg : HasFiniteFibers (F.map g).left)
    (x : Point F X) (y : Point F Y) (hxy : mapPoint F f x = mapPoint F g y) :
    ∃ (W : C) (a : W ⟶ X) (b : W ⟶ Y) (w : Point F W),
      HasFiniteFibers (F.map a).left ∧ mapPoint F a w = x ∧ mapPoint F b w = y := by
  obtain ⟨U, p, q, u, hp, hq, he⟩ :=
    exists_span F f g x.val y.val (congrArg Subtype.val hxy)
  obtain ⟨W, k, hk, hr⟩ := (isSpecial_range F (prod.lift p q)).exists_finiteFibers
  obtain ⟨z, hz⟩ := exists_pair_point F x y
  have hm : z.val ∈ Set.range (F.map k).left := by
    rw [hr]
    refine ⟨u, (hz _).mpr ?_⟩
    rw [← map_comp_apply, ← map_comp_apply F _ prod.snd, prod.lift_fst, prod.lift_snd]
    exact ⟨hp, hq⟩
  obtain ⟨w, hw⟩ := hm
  let v : Point F W := ⟨w, hk.isClosed_of_apply _ (by rw [hw]; exact z.property)⟩
  have ha : (F.map (k ≫ prod.fst)).left w = x.val := by
    rw [map_comp_apply]; exact ((hz _).mp hw).1
  have hb : (F.map (k ≫ prod.snd)).left w = y.val := by
    rw [map_comp_apply]; exact ((hz _).mp hw).2
  refine ⟨W, k ≫ prod.fst, k ≫ prod.snd, v, finiteFibers_of_generalizations _ v ?_,
    Subtype.ext ha, Subtype.ext hb⟩
  intro t ht ht'
  have eq : (F.map (k ≫ prod.fst)).left t = x.val := ht'.trans ha
  have eq' : (F.map (k ≫ prod.snd)).left t = y.val := by
    rw [← hb]
    apply hg.eq_of_specializes g (ht.map (F.map (k ≫ prod.snd)).left.continuous)
    obtain ⟨s, hs⟩ := hr.le (Set.mem_range_self t)
    have hps : (F.map p).left s = x.val := by
      rw [map_comp_apply, ← hs, ← map_comp_apply, prod.lift_fst] at eq
      exact eq
    rw [hb, map_comp_apply, ← hs, ← map_comp_apply F (prod.lift p q),
      prod.lift_snd,
      ← map_comp_apply, ← he, map_comp_apply, hps]
    exact congrArg Subtype.val hxy
  apply hk.eq_of_specializes k ht
  change _ = (F.map k).left w
  rw [hw, hz, ← map_comp_apply, ← map_comp_apply F k prod.snd]
  exact ⟨eq, eq'⟩

end DistinguishedCategories
