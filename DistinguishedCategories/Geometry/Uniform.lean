/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.Dimension

/-!
# Uniform dimensions of restricted fibers (Lemmas 7.4 and 7.5)

Derive uniform fiber dimensions from (A4) and extend the dimension formula to restrictions to
special and weakly special subvarieties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

section

variable {A B D : Scheme.{u}} {p : A ⟶ B} {f : B ⟶ D} {S : Set A} {d e : ℤ}

/-- Cancel the relative dimension of the first map. A maximal lift for the
first map can be generalized further to a maximal lift for the composite. -/
lemma UniformFibers.image (hp : UniformFibers p S d) (hc : UniformFibers (p ≫ f) S e) :
    UniformFibers f (p '' S) (e - d) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, _, he, hd⟩ := hp.lift x hx
    have le := hc.bound t ht
    rw [Scheme.Hom.comp_apply, he] at le
    omega
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, htx, he, hd⟩ := hc.lift x hx
    simp only [Scheme.Hom.comp_apply] at he hd
    refine ⟨p t, ⟨t, ht, rfl⟩, htx.map p.continuous, he, ?_⟩
    obtain ⟨s, hs, _, hst, hds⟩ := hp.lift t ht
    have le := hc.bound s hs
    rw [Scheme.Hom.comp_apply, hst, he] at le
    have := hp.bound t ht
    omega

/-- On an irreducible closed set the common relative dimension is determined
by the generic point. -/
lemma UniformFibers.eq_dim_sub (hp : UniformFibers p S d) (hs : IsSubvariety S) :
    d = dim S - dim (closure (p '' S)) := by
  have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  obtain ⟨t, ht, h, _, he⟩ := hp.lift _ hg.mem
  rw [(Specializes.antisymm h (hg.specializes ht)).eq, ptDim, ptDim, hg.def,
    (hg.image p.continuous).def] at he
  omega

end

/-- The factorization in (A4) implies the uniform fiber property on the source. -/
lemma uniform_univ (f : X ⟶ Y) : ∃ d, UniformFibers (F.map f).left Set.univ d := by
  obtain ⟨W, T, p, q, r, comm, hfin, hp, hr, _, d, hd⟩ :=
    IsDistinguished.factorization (F := F) f
  have hq := uniform_of_irreducible (F.obj T).hom (F.map q).left d hd
  have hp' : HasFiniteFibers (F.map p).left := (F.map p).left.finite_preimage_singleton
  have ep := hp'.ptDim_eq (F.obj X).hom
  have er := hr.ptDim_eq (F.obj Y).hom
  have e (w : (F.obj W).left) :
      (F.map r).left ((F.map q).left w) = (F.map f).left ((F.map p).left w) := by
    rw [← map_comp_apply, ← map_comp_apply, comm]
  refine ⟨d, ?_, ?_⟩
  · intro x _
    obtain ⟨w, rfl⟩ := (F.map p).left.surjective x
    have le := hq.bound w trivial
    rwa [ep, er, e] at le
  · intro x _
    obtain ⟨w, rfl⟩ := (F.map p).left.surjective x
    obtain ⟨t, _, ht, he, hdim⟩ := hq.lift w trivial
    refine ⟨(F.map p).left t, trivial, ht.map (F.map p).left.continuous, ?_, ?_⟩
    · rw [← e, ← e, he]
    · rwa [ep, er, e] at hdim

/-- Restricting one map to a fiber of a second map amounts to taking the
paired map, with the second coordinate fixed. -/
lemma uniform_fiber_all (f : X ⟶ Y) (g : X ⟶ Z) :
    ∃ d, ∀ z : Point F Z, UniformFibers (F.map f).left ((F.map g).left ⁻¹' {z.val}) d := by
  let k := prod.lift f g
  obtain ⟨d, hd⟩ := uniform_univ F k
  refine ⟨d, fun z => ?_⟩
  obtain ⟨i, hi, _, _, hi'⟩ := exists_slice F Y z
  have hf (x) : (F.map prod.fst).left ((F.map k).left x) = (F.map f).left x := by
    rw [← map_comp_apply, show k ≫ prod.fst = f from prod.lift_fst ..]
  have hg (x) : (F.map prod.snd).left ((F.map k).left x) = (F.map g).left x := by
    rw [← map_comp_apply, show k ≫ prod.snd = g from prod.lift_snd ..]
  have hloc : LocallyOfFiniteType i := by
    have : LocallyOfFiniteType (i ≫ (F.obj (Y ⨯ Z)).hom) := by
      rw [← Over.w (F.map (prod.fst : Y ⨯ Z ⟶ Y))]
      rw [← Category.assoc, hi, Category.id_comp]
      infer_instance
    exact locallyOfFiniteType_of_comp i (F.obj (Y ⨯ Z)).hom
  have eq (x) (hx : (F.map g).left x = z.val) :
      ptDim ((F.map k).left x) = ptDim ((F.map f).left x) := by
    have le := ptDim_image_le (F.obj (Y ⨯ Z)).hom i ((F.map f).left x)
    rw [← hf, hi' _ ((hg x).trans hx), hf] at le
    have ge := ptDim_image_le (F.obj Y).hom (F.map prod.fst).left ((F.map k).left x)
    rw [hf] at ge
    exact le_antisymm le ge
  constructor
  · intro x hx
    exact (hd.bound x trivial).trans_eq (congrArg (· + d) (eq x hx))
  · intro x hx
    obtain ⟨t, _, ht, he, hd'⟩ := hd.lift x trivial
    exact ⟨t, by rw [Set.mem_preimage, ← hg, he, hg]; exact hx, ht,
      by rw [← hf, he, hf], by rwa [eq x hx] at hd'⟩

lemma uniform_fiber (f : X ⟶ Y) (g : X ⟶ Z) (z : Point F Z) :
    ∃ d, UniformFibers (F.map f).left ((F.map g).left ⁻¹' {z.val}) d := by
  obtain ⟨d, hd⟩ := uniform_fiber_all F f g
  exact ⟨d, hd z⟩

variable {F} {S : Set (F.obj X).left}

/-- Lemma 7.4, in terms of dimensions at generic points of fiber components. -/
lemma IsSpecial.uniform (hS : IsSpecial F S) (f : X ⟶ Y) :
    UniformFibers (F.map f).left S (dim S - dim ((F.map f).left '' S)) := by
  have hc := (hS.image f).isSubvariety.isClosed
  have hv := hS.isSubvariety
  obtain ⟨A, a, rfl⟩ := hS
  obtain ⟨d, hd⟩ := uniform_univ F a
  obtain ⟨e, he⟩ := uniform_univ F (a ≫ f)
  rw [F.map_comp, Over.comp_left] at he
  have h := hd.image he
  rw [Set.image_univ] at h
  rwa [h.eq_dim_sub hv, hc.closure_eq] at h

/-- Lemma 7.5. Pairing with the parameter map gives the same cancellation
argument as for special varieties. -/
lemma IsWeaklySpecial.uniform (hS : IsWeaklySpecial F S) (f : X ⟶ Y) :
    UniformFibers (F.map f).left S (dim S - dim ((F.map f).left '' S)) := by
  have hc := (hS.image f).1.isClosed
  have hv := hS.1
  obtain ⟨A, Z, a, g, z, _, rfl⟩ := hS.presentation
  obtain ⟨d, hd⟩ := uniform_fiber F a g z
  obtain ⟨e, he⟩ := uniform_fiber F (a ≫ f) g z
  rw [F.map_comp, Over.comp_left] at he
  have h := hd.image he
  rwa [h.eq_dim_sub hv, hc.closure_eq] at h

end DistinguishedCategories
