/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.ZilberPink.PositiveDimension

/-!
# Reduction to optimal singletons (Theorem 11.1)

Reduce finiteness of all optimal subvarieties of bounded defect to the case of singletons by
induction on the dimension bound.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- The assertion of Definition 10.1 restricted to singleton subvarieties.
Their points are automatically closed because optimality includes closedness. -/
def SingletonZP (X : C) (m d : ℕ) : Prop :=
  ∀ V : Set (F.obj X).left, IsSubvariety V → dim V ≤ m →
    {W ∈ boundedOptimal F V d | ∃ x, W = {x}}.Finite

variable {F} {V : Set (F.obj X).left} {m d : ℕ}

lemma IsSubvariety.singleton_of_dim_nonpos (hv : IsSubvariety V) (hd : dim V ≤ 0) :
    ∃ x, V = {x} := by
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints hv.isIrreducible.nonempty
    hv.isClosed.isLocallyClosed
  have hs : IsSubvariety ({x} : Set (F.obj X).left) := ⟨hc, isIrreducible_singleton⟩
  have hle := Set.singleton_subset_iff.mpr hx
  refine ⟨x, Set.Subset.antisymm ?_ hle⟩
  by_contra hn
  have hlt := dim_strict (F.obj X).hom hs hv ⟨hle, hn⟩
  exact hlt.not_ge (hd.trans (Int.natCast_nonneg _))

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F] in
lemma ZP.singletons (h : ZP F X m d) : SingletonZP F X m d :=
  fun V hv hm => (h V hv hm).subset (fun _ hw => hw.1)

/-- Theorem 11.1. The positive-dimensional part follows by applying the
finiteness argument of Theorem 10.7 in the preceding dimension. -/
theorem zp_of_singletons {S : Set C} (ha : WeakFinitenessOn F S)
    (hs : ∀ Y ∈ S, SingletonZP F Y m d) (hx : X ∈ S) : ZP F X m d := by
  induction m generalizing X with
  | zero => exact zp_zero _ _ _
  | succ m ih =>
    have hprev : ∀ Y ∈ S, ZP F Y m d := by
      intro Y hy
      refine ih ?_ hy
      exact fun Z hz V hv hdim => hs Z hz V hv (by omega)
    intro V hv hdim
    have hp := finite_positive_optimal ha hprev hx hv (by omega)
    refine ((hs X hx V hv hdim).union hp).subset fun W hw => ?_
    rcases le_or_gt (dim W) 0 with h|h
    · exact Or.inl ⟨hw, hw.1.subvariety.singleton_of_dim_nonpos h⟩
    · exact Or.inr ⟨hw, h⟩

/-- The unrestricted form of the reduction under (A5). -/
theorem zp_iff_singletons [WeakFiniteness F] :
    (∀ X, ZP F X m d) ↔ ∀ X, SingletonZP F X m d :=
  ⟨fun h X => (h X).singletons, fun h X =>
    zp_of_singletons (weakFinitenessOn_univ F) (fun Y _ => h Y) (Set.mem_univ X)⟩

end DistinguishedCategories
