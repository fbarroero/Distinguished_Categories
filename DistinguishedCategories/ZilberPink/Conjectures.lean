/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.ZilberPink.Singleton

/-!
# Zilber's and Pink's formulations (Section 12)

State both conjectures and prove their equivalence under (A5). The reverse implication reduces
non-density to finiteness of optimal singletons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- The locus denoted by `X[k]` in Section 12. An integer bound also covers
the empty locus that occurs when the defect of the ambient subvariety is zero. -/
def specialLocus (X : C) (k : ℤ) : Set (F.obj X).left :=
  {x | ∃ S, IsSpecial F S ∧ x ∈ S ∧ dim (Set.univ : Set (F.obj X).left) - dim S ≥ k}

/-- The intersection appearing in Pink's formulation. -/
noncomputable def pinkLocus (V : Set (F.obj X).left) (d : ℕ) : Set (F.obj X).left :=
  V ∩ specialLocus F X (dim (Set.univ : Set (F.obj X).left) - min (defect F V - 1) d)

/-- Conjecture 12.2 at fixed object and bounds. As `V` is closed, non-density
in `V` means that the closure in the ambient variety does not contain `V`. -/
def Pink (X : C) (m d : ℕ) : Prop :=
  ∀ V : Set (F.obj X).left, IsSubvariety V → dim V ≤ m → ¬ V ⊆ closure (pinkLocus F V d)

/-- Conjecture 12.1, the formulation in terms of optimal subvarieties. -/
def ZilberConjecture : Prop := ∀ (X : C) (m d : ℕ), ZP F X m d

/-- Conjecture 12.2, the formulation in terms of non-density. -/
def PinkConjecture : Prop := ∀ (X : C) (m d : ℕ), Pink F X m d

variable {F} {V : Set (F.obj X).left} {m d : ℕ}

/-- The same closure is obtained by taking only rational points in Pink's locus.
Apply the Jacobson property separately to each closed intersection. -/
lemma pinkLocus_closedPoints (hv : IsSubvariety V) :
    closure (pinkLocus F V d ∩ closedPoints (F.obj X).left) = closure (pinkLocus F V d) := by
  refine Set.Subset.antisymm (closure_mono Set.inter_subset_left)
    (closure_minimal ?_ isClosed_closure)
  rintro x ⟨hx, S, hs, hxs, hk⟩
  have he := JacobsonSpace.closure_inter_closedPoints_eq_closure
    (hv.isClosed.inter hs.isSubvariety.isClosed).isLocallyClosed
  have h : V ∩ S ⊆ pinkLocus F V d := fun y hy => ⟨hy.1, S, hs, hy.2, hk⟩
  exact (he.ge.trans (closure_mono (Set.inter_subset_inter h Set.Subset.rfl)))
    (subset_closure ⟨hx, hxs⟩)

/-- Each point in Pink's locus lies on a proper optimal subvariety with
bounded defect. The closure of the point suffices to start the enlargement. -/
lemma exists_optimal_of_mem_pinkLocus (hv : IsSubvariety V)
    {x : (F.obj X).left} (hx : x ∈ pinkLocus F V d) :
    ∃ U ∈ boundedOptimal F V d, U ≠ V ∧ x ∈ U := by
  obtain ⟨hx, S, hs, hxs, hk⟩ := hx
  have hw := isSubvariety_closure_point x
  have hws := closure_minimal (Set.singleton_subset_iff.mpr hxs) hs.isSubvariety.isClosed
  have le := dim_mono (F.obj X).hom (hw.specialClosure F).isSubvariety hs.isSubvariety
    (hs.closure_subset hws)
  obtain ⟨U, hu, hwu, hd⟩ := exists_optimal (F := F) hv hw
    (closure_minimal (Set.singleton_subset_iff.mpr hx) hv.isClosed)
  have hn : 0 ≤ dim (closure {x}) := Int.natCast_nonneg _
  have bound : defect F U ≤ min (defect F V - 1) d := by
    refine hd.trans ?_
    unfold defect
    unfold defect at hk
    omega
  refine ⟨U, ⟨hu, bound.trans (min_le_right ..)⟩, ?_, hwu (subset_closure rfl)⟩
  rintro rfl
  omega

/-- Lemma 12.3. Finiteness implies non-density for each individual object
and each pair of bounds, without (A5). -/
theorem ZP.pink (h : ZP F X m d) : Pink F X m d := by
  intro V hv hm hd
  let A := {U ∈ boundedOptimal F V d | U ≠ V}
  have ha : A.Finite := (h V hv hm).subset fun _ hu => hu.1
  have hcl := ha.isClosed_sUnion fun U hu => hu.1.1.subvariety.isClosed
  have hle : pinkLocus F V d ⊆ ⋃₀ A := by
    intro x hx
    obtain ⟨U, hu, hn, hxu⟩ := exists_optimal_of_mem_pinkLocus hv hx
    exact Set.mem_sUnion.mpr ⟨U, ⟨hu, hn⟩, hxu⟩
  have hg := hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed
  obtain ⟨U, hu, hx⟩ := Set.mem_sUnion.mp (closure_minimal hle hcl (hd hg.mem))
  exact hu.2 (Set.Subset.antisymm hu.1.1.subset
    ((hg.mem_closed_set_iff hu.1.1.subvariety.isClosed).mp hx))

/-- Every proper optimal singleton with bounded defect belongs to Pink's locus. -/
lemma mem_pinkLocus_of_optimal_singleton {x : (F.obj X).left}
    (h : {x} ∈ boundedOptimal F V d) (hne : {x} ≠ V) : x ∈ pinkLocus F V d := by
  have hw := h.1.subvariety
  have hlt := h.1.lt V h.1.ambient (Set.ssubset_iff_subset_ne.mpr ⟨h.1.subset, hne⟩)
    Set.Subset.rfl
  have hd := h.2
  have he : defect F {x} = dim (specialClosure F {x}) := by
    rw [defect, dim_singleton (Y := X) (F := F) ⟨x, hw.isClosed⟩, sub_zero]
  refine ⟨h.1.subset rfl, _, hw.specialClosure F, subset_specialClosure F {x} rfl, ?_⟩
  omega

/-- Non-density implies finiteness of optimal singletons. Noetherian induction
on the ambient subvariety applies to the closure of Pink's locus. -/
theorem Pink.singletons (h : Pink F X m d) : SingletonZP F X m d := by
  intro V hv hm
  suffices aux : ∀ S : TopologicalSpace.Closeds (F.obj X).left,
      IsSubvariety (S : Set (F.obj X).left) → dim (S : Set (F.obj X).left) ≤ m →
      {W ∈ boundedOptimal F (X := X) S d | ∃ x, W = {x}}.Finite from
    aux ⟨V, hv.isClosed⟩ hv hm
  intro S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    intro hS hd
    have hn := h _ hS hd
    have hle : closure (pinkLocus F (X := X) S d) ⊆ (S : Set (F.obj X).left) :=
      closure_minimal Set.inter_subset_left S.isClosed
    obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover
      (isClosed_closure (s := pinkLocus F (X := X) S d))
    have hall : (⋃ T ∈ C, {W ∈ boundedOptimal F (X := X) T d | ∃ x, W = {x}}).Finite := by
      refine hc.biUnion fun T ht => ?_
      obtain ⟨hT, hts⟩ := hcl T ht
      exact ih ⟨T, hT.isClosed⟩ ⟨hts.trans hle, fun hst => hn (Set.Subset.trans hst hts)⟩ hT
        ((dim_mono (F.obj X).hom hT hS (hts.trans hle)).trans hd)
    refine (hall.insert (S : Set (F.obj X).left)).subset ?_
    rintro _ ⟨hw, x, rfl⟩
    by_cases hx : {x} = (S : Set (F.obj X).left)
    · exact Or.inl hx
    obtain ⟨T, ht, hxt⟩ := he _ hw.1.subvariety
      (Set.singleton_subset_iff.mpr (subset_closure (mem_pinkLocus_of_optimal_singleton hw hx)))
    obtain ⟨hT, hts⟩ := hcl T ht
    exact Or.inr (Set.mem_biUnion ht
      ⟨⟨hw.1.restrict hT hxt (hts.trans hle), hw.2⟩, x, rfl⟩)

/-- Theorem 12.4 at fixed dimension and defect bounds. -/
theorem zilber_iff_pink [WeakFiniteness F] :
    (∀ X, ZP F X m d) ↔ ∀ X, Pink F X m d :=
  ⟨fun h X => (h X).pink, fun h => zp_iff_singletons.mpr fun X => (h X).singletons⟩

/-- Under (A5), Conjectures 12.1 and 12.2 are equivalent. -/
theorem zilberConjecture_iff_pinkConjecture [WeakFiniteness F] :
    ZilberConjecture F ↔ PinkConjecture F :=
  ⟨fun h X m d => (h X m d).pink, fun h X m d =>
    zilber_iff_pink.mpr (fun Y => h Y m d) X⟩

end DistinguishedCategories
