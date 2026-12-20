/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Descent
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Finite sets in algebraically closed extensions

Put a finite set of elements inside an algebraically closed intermediate field by adjoining
one element at a time and taking algebraic closures.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L] [IsAlgClosed L]

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Adjoining a single element and taking relative algebraic closure costs at
most one unit of transcendence degree. -/
lemma exists_closed_simple_extension (K : Type u) [Field K] [Algebra K L] (x : L) :
    ∃ E : IntermediateField K L, IsAlgClosed E ∧ Algebra.trdeg K E ≤ 1 ∧ x ∈ E := by
  let D := IntermediateField.adjoin K ({x} : Set L)
  let E := (algebraicClosure D L).restrictScalars K
  have : IsAlgClosed (algebraicClosure D L) := IsAlgClosure.isAlgClosed D
  refine ⟨E, this, ?_, ?_⟩
  · have hd : Algebra.trdeg K D ≤ 1 := by
      rw [← trdeg_add_eq K (Algebra.adjoin K ({x} : Set L)),
        trdeg_eq_zero (R := Algebra.adjoin K ({x} : Set L)), add_zero,
        (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval K x)).trdeg_eq]
      exact (trdeg_le_of_surjective (Polynomial.aeval (R := K) x).rangeRestrict
        (AlgHom.rangeRestrict_surjective _)).trans_eq Polynomial.trdeg_of_isDomain
    have : Algebra.IsAlgebraic D E := inferInstanceAs (Algebra.IsAlgebraic D (algebraicClosure D L))
    rw [← trdeg_add_eq K D, trdeg_eq_zero (R := D), add_zero]
    exact hd
  · exact (algebraicClosure D L).algebraMap_mem
      (⟨x, IntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩ : D)

/-- To place finitely many coefficients in an intermediate algebraically closed
field, it suffices to start at the relative algebraic closure and iterate the
transcendence degree one step. The property `P` records conclusions already
established at earlier stages. -/
lemma exists_intermediate_with (P : IntermediateField K L → Prop)
    (h0 : P (algebraicClosure K L))
    (step : ∀ (E : IntermediateField K L) [IsAlgClosed E] [FinTrdeg K E],
      P E → ∀ (D : IntermediateField E L) [IsAlgClosed D],
        Algebra.trdeg E D ≤ 1 → P (D.restrictScalars K))
    {s : Set L} (hs : s.Finite) :
    ∃ E : IntermediateField K L, IsAlgClosed E ∧ FinTrdeg K E ∧ P E ∧ s ⊆ E := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨algebraicClosure K L, IsAlgClosure.isAlgClosed K, inferInstance, h0, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨E, he, hf, hp, hs⟩ := ih
    obtain ⟨D, hd, ht, hx⟩ := exists_closed_simple_extension E x
    have : FinTrdeg E D := finTrdeg_iff_trdeg.mpr (ht.trans_lt (by simp))
    have : FinTrdeg E (D.restrictScalars K) := this
    refine ⟨D.restrictScalars K, hd, FinTrdeg.trans K E _, step E hp D ht,
      Set.insert_subset hx (fun y hy => ?_)⟩
    exact D.algebraMap_mem (⟨y, hs hy⟩ : E)

end DistinguishedCategories
