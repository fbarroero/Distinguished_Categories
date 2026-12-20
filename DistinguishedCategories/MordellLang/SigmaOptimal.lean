/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.MordellLang.SliceDefect

/-!
# Σ-atypical and Σ-optimal subvarieties (Definitions 7.5 and 7.7)

Express the Σ-subvariety condition in terms of defect on a slice. Apply the defect condition
to prove optimality for maximal Σ-atypical subvarieties and treat maximal Σ-special ones.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- Definition 7.5. The weakly special closure must be Σ-special. -/
def IsSigmaSubvariety (x : Point F X) (W V : Set (F.obj Z).left) : Prop :=
  IsSubvariety W ∧ IsSubvariety V ∧ W ⊆ V ∧
    IsSigmaSpecial F (sigmaOrbit F x) (weaklySpecialClosure F W)

/-- Definition 7.5. Atypicality compares weak defect with the codimension of `V`. -/
def IsSigmaAtypical (x : Point F X) (W V : Set (F.obj Z).left) : Prop :=
  IsSigmaSubvariety F x W V ∧ weakDefect F W < dim (Set.univ : Set (F.obj Z).left) - dim V

/-- Definition 7.7. Weak optimality together with the Σ-subvariety condition. -/
def IsSigmaOptimal (x : Point F X) (W V : Set (F.obj Z).left) : Prop :=
  IsWeaklyOptimal F W V ∧ IsSigmaSpecial F (sigmaOrbit F x) (weaklySpecialClosure F W)

variable {F} {x : Point F X} {V W U : Set (F.obj Z).left}

lemma defect_slice_sub_weakDefect (hw : IsSubvariety W) (x : Point F X) :
    defect F (sliceAt W x) - weakDefect F W = defect F (sliceAt (weaklySpecialClosure F W) x) := by
  rw [← weaklySpecialClosure_slice hw, ← weakDefect_slice hw x]
  unfold defect weakDefect
  rw [specialClosure_weaklySpecialClosure F (hw.slice x)]
  omega

/-- Proposition 7.6, first assertion. -/
theorem isSigmaSubvariety_iff (hw : IsSubvariety W) (hv : IsSubvariety V) (hle : W ⊆ V) :
    IsSigmaSubvariety F x W V ↔ defect F (sliceAt W x) - weakDefect F W = defect F {x.val} := by
  rw [IsSigmaSubvariety, defect_slice_sub_weakDefect hw,
    isSigmaSpecial_iff_defect_slice (hw.weaklySpecialClosure F).1,
    show defect F {x.val} = dim (specialClosure F {x.val}) by
      rw [defect, dim_singleton x, sub_zero]]
  simp only [hw, hv, hle, true_and]

lemma IsSigmaSubvariety.enlarge (h : IsSigmaSubvariety F x W V)
    (hu : IsSubvariety U) (hwu : W ⊆ U) (huv : U ⊆ V) : IsSigmaSubvariety F x U V := by
  have he := (isSigmaSubvariety_iff h.1 h.2.1 h.2.2.1).mp h
  have le := defect_condition F (h.1.slice x) (hu.slice x) (slice_mono x hwu)
  rw [weakDefect_slice h.1, weakDefect_slice hu, he] at le
  apply (isSigmaSubvariety_iff hu h.2.1 huv).mpr
  refine le_antisymm le ?_
  rw [defect_slice_sub_weakDefect hu, defect, dim_singleton x, sub_zero]
  exact defect_slice_lower (hu.weaklySpecialClosure F).1 x

/-- Proposition 7.6. A maximal Σ-atypical subvariety is optimal after slicing. -/
theorem optimal_slice_of_maximal_sigmaAtypical
    (h : Maximal (fun T => IsSigmaAtypical F x T V) W) :
    IsOptimal F (sliceAt W x) (sliceAt V x) := by
  have hw := h.1.1
  refine ⟨hw.1.slice x, hw.2.1.slice x, slice_mono x hw.2.2.1, ?_⟩
  intro T ht hwt htv
  obtain ⟨U, hu, rfl⟩ := exists_slice_subvariety ht (htv.trans Set.inter_subset_right)
  have hwu := slice_subset_iff.mp hwt.1
  have huv := slice_subset_iff.mp htv
  have hu' := hw.enlarge hu hwu huv
  have he := (isSigmaSubvariety_iff hw.1 hw.2.1 hw.2.2.1).mp hw
  have he' := (isSigmaSubvariety_iff hu hw.2.1 huv).mp hu'
  by_contra hn
  have lt := h.1.2
  exact hwt.2 (slice_mono x (h.2 ⟨hu', by omega⟩ hwu))

/-- The last assertion of Proposition 7.6 and the first part of Remark 7.8. -/
theorem sigmaOptimal_of_maximal_sigmaAtypical
    (h : Maximal (fun T => IsSigmaAtypical F x T V) W) : IsSigmaOptimal F x W V := by
  have hw := h.1.1
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, ?_⟩, hw.2.2.2⟩
  intro U hu hwu huv
  have lt := (optimal_slice_of_maximal_sigmaAtypical h).weaklyOptimal.lt _ (hu.slice x)
    ⟨slice_mono x hwu.1, fun h' => hwu.2 (slice_subset_iff.mp h')⟩ (slice_mono x huv)
  rwa [weakDefect_slice hw.1, weakDefect_slice hu] at lt

/-- Remark 7.8. Maximal Σ-special subvarieties are Σ-optimal.
The slice characterization lets us omit (A5) for this implication. -/
theorem sigmaOptimal_of_maximal_sigmaSpecial (hv : IsSubvariety V)
    (h : W ∈ maximalSigmaSpecial F x V) : IsSigmaOptimal F x W V := by
  have hw := h.1.1.isWeaklySpecial
  refine ⟨⟨hw.1, hv, h.1.2, ?_⟩, by rw [hw.closure_eq]; exact h.1.1⟩
  intro U hu hwu huv
  have lt := ((maximalSigmaSpecial_iff_slice hv).mp h).1.weaklyOptimal.lt _ (hu.slice x)
    ⟨slice_mono x hwu.1, fun h' => hwu.2 (slice_subset_iff.mp h')⟩ (slice_mono x huv)
  rwa [weakDefect_slice hw.1, weakDefect_slice hu] at lt

end DistinguishedCategories
