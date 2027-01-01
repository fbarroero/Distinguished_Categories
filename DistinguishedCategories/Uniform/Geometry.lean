/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.MordellLang.SliceDefect
public import DistinguishedCategories.BaseChange.BaseChangeAxioms
public import DistinguishedCategories.ZilberPink.OptimalDescent

/-!
# Optimality in reducible sets and relative dimension of special closures

Gabriel Dill's adaptation of OpenAI, Lemma 2.4, follows from uniformity on special
subvarieties. We also give the componentwise form of optimality needed for fiber powers.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- The generic fiber dimension on the special closure increases under inclusion. -/
theorem specialClosure_dimension_drop_mono (f : X ⟶ Y)
    {A B : Set (F.obj X).left} (ha : IsSubvariety A) (hb : IsSubvariety B) (h : A ⊆ B) :
    dim (specialClosure F A) - dim (specialClosure F (closure ((F.map f).left '' A))) ≤
    dim (specialClosure F B) - dim (specialClosure F (closure ((F.map f).left '' B))) := by
  rw [specialClosure_image F f ha, specialClosure_image F f hb]
  exact ((ha.specialClosure F).uniform f).mono ((hb.specialClosure F).uniform f)
    (ha.specialClosure F).isSubvariety.isIrreducible.nonempty (specialClosure_mono F h)

/-- Optimality in a possibly reducible ambient set. -/
structure OptimalIn (W V : Set (F.obj X).left) : Prop where
  subvariety : IsSubvariety W
  subset : W ⊆ V
  lt : ∀ U, IsSubvariety U → W ⊂ U → U ⊆ V → defect F W < defect F U

variable {F} {V W : Set (F.obj X).left}

lemma exists_optimalIn {W : Set (F.obj X).left} (hw : IsSubvariety W) (h : W ⊆ V) :
    ∃ U, OptimalIn F U V ∧ W ⊆ U ∧ defect F U ≤ defect F W := by
  by_cases ho : OptimalIn F W V
  · exact ⟨W, ho, Set.Subset.rfl, le_rfl⟩
  have he : ¬ ∀ T, IsSubvariety T → W ⊂ T → T ⊆ V → defect F W < defect F T :=
    fun ht => ho ⟨hw, h, ht⟩
  push Not at he
  obtain ⟨T, ht, hwt, htv, hd⟩ := he
  have hlt := dim_strict (F.obj X).hom hw ht hwt
  have hdim := dim_mono (F.obj X).hom ht (isSpecial_univ F X).isSubvariety (Set.subset_univ _)
  obtain ⟨U, hu, htu, hle⟩ := exists_optimalIn ht htv
  exact ⟨U, hu, hwt.1.trans htu, hle.trans hd⟩
termination_by (dim (Set.univ : Set (F.obj X).left) - dim W).toNat
decreasing_by omega

lemma exists_component_over (hc : IsClosed V) (hw : IsSubvariety W) (h : W ⊆ V) :
    ∃ B, IsComponent B V ∧ W ⊆ B := by
  obtain ⟨S, hs, hcl, he⟩ := finite_subvariety_cover hc
  obtain ⟨B, ⟨hb, hwb⟩, hm⟩ := (hs.sep (W ⊆ ·)).exists_maximalFor id _
    (by obtain ⟨T, ht, hwt⟩ := he W hw h; exact ⟨T, ht, hwt⟩)
  refine ⟨B, ⟨⟨(hcl B hb).1.isIrreducible, (hcl B hb).2⟩, ?_⟩, hwb⟩
  intro T ht hbt
  obtain ⟨D, hd, htd⟩ := he (closure T) ⟨isClosed_closure, ht.1.closure⟩ (closure_minimal ht.2 hc)
  have he' := hbt.trans (subset_closure.trans htd)
  exact (subset_closure.trans htd).trans (hm ⟨hd, hwb.trans he'⟩ he')

theorem optimalIn_iff_components (hv : IsClosed V) :
    OptimalIn F W V ↔ IsSubvariety W ∧ W ⊆ V ∧
      ∀ B, IsComponent B V → W ⊆ B → IsOptimal F W B := by
  constructor
  · intro h
    exact ⟨h.subvariety, h.subset, fun B hb hw =>
      ⟨h.subvariety, hb.isSubvariety hv, hw, fun T ht hwt htb =>
        h.lt T ht hwt (htb.trans hb.1.2)⟩⟩
  · rintro ⟨hw, h, he⟩
    refine ⟨hw, h, fun T ht hwt htv => ?_⟩
    obtain ⟨B, hb, htb⟩ := exists_component_over (F := F) hv ht htv
    exact (he B hb (hwt.1.trans htb)).lt T ht hwt htb

variable (F) (L : Type u) [Field L] [Algebra K L]

theorem optimalIn_extension_iff (hv : IsClosed V)
    {S : Set ((baseChange F L).obj X).left} :
    OptimalIn (baseChange F L) S (projection F L X ⁻¹' V) ↔
      ∃ U, OptimalIn F U V ∧ projection F L X ⁻¹' U = S := by
  constructor
  · intro hs
    let U := closure (projection F L X '' S)
    have hu := hs.subvariety.imageClosure (projection F L X)
    have huv : U ⊆ V := closure_minimal (Set.image_subset_iff.mpr hs.subset) hv
    have he : projection F L X ⁻¹' U = S := by
      have h := subset_extended_projection F L S
      refine Set.Subset.antisymm ?_ h
      by_contra hn
      have lt := hs.lt _ (hu.extend F L) ⟨h, hn⟩ (Set.preimage_mono huv)
      rw [defect_extend F L hu] at lt
      exact lt.not_ge (defect_projection_le F L hs.subvariety)
    refine ⟨U, ⟨hu, huv, fun T ht hlt htv => ?_⟩, he⟩
    rw [← defect_extend F L hu, he, ← defect_extend F L ht]
    apply hs.lt _ (ht.extend F L) _ (Set.preimage_mono htv)
    rw [← he]
    refine ⟨Set.preimage_mono hlt.1, fun hn => hlt.2 ?_⟩
    exact (projection_closure F L ht).ge.trans
      ((closure_mono (Set.image_mono hn)).trans_eq (projection_closure F L hu))
  · rintro ⟨U, hu, rfl⟩
    refine ⟨hu.subvariety.extend F L, Set.preimage_mono hu.subset, fun T ht hlt htv => ?_⟩
    rw [defect_extend F L hu.subvariety]
    refine lt_of_lt_of_le (hu.lt _ (ht.imageClosure _) ?_
      (closure_minimal (Set.image_subset_iff.mpr htv) hv)) (defect_projection_le F L ht)
    exact ⟨(projection_closure F L hu.subvariety).ge.trans (closure_mono (Set.image_mono hlt.1)),
      fun h => hlt.2 ((subset_extended_projection F L T).trans (Set.preimage_mono h))⟩

end DistinguishedCategories
