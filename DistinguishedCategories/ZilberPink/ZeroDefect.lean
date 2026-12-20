/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.ZilberPink.ZilberPink

/-!
# Optimal subvarieties of defect zero and surjective morphisms (Lemma 10.8)

Identify optimal subvarieties of defect zero with maximal special subvarieties. Descend their
finiteness along surjective distinguished morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {V W : Set (F.obj X).left}

/-- Enlarge a subvariety until it is optimal, without increasing its defect. -/
lemma exists_optimal {W : Set (F.obj X).left} (hv : IsSubvariety V)
    (hw : IsSubvariety W) (hwv : W ⊆ V) :
    ∃ U, IsOptimal F U V ∧ W ⊆ U ∧ defect F U ≤ defect F W := by
  by_cases ho : IsOptimal F W V
  · exact ⟨W, ho, Set.Subset.rfl, le_rfl⟩
  have he : ¬ ∀ T, IsSubvariety T → W ⊂ T → T ⊆ V → defect F W < defect F T :=
    fun h => ho ⟨hw, hv, hwv, h⟩
  push Not at he
  obtain ⟨T, ht, hwt, htv, hd⟩ := he
  have hlt := dim_strict (F.obj X).hom hw ht hwt
  have hdim := dim_mono (F.obj X).hom ht hv htv
  obtain ⟨U, hu, htu, hle⟩ := exists_optimal hv ht htv
  exact ⟨U, hu, hwt.1.trans htu, hle.trans hd⟩
termination_by (dim V - dim W).toNat
decreasing_by omega

lemma defect_eq_zero_iff (hw : IsSubvariety W) : defect F W = 0 ↔ IsSpecial F W := by
  constructor
  · intro hd
    have hs := hw.specialClosure F
    have he : specialClosure F W ⊆ W := by
      by_contra hn
      have := dim_strict (F.obj X).hom hw hs.isSubvariety ⟨subset_specialClosure F W, hn⟩
      unfold defect at hd
      omega
    rwa [← Set.Subset.antisymm he (subset_specialClosure F W)]
  · intro hs
    rw [defect, hs.closure_eq, sub_self]

/-- Defect-zero optimal subvarieties are exactly the maximal special
subvarieties contained in the ambient subvariety. -/
lemma mem_boundedOptimal_zero_iff (hv : IsSubvariety V) :
    W ∈ boundedOptimal F V 0 ↔ Maximal (fun T => IsSpecial F T ∧ T ⊆ V) W := by
  constructor
  · rintro ⟨hw, hd⟩
    have he : defect F W = 0 := le_antisymm (by simpa using hd)
      (defect_nonneg F hw.subvariety)
    refine ⟨⟨(defect_eq_zero_iff hw.subvariety).mp he, hw.subset⟩, fun T ht hwt => ?_⟩
    by_contra hn
    have lt := hw.lt T ht.1.isSubvariety ⟨hwt, hn⟩ ht.2
    rw [he, (defect_eq_zero_iff ht.1.isSubvariety).mpr ht.1] at lt
    exact lt_irrefl _ lt
  · intro hw
    have hs := hw.1.1.isSubvariety
    have he := (defect_eq_zero_iff hs).mpr hw.1.1
    refine ⟨⟨hs, hv, hw.1.2, fun T ht hwt htv => ?_⟩, by simp [he]⟩
    rw [he]
    exact lt_of_le_of_ne (defect_nonneg F ht) fun h =>
      hwt.2 (hw.2 ⟨(defect_eq_zero_iff ht).mp h.symm, htv⟩ hwt.1)

/-- Lemma 10.8. The defect-zero case descends under every surjective
distinguished morphism. -/
theorem zp_zero_defect_of_surjective (f : X ⟶ Y) [Surjective (F.map f).left]
    (h : ∀ m, ZP F X m 0) (m : ℕ) : ZP F Y m 0 := by
  intro T ht _
  let g := (F.map f).left
  obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover (ht.isClosed.preimage g.continuous)
  have hall : (⋃ V ∈ C, boundedOptimal F (X := X) V 0).Finite :=
    hc.biUnion fun V hv => h (dim V).toNat V (hcl V hv).1 (by omega)
  refine (hall.image (fun U => g '' U)).subset fun S hs => ?_
  have hmax := (mem_boundedOptimal_zero_iff ht).mp hs
  have hg := hs.1.subvariety.isIrreducible.isGenericPoint_genericPoint hs.1.subvariety.isClosed
  obtain ⟨x, hx⟩ := g.surjective hs.1.subvariety.isIrreducible.genericPoint
  obtain ⟨W, hw, hxw, hws⟩ := (isSpecial_univ F X).inter_preimage_through hmax.1.1 f x
    ⟨trivial, show g x ∈ S from hx.symm ▸ hg.mem⟩
  obtain ⟨V, hv, hwv⟩ := he W hw.isSubvariety
    ((hws.trans Set.inter_subset_right).trans (Set.preimage_mono hmax.1.2))
  obtain ⟨hV, hvt⟩ := hcl V hv
  obtain ⟨U, hu, hwu, hd⟩ := exists_optimal (F := F) hV hw.isSubvariety hwv
  rw [(defect_eq_zero_iff hw.isSubvariety).mpr hw] at hd
  have hb : U ∈ boundedOptimal F V 0 := ⟨hu, by simpa using hd⟩
  have hu' := ((mem_boundedOptimal_zero_iff hV).mp hb).1.1.image f
  have hsu := (hg.mem_closed_set_iff hu'.isSubvariety.isClosed).mp ⟨x, hwu hxw, hx⟩
  exact ⟨U, Set.mem_biUnion hv hb, Set.Subset.antisymm
    (hmax.2 ⟨hu', Set.image_subset_iff.mpr (hu.subset.trans hvt)⟩ hsu) hsu⟩

end DistinguishedCategories
