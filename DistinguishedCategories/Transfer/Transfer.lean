/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Transfer.FieldOfDefinition
public import DistinguishedCategories.BaseChange.BaseChangeAxioms
public import toMathlib.AlgebraicallyClosedTowers.FieldTower

/-!
# Transfer of Zilber–Pink to arbitrary algebraically closed extensions (Theorem 10.7)

Combine descent to a field of definition with induction along a tower to transfer Zilber–Pink
finiteness to arbitrary algebraically closed extensions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

export IntermediateField (exists_closed_simple_extension exists_intermediate_with)

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  (E L : Type u) [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L]

variable (S : Set C)

/-- Both conclusions of Theorem 10.7, simultaneously for all bounds and
all objects in the specified class. -/
structure Transfers : Prop where
  zp {X : C} {m d : ℕ} (hx : X ∈ S) (h : ∀ Y ∈ S, ZP F Y m d) : ZP (baseChange F L) X m d
  finite {X : C} {m d : ℕ} (hx : X ∈ S) (hm : ∀ Y ∈ S, ZP F Y (m - 1) d)
    (hd : ∀ Y ∈ S, ZP F Y m (d - 1)) {V : Set ((baseChange F L).obj X).left}
    (hv : IsSubvariety V) (hle : dim V ≤ m) (hn : ¬ DefinedOver F L V) :
    (boundedOptimal (baseChange F L) V d).Finite

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

lemma definedOver_algebraic [Algebra.IsAlgebraic K L] {V : Set ((baseChange F L).obj X).left}
    (hv : IsSubvariety V) : DefinedOver F L V := by
  let i := projection F L X
  have hu := hv.imageClosure i
  have hg := hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed
  have : LocallyOfFiniteType ((baseChange F L).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (F.obj X).hom (scalarMap K L)))
  have le := ptDim_le_of_extension (F.obj X).hom ((baseChange F L).obj X).hom i
    pullback.condition (n := 0) (by simp [trdeg_eq_zero]) hv.isIrreducible.genericPoint
  rw [ptDim_generic (hg.image i.continuous), ptDim_generic hg, Nat.cast_zero, add_zero] at le
  refine ⟨_, hu, Set.Subset.antisymm ?_ (subset_extended_projection F L V)⟩
  by_contra hn
  have lt := dim_strict ((baseChange F L).obj X).hom hv (hu.extend F L)
    ⟨subset_extended_projection F L V, hn⟩
  rw [dim_extend F L hu] at lt
  exact lt.not_ge le

lemma transfer_algebraic [Algebra.IsAlgebraic K L] : Transfers F L S where
  zp hx h V hv hm := by
    obtain ⟨U, hu, rfl⟩ := definedOver_algebraic F L hv
    rw [dim_extend F L hu] at hm
    exact ZP.finite_extend F L (h _ hx) hu hm
  finite {_ _ _} _ _ _ {_} hv _ hn := (hn (definedOver_algebraic F L hv)).elim

section Step

variable [IsAlgClosed E] [CharZero E] [IsDistinguished (baseChange F E)]

omit [IsAlgClosed K] [CharZero K] [IsDistinguished F] in
lemma transfer_tower_step (ha : WeakFinitenessOn (baseChange F E) S)
    (ht : Algebra.trdeg E L ≤ 1) (ih : Transfers F E S) : Transfers F L S where
  zp hx h := zp_tower F E L
    (zp_extension_one (baseChange F E) L ht ha hx (fun _ hy => ih.zp hy h))
  finite {X m d} hx hm hd {V} hv hle hn := by
    let e := (towerIso F E L X).hom.homeomorph
    have hu := hv.preimage_homeomorph e
    have hd' := (dim_preimage_homeomorph e V).le.trans hle
    apply finite_tower F E L
    change (boundedOptimal (baseChange (baseChange F E) L) (e ⁻¹' V) d).Finite
    by_cases h : DefinedOver (baseChange F E) L (e ⁻¹' V)
    · obtain ⟨U, hU, he⟩ := h
      rw [← he, dim_extend _ _ hU] at hd'
      rw [← he, boundedOptimal_extend _ _ hU]
      exact (ih.finite hx hm hd hU hd' (not_defined_tower F E L hn he)).image _
    exact finite_extension_one (baseChange F E) L ht ha hx (fun _ hy => ih.zp hy hm)
      (fun _ hy => ih.zp hy hd) hu hd' h

end Step

variable [IsAlgClosed L]

/-- The family hypothesis of Theorem 10.7 over intermediate fields. -/
def TransferHypotheses : Prop :=
  ∀ (D : IntermediateField K L) [IsAlgClosed D] [FinTrdeg K D],
    WeakFinitenessOn (baseChange F D) S

lemma exists_transfer_field (ha : TransferHypotheses F L S)
    {V : Set ((baseChange F L).obj X).left} (hv : IsSubvariety V) :
    ∃ D : IntermediateField K L, IsAlgClosed D ∧ FinTrdeg K D ∧ Transfers F D S ∧
      ∃ U : Set ((baseChange F D).obj X).left, IsSubvariety U ∧
        projection (baseChange F D) L X ⁻¹' U = (towerIso F D L X).hom ⁻¹' V := by
  obtain ⟨s, hs, he⟩ := exists_field_of_definition F L hv
  obtain ⟨D, hi, hf, hp, hd⟩ := exists_intermediate_with
    (fun D : IntermediateField K L => Transfers F D S)
    (transfer_algebraic F _ S) (by
      intro A hA hf ih B hB ht
      exact transfer_tower_step F A (B.restrictScalars K) S (ha A) ht ih) hs
  exact ⟨D, hi, hf, hp, he D hd⟩

/-- Theorem 10.7. There is no bound on the transcendence degree of the final extension. -/
theorem transfer (ha : TransferHypotheses F L S) : Transfers F L S where
  zp {X m d} hx h V hv hm := by
    obtain ⟨D, hi, hf, hp, U, hu, he⟩ := exists_transfer_field F L S ha hv
    have le := (dim_preimage_homeomorph (towerIso F D L X).hom.homeomorph V).le.trans hm
    change dim ((towerIso F D L X).hom ⁻¹' V) ≤ _ at le
    rw [← he, dim_extend _ _ hu] at le
    apply finite_tower F D L
    rw [← he]
    exact ZP.finite_extend _ _ (hp.zp hx h) hu le
  finite {X m d} hx hm hd {V} hv hle hn := by
    obtain ⟨D, hi, hf, hp, U, hu, he⟩ := exists_transfer_field F L S ha hv
    have le := (dim_preimage_homeomorph (towerIso F D L X).hom.homeomorph V).le.trans hle
    change dim ((towerIso F D L X).hom ⁻¹' V) ≤ _ at le
    rw [← he, dim_extend _ _ hu] at le
    apply finite_tower F D L
    rw [← he, boundedOptimal_extend _ _ hu]
    exact (hp.finite hx hm hd hu le (not_defined_tower F D L hn he)).image _

section LowerBounds

variable {F L S}

/-- Theorem 10.7(2) with the hypotheses at negative bounds omitted.
If the defect bound is zero, every eligible subvariety is special and
therefore descends. Only the smaller dimension bound is needed. -/
theorem Transfers.finite_of_lower_bounds (h : Transfers F L S) {m d : ℕ} (hx : X ∈ S)
    (hm : 0 < m → ∀ Y ∈ S, ZP F Y (m - 1) d)
    (hd : 0 < d → ∀ Y ∈ S, ZP F Y m (d - 1)) {V : Set ((baseChange F L).obj X).left}
    (hv : IsSubvariety V) (hle : dim V ≤ m) (hn : ¬ DefinedOver F L V) :
    (boundedOptimal (baseChange F L) V d).Finite := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap K L).injective
  by_cases hm' : 0 < m
  · by_cases hd' : 0 < d
    · exact h.finite hx (hm hm') (hd hd') hv hle hn
    obtain rfl : d = 0 := by omega
    obtain ⟨T, ht, hne, hT⟩ := closed_subset_for_defined F L hv hn
    have hz := h.zp hx (hm hm')
    refine (hz.finite_on_proper_closed hv (by omega) ht hne).subset fun W hw => ?_
    have hs := ((mem_boundedOptimal_zero_iff hv).mp hw).1.1
    obtain ⟨U, hu, he⟩ := (isSpecial_baseChange_iff F L).mp hs
    exact ⟨hw, hT W hw.1.subset ⟨U, hu.isSubvariety, he⟩⟩
  obtain rfl : m = 0 := by omega
  exact zp_zero _ _ _ _ hv hle

end LowerBounds

/-- For the class of all objects, (A5) at intermediate fields is supplied by
Definition 9.1. -/
theorem transfer_univ [IsVeryDistinguished F] : Transfers F L Set.univ := by
  apply transfer
  intro D hi hf
  have := IsVeryDistinguished.weakFiniteness (F := F) D
  exact weakFinitenessOn_univ _

end DistinguishedCategories
