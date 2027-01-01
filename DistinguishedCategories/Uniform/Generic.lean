/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Transfer.Transfer
public import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Realizing generic points over a smaller field

Given a subvariety over a large algebraically closed extension, find a rational
point whose projection is generic in the closure of the projected subvariety.
Only infinite transcendence degree over the original field is needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

open Cardinal

variable {K E L : Type u} [Field K] [Field E] [Field L]

lemma finTrdeg_embedding [Algebra E L] [IsAlgClosed L] (h : ℵ₀ ≤ Algebra.trdeg E L)
    (M : Type u) [Field M] [Algebra E M] [FinTrdeg E M] : Nonempty (M →ₐ[E] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E M
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E L
  have he : #s ≤ #t := by
    rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg]
    exact (trdeg_lt_aleph0 E M).le.trans h
  obtain ⟨i⟩ := he
  let D := Algebra.adjoin E (Set.range ((↑) : s → M))
  have hi := ht.1.comp i i.injective
  let j : D →ₐ[E] L := (Algebra.adjoin E _).val.comp
    (hs.1.aevalEquiv.symm.trans hi.aevalEquiv).toAlgHom
  let _ := j.toRingHom.toAlgebra
  have : IsScalarTower E D L := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : Module.IsTorsionFree D L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (show Function.Injective j from Subtype.val_injective.comp
        (hs.1.aevalEquiv.symm.trans hi.aevalEquiv).injective)
  have : Algebra.IsAlgebraic D M := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := D) (S := M) (M := L)).restrictScalars E⟩

lemma exists_rational_lift [Algebra E L] [IsAlgClosed L] (h : ℵ₀ ≤ Algebra.trdeg E L)
    {A : Scheme.{u}} (p : A ⟶ Spec ↧E) [LocallyOfFiniteType p] (x : A) :
    ∃ t : ↥(pullback p (scalarMap E L) : Scheme.{u}),
      IsClosed {t} ∧ pullback.fst p (scalarMap E L) t = x := by
  let M := A.residueField x
  let φ := Spec.preimage (A.fromSpecResidueField x ≫ p)
  let _ := φ.hom.toAlgebra
  obtain ⟨n, _, hn⟩ := point_dimension p x
  have : FinTrdeg E M := finTrdeg_iff_trdeg.mpr (by
    change pointTrdeg p x < ℵ₀
    rw [hn]
    simp)
  obtain ⟨j⟩ := finTrdeg_embedding h M
  let a := Spec.map (CommRingCat.ofHom j.toRingHom) ≫ A.fromSpecResidueField x
  have ha : a ≫ p = scalarMap E L := by
    unfold a
    rw [Category.assoc, ← Spec.map_preimage (A.fromSpecResidueField x ≫ p), ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => j.commutes z))
  let b := pullback.lift a (𝟙 _) (ha.trans (Category.id_comp _).symm)
  have : IsClosedImmersion b := isClosedImmersion_of_comp_eq_id _ _ (pullback.lift_snd ..)
  let o := IsLocalRing.closedPoint L
  refine ⟨b o, ?_, ?_⟩
  · have eq : Set.range b = {b o} := by
      ext t
      exact ⟨fun ⟨s, hs⟩ => hs ▸ congrArg b (Subsingleton.elim s o),
        fun ht => ⟨o, (show t = b o from ht).symm⟩⟩
    rw [← eq]
    exact b.isClosedEmbedding.isClosed_range
  · have he : b ≫ pullback.fst p (scalarMap E L) = a := pullback.lift_fst ..
    change (b ≫ pullback.fst p (scalarMap E L)) o = x
    rw [he]
    exact Scheme.fromSpecResidueField_apply x (Spec.map (CommRingCat.ofHom j.toRingHom) o)

variable {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable (L) [Algebra K L] [IsAlgClosed L]

set_option backward.isDefEq.respectTransparency false in
/-- A rational point with exactly the same ground-field locus as the subvariety. -/
theorem exists_generic_point_over (h : ℵ₀ ≤ Algebra.trdeg K L)
    {V : Set ((baseChange F L).obj X).left} (hv : IsSubvariety V) :
    ∃ t : Point (baseChange F L) X, t.val ∈ V ∧
      closure {projection F L X t.val} = closure (projection F L X '' V) := by
  obtain ⟨s, hs, hd⟩ := exists_field_of_definition F L hv
  obtain ⟨D, hD, hf, _, hsub⟩ := exists_intermediate_with
    (fun _ : IntermediateField K L => True) trivial (by intros; trivial) hs
  obtain ⟨U, hu, he⟩ := hd D hsub
  have hL : ℵ₀ ≤ Algebra.trdeg D L := by
    rw [← trdeg_add_eq K D] at h
    exact le_of_not_gt fun h' => h.not_gt (add_lt_aleph0 (trdeg_lt_aleph0 K D) h')
  have hg := hu.isIrreducible.isGenericPoint_genericPoint hu.isClosed
  obtain ⟨t, ht, ht'⟩ := exists_rational_lift hL ((baseChange F D).obj X).hom
    hu.isIrreducible.genericPoint
  let i := (towerIso F D L X).hom
  let q := projection (baseChange F D) L X
  change q t = _ at ht'
  change q ⁻¹' U = i ⁻¹' V at he
  have hx : i t ∈ V := he.le (show q t ∈ U from ht'.symm ▸ hg.mem)
  have hc : IsClosed {i t} := by
    rw [← Set.image_singleton (f := ⇑i) (a := t)]
    exact i.isClosedMap _ ht
  refine ⟨⟨i t, hc⟩, hx, Set.Subset.antisymm
    (closure_mono (Set.singleton_subset_iff.mpr ⟨_, hx, rfl⟩)) ?_⟩
  have eq (z) : projection F L X (i z) = projection F D X (q z) := by
    change (i ≫ projection F L X) z = _
    rw [towerIso_projection]
    rfl
  change closure _ ⊆ closure {projection F L X (i t)}
  rw [eq, ht', (hg.image (projection F D X).continuous).def]
  apply closure_mono
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨b, rfl⟩ := i.homeomorph.surjective z
  exact ⟨q b, he.ge hz, (eq b).symm⟩

end DistinguishedCategories
