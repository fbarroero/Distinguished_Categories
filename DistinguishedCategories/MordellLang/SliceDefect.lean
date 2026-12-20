/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.MordellLang.MordellLang
public import DistinguishedCategories.Sigma.SigmaProduct

/-!
# Defect on a rational slice (Theorem 7.4 of the second paper)

Identify the subvarieties in a slice with those of the first factor. Use uniformity on
the special closure to characterize Σ-special subvarieties by the minimum possible defect.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {V W : Set (F.obj Z).left} {x : Point F X}

lemma IsSubvariety.slice (hv : IsSubvariety V) (x : Point F X) :
    IsSubvariety (sliceAt V x) :=
  hv.productSet (isWeaklySpecial_singleton x).1

lemma fst_slice (V : Set (F.obj Z).left) (x : Point F X) :
    (F.map prod.fst).left '' sliceAt V x = V := by
  obtain ⟨i, _, hi, hj, _⟩ := exists_slice F Z x
  exact Set.Subset.antisymm (Set.image_subset_iff.mpr Set.inter_subset_left)
    fun t ht => ⟨i t, ⟨by rw [Set.mem_preimage, hi]; exact ht, hj _⟩, hi t⟩

lemma snd_slice (hv : IsSubvariety V) (x : Point F X) :
    (F.map prod.snd).left '' sliceAt V x = {x.val} := by
  obtain ⟨t, ht⟩ := (hv.slice x).isIrreducible.nonempty
  exact Set.Subset.antisymm (Set.image_subset_iff.mpr Set.inter_subset_right)
    (Set.singleton_subset_iff.mpr ⟨t, ht, ht.2⟩)

omit [IsAlgClosed K] [CharZero K] [HasTerminal C] [IsDistinguished F] in
lemma slice_mono (x : Point F X) (h : W ⊆ V) : sliceAt W x ⊆ sliceAt V x :=
  Set.inter_subset_inter (Set.preimage_mono h) Set.Subset.rfl

lemma slice_subset_iff : sliceAt W x ⊆ sliceAt V x ↔ W ⊆ V :=
  ⟨fun h => (fst_slice W x).ge.trans ((Set.image_mono h).trans (fst_slice V x).le), slice_mono x⟩

lemma slice_injective (x : Point F X) :
    Function.Injective (fun V : Set (F.obj Z).left => sliceAt V x) :=
  fun _ _ h => Set.Subset.antisymm (slice_subset_iff.mp h.le) (slice_subset_iff.mp h.ge)

lemma exists_slice_subvariety {S : Set (F.obj (Z ⨯ X)).left} (hs : IsSubvariety S)
    (hle : S ⊆ (F.map prod.snd).left ⁻¹' {x.val}) :
    ∃ U : Set (F.obj Z).left, IsSubvariety U ∧ sliceAt U x = S := by
  obtain ⟨i, _, hi, hj, hk⟩ := exists_slice F Z x
  let p := (F.map (prod.fst : Z ⨯ X ⟶ Z)).left
  have he : p '' S = i ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      change i ((F.map prod.fst).left t) ∈ S
      rwa [hk t (hle ht)]
    · intro hz
      exact ⟨i z, hz, hi z⟩
  refine ⟨p '' S, ⟨by rw [he]; exact hs.isClosed.preimage i.continuous,
    hs.isIrreducible.image _ p.continuous.continuousOn⟩, Set.Subset.antisymm ?_
      (fun t ht => ⟨⟨t, ht, rfl⟩, hle ht⟩)⟩
  rintro t ⟨ht, ht'⟩
  rw [Set.mem_preimage, he, Set.mem_preimage, hk _ ht'] at ht
  exact ht

lemma dim_slice (hv : IsSubvariety V) (x : Point F X) : dim (sliceAt V x) = dim V := by
  obtain ⟨i, hi, _, _, hk⟩ := exists_slice F Z x
  have : LocallyOfFiniteType i := by
    have : LocallyOfFiniteType (i ≫ (F.obj (Z ⨯ X)).hom) := by
      rw [← Over.w (F.map (prod.fst : Z ⨯ X ⟶ Z)), ← Category.assoc, hi, Category.id_comp]
      infer_instance
    exact locallyOfFiniteType_of_comp i (F.obj (Z ⨯ X)).hom
  have hg := (hv.slice x).isIrreducible.isGenericPoint_genericPoint (hv.slice x).isClosed
  let p := (F.map (prod.fst : Z ⨯ X ⟶ Z)).left
  have he := hg.image p.continuous
  rw [fst_slice, hv.isClosed.closure_eq] at he
  rw [← ptDim_generic hg, ← ptDim_generic he]
  have h := ptDim_image_le (F.obj (Z ⨯ X)).hom i (p (hv.slice x).isIrreducible.genericPoint)
  unfold p at h
  rw [hk _ hg.mem.2] at h
  exact le_antisymm h (ptDim_image_le (F.obj Z).hom p _)

lemma weaklySpecialClosure_slice (hv : IsSubvariety V) (x : Point F X) :
    weaklySpecialClosure F (sliceAt V x) = sliceAt (weaklySpecialClosure F V) x := by
  have he := weaklySpecialClosure_image F prod.fst (hv.slice x)
  rw [fst_slice, hv.isClosed.closure_eq] at he
  have hs := weaklySpecialClosure_subset_fiber (hv.slice x) prod.snd x Set.inter_subset_right
  obtain ⟨U, _, hu⟩ := exists_slice_subvariety ((hv.slice x).weaklySpecialClosure F).1 hs
  rw [← hu, fst_slice] at he
  rw [he, hu]

lemma weakDefect_slice (hv : IsSubvariety V) (x : Point F X) :
    weakDefect F (sliceAt V x) = weakDefect F V := by
  rw [weakDefect, weaklySpecialClosure_slice hv, dim_slice (hv.weaklySpecialClosure F).1,
    dim_slice hv, weakDefect]

lemma slice_dimension_bound (hv : IsSubvariety V) (x : Point F X)
    {U : Set (F.obj (Z ⨯ X)).left} (hu : IsSubvariety U)
    (hle : U ⊆ specialClosure F (sliceAt V x) ∩ (F.map prod.snd).left ⁻¹' {x.val}) :
    dim U ≤ dim (specialClosure F (sliceAt V x)) - dim (specialClosure F {x.val}) := by
  have he := specialClosure_image F prod.snd (hv.slice x)
  rw [snd_slice hv, (show IsClosed {x.val} from x.property).closure_eq] at he
  have hg := hu.isIrreducible.isGenericPoint_genericPoint hu.isClosed
  have le := (((hv.slice x).specialClosure F).uniform prod.snd).bound _ (hle hg.mem).1
  rwa [ptDim_generic hg, show (F.map prod.snd).left _ = x.val from (hle hg.mem).2,
    ptDim_point, zero_add, ← he] at le

lemma defect_slice_lower (hv : IsSubvariety V) (x : Point F X) :
    dim (specialClosure F {x.val}) ≤ defect F (sliceAt V x) := by
  have le := slice_dimension_bound hv x (hv.slice x)
    (Set.subset_inter (subset_specialClosure F _) Set.inter_subset_right)
  unfold defect
  omega

/-- Equality in the defect bound is equivalent to Σ-specialness. -/
theorem isSigmaSpecial_iff_defect_slice (hv : IsSubvariety V) :
    IsSigmaSpecial F (sigmaOrbit F x) V ↔
      defect F (sliceAt V x) = dim (specialClosure F {x.val}) := by
  rw [isSigmaSpecial_iff_slice]
  have hs := (hv.slice x).specialClosure F
  have hsub : sliceAt V x ⊆ specialClosure F (sliceAt V x) ∩
      (F.map prod.snd).left ⁻¹' {x.val} :=
    Set.subset_inter (subset_specialClosure F _) Set.inter_subset_right
  constructor
  · rintro ⟨B, hb, hc⟩
    have hc' : IsComponent (sliceAt V x) (specialClosure F (sliceAt V x) ∩
        (F.map prod.snd).left ⁻¹' {x.val}) :=
      ⟨⟨hc.1.1, hsub⟩, fun T ht => hc.2 ⟨ht.1, ht.2.trans (Set.inter_subset_inter
        (hb.closure_subset (hc.1.2.trans Set.inter_subset_left)) Set.Subset.rfl)⟩⟩
    have he := specialClosure_image F prod.snd (hv.slice x)
    rw [snd_slice hv, (show IsClosed {x.val} from x.property).closure_eq] at he
    have hd := (hs.uniform prod.snd).dim_component (F.obj X).hom hs.isSubvariety.isClosed hc'
    rw [← he] at hd
    unfold defect
    omega
  · intro hd
    refine ⟨_, hs, ⟨(hv.slice x).isIrreducible, hsub⟩, fun T ht hst => ?_⟩
    have hc := hs.isSubvariety.isClosed.inter ((show IsClosed {x.val} from x.property).preimage
      (F.map (prod.snd : Z ⨯ X ⟶ X)).left.continuous)
    have hu : IsSubvariety (closure T) := ⟨isClosed_closure, ht.1.closure⟩
    have le := slice_dimension_bound hv x hu (closure_minimal ht.2 hc)
    by_contra hn
    have lt := dim_strict (F.obj (Z ⨯ X)).hom (hv.slice x) hu
      ⟨hst.trans subset_closure, fun h => hn (subset_closure.trans h)⟩
    unfold defect at hd
    omega

/-- The optimal subvarieties at minimum defect are precisely the slices
of maximal Σ-special subvarieties. -/
theorem maximalSigmaSpecial_iff_slice (hv : IsSubvariety V) :
    W ∈ maximalSigmaSpecial F x V ↔ IsOptimal F (sliceAt W x) (sliceAt V x) ∧
      defect F (sliceAt W x) = dim (specialClosure F {x.val}) := by
  constructor
  · intro h
    have hw := h.1.1.isWeaklySpecial.1
    have he := (isSigmaSpecial_iff_defect_slice hw).mp h.1.1
    refine ⟨⟨hw.slice x, hv.slice x, slice_mono x h.1.2, ?_⟩, he⟩
    intro T ht hwt htv
    obtain ⟨U, hu, rfl⟩ := exists_slice_subvariety ht (htv.trans Set.inter_subset_right)
    rw [he]
    exact lt_of_le_of_ne (defect_slice_lower hu x) fun heq =>
      hwt.2 (slice_mono x (h.2 ⟨(isSigmaSpecial_iff_defect_slice hu).mpr heq.symm,
        slice_subset_iff.mp htv⟩ (slice_subset_iff.mp hwt.1)))
  · rintro ⟨ho, he⟩
    obtain ⟨U, hu, heq⟩ := exists_slice_subvariety ho.subvariety Set.inter_subset_right
    obtain rfl : U = W := slice_injective x heq
    refine ⟨⟨(isSigmaSpecial_iff_defect_slice hu).mpr he, slice_subset_iff.mp ho.subset⟩, ?_⟩
    intro T ht hut
    by_contra hn
    have lt := ho.lt _ (ht.1.isWeaklySpecial.1.slice x)
      ⟨slice_mono x hut, fun h => hn (slice_subset_iff.mp h)⟩ (slice_mono x ht.2)
    rw [he, (isSigmaSpecial_iff_defect_slice ht.1.isWeaklySpecial.1).mp ht.1] at lt
    exact lt_irrefl _ lt

/-- Theorem 7.4. Zilber–Pink on the product implies strong Mordell–Lang. -/
theorem ZP.sml {m : ℕ} (h : ZP F (Z ⨯ X) m (dim (specialClosure F {x.val})).toNat) :
    SML F x Z m := by
  intro V hv hm
  have hf := h _ (hv.slice x) (by rwa [dim_slice hv])
  apply Set.Finite.of_finite_image (f := fun S => sliceAt S x) _ (slice_injective x).injOn
  refine hf.subset ?_
  rintro _ ⟨W, hw, rfl⟩
  obtain ⟨ho, he⟩ := (maximalSigmaSpecial_iff_slice hv).mp hw
  exact ⟨ho, he.le.trans (by omega)⟩

end DistinguishedCategories
