/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange.BaseChangeDimension
public import DistinguishedCategories.ZilberPink.ZilberPink

/-!
# Descent of optimal subvarieties (Lemma 10.4)

Compare optimal subvarieties of a fixed variety before and after extending the ground field,
preserving the defect bound.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  (L : Type u) [Field L] [Algebra K L]
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {V W : Set (F.obj X).left} {S : Set ((baseChange F L).obj X).left}

lemma IsSubvariety.extend (hv : IsSubvariety V) :
    IsSubvariety (projection F L X ⁻¹' V) :=
  ⟨hv.isClosed.preimage (projection F L X).continuous,
    extension_irreducible (F.obj X).hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) hv⟩

lemma dim_extend (hv : IsSubvariety V) : dim (projection F L X ⁻¹' V) = dim V :=
  dim_extension (F.obj X).hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) hv

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F] in
lemma projection_closure (hv : IsSubvariety V) :
    closure (projection F L X '' (projection F L X ⁻¹' V)) = V := by
  rw [Set.image_preimage_eq _ (projection_surjective F L X), hv.isClosed.closure_eq]

/-- The special closure of any subvariety upstairs descends to the special
closure of its projected image. -/
lemma specialClosure_projection (hs : IsSubvariety S) :
    specialClosure (baseChange F L) S =
      projection F L X ⁻¹' specialClosure F (closure (projection F L X '' S)) := by
  have ht := hs.imageClosure (projection F L X)
  have he := (isSpecial_baseChange_iff F L).mpr ⟨_, ht.specialClosure F, rfl⟩
  refine Set.Subset.antisymm (he.closure_subset (Set.image_subset_iff.mp
    (subset_closure.trans (subset_specialClosure F _)))) ?_
  apply Set.subset_sInter
  intro T hT
  obtain ⟨U, hu, rfl⟩ := (isSpecial_baseChange_iff F L).mp hT.1
  exact Set.preimage_mono (hu.closure_subset
    (closure_minimal (Set.image_subset_iff.mpr hT.2) hu.isSubvariety.isClosed))

lemma defect_extend (hv : IsSubvariety V) :
    defect (baseChange F L) (projection F L X ⁻¹' V) = defect F V := by
  unfold defect
  rw [specialClosure_projection F L (hv.extend F L), projection_closure F L hv,
    dim_extend F L (hv.specialClosure F).isSubvariety, dim_extend F L hv]

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F] in
lemma subset_extended_projection (S : Set ((baseChange F L).obj X).left) :
    S ⊆ projection F L X ⁻¹' closure (projection F L X '' S) :=
  Set.image_subset_iff.mp subset_closure

lemma defect_projection_le (hs : IsSubvariety S) :
    defect F (closure (projection F L X '' S)) ≤ defect (baseChange F L) S := by
  have ht := hs.imageClosure (projection F L X)
  have : LocallyOfFiniteType ((baseChange F L).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (F.obj X).hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  have le := dim_mono ((baseChange F L).obj X).hom hs (ht.extend F L)
    (subset_extended_projection F L S)
  rw [dim_extend F L ht] at le
  unfold defect
  rw [specialClosure_projection F L hs, dim_extend F L (ht.specialClosure F).isSubvariety]
  exact sub_le_sub le_rfl le

lemma IsOptimal.extend (h : IsOptimal F W V) :
    IsOptimal (baseChange F L) (projection F L X ⁻¹' W) (projection F L X ⁻¹' V) := by
  refine ⟨h.subvariety.extend F L, h.ambient.extend F L, Set.preimage_mono h.subset,
    fun T ht hlt hle => ?_⟩
  have hs : T ⊆ projection F L X ⁻¹' closure (projection F L X '' T) :=
    subset_extended_projection F L T
  have hw : W ⊂ closure (projection F L X '' T) := by
    refine ⟨?_, fun he => hlt.2 (hs.trans (Set.preimage_mono he))⟩
    exact (projection_closure F L h.subvariety).ge.trans (closure_mono (Set.image_mono hlt.1))
  rw [defect_extend F L h.subvariety]
  exact (h.lt _ (ht.imageClosure _) hw (closure_minimal (Set.image_subset_iff.mpr hle)
    h.ambient.isClosed)).trans_le (defect_projection_le F L ht)

/-- Lemma 10.4. Every optimal subvariety of an extended subvariety descends,
and descent preserves its defect. No weak finiteness hypothesis is required. -/
theorem IsOptimal.descend (hv : IsSubvariety V)
    (h : IsOptimal (baseChange F L) S (projection F L X ⁻¹' V)) :
    ∃ W, IsOptimal F W V ∧ projection F L X ⁻¹' W = S ∧ defect (baseChange F L) S = defect F W := by
  let W := closure (projection F L X '' S)
  have hw := h.subvariety.imageClosure (projection F L X)
  have hwv : W ⊆ V := closure_minimal (Set.image_subset_iff.mpr h.subset) hv.isClosed
  have he : projection F L X ⁻¹' W = S := by
    have le := subset_extended_projection F L S
    refine Set.Subset.antisymm ?_ le
    by_contra hn
    have lt := h.lt _ (hw.extend F L) ⟨le, hn⟩ (Set.preimage_mono hwv)
    rw [defect_extend F L hw] at lt
    exact lt.not_ge (defect_projection_le F L h.subvariety)
  have hd : defect (baseChange F L) S = defect F W := he ▸ defect_extend F L hw
  refine ⟨W, ⟨hw, hv, hwv, fun T ht hwt htv => ?_⟩, he, hd⟩
  have hlt : S ⊂ projection F L X ⁻¹' T := by
    rw [← he]
    refine ⟨Set.preimage_mono hwt.1, fun hn => hwt.2 ?_⟩
    exact (projection_closure F L ht).ge.trans
      ((closure_mono (Set.image_mono hn)).trans_eq (projection_closure F L hw))
  rw [← hd, ← defect_extend F L ht]
  exact h.lt _ (ht.extend F L) hlt (Set.preimage_mono htv)

/-- The optimal subvarieties with bounded defect of an extended subvariety are
exactly the extensions of the original ones. -/
theorem boundedOptimal_extend (hv : IsSubvariety V) (d : ℕ) :
    boundedOptimal (baseChange F L) (projection F L X ⁻¹' V) d =
      (fun W => projection F L X ⁻¹' W) '' boundedOptimal F V d := by
  ext T
  constructor
  · intro h
    obtain ⟨W, hw, he, hd⟩ := IsOptimal.descend F L hv h.1
    exact ⟨W, ⟨hw, hd.ge.trans h.2⟩, he⟩
  · rintro ⟨W, hw, rfl⟩
    exact ⟨IsOptimal.extend F L hw.1, (defect_extend F L hw.1.subvariety).le.trans hw.2⟩

lemma ZP.finite_extend {m d : ℕ} (h : ZP F X m d) (hv : IsSubvariety V)
    (hd : dim V ≤ m) :
    (boundedOptimal (baseChange F L) (projection F L X ⁻¹' V) d).Finite := by
  rw [boundedOptimal_extend F L hv]
  exact (h V hv hd).image _

end DistinguishedCategories
