/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.Relative

/-!
# Defect and the defect condition (Section 7)

Define defect and weak defect, then compare their changes under inclusion. This comparison
implies that optimal subvarieties are weakly optimal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- Definition 7.1. The defect of a subvariety. -/
noncomputable def defect (V : Set (F.obj X).left) : ℤ :=
  dim (specialClosure F V) - dim V

/-- Definition 7.1. The weak defect of a subvariety. -/
noncomputable def weakDefect (V : Set (F.obj X).left) : ℤ :=
  dim (weaklySpecialClosure F V) - dim V

variable {V W : Set (F.obj X).left}

lemma weakDefect_nonneg (hv : IsSubvariety V) : 0 ≤ weakDefect F V :=
  sub_nonneg.mpr (dim_mono (F.obj X).hom hv (hv.weaklySpecialClosure F).1
    (subset_weaklySpecialClosure F V))

lemma weakDefect_le_defect (hv : IsSubvariety V) : weakDefect F V ≤ defect F V :=
  sub_le_sub (dim_mono (F.obj X).hom (hv.weaklySpecialClosure F).1
    (hv.specialClosure F).isSubvariety (weaklySpecialClosure_subset_specialClosure F hv)) le_rfl

lemma defect_nonneg (hv : IsSubvariety V) : 0 ≤ defect F V :=
  (weakDefect_nonneg F hv).trans (weakDefect_le_defect F hv)

variable {F}

/-- Enlarge a subvariety inside its special closure while preserving its image.
The enlargement realizes the full relative dimension of the special closure. -/
lemma IsWeaklySpecial.exists_enlargement (h : IsWeaklySpecial F V) (f : X ⟶ Y) :
    ∃ T, IsWeaklySpecial F T ∧ V ⊆ T ∧ T ⊆ specialClosure F V ∧
      (F.map f).left '' T = (F.map f).left '' V ∧
      dim (specialClosure F V) - dim ((F.map f).left '' specialClosure F V) =
        dim T - dim ((F.map f).left '' V) := by
  have hs := h.1.specialClosure F
  have hi := h.image f
  have hg := h.1.isIrreducible.isGenericPoint_genericPoint h.1.isClosed
  have hu := hs.uniform f
  obtain ⟨t, hts, ht, he, hd⟩ := hu.lift _ (subset_specialClosure F V hg.mem)
  have hc : closure {t} ⊆ specialClosure F V ∩
      (F.map f).left ⁻¹' ((F.map f).left '' V) :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨hts, _, hg.mem, he.symm⟩)
      (hs.isSubvariety.isClosed.inter (hi.1.isClosed.preimage (F.map f).left.continuous))
  obtain ⟨T, hT, hct, hts'⟩ := hs.isWeaklySpecial.inter_preimage_piece hi f
    (isSubvariety_closure_point t) hc
  have hvt : V ⊆ T := (show V ⊆ closure {t} from hg.def ▸ ht.closure_subset).trans hct
  have hts'' := hts'.trans Set.inter_subset_left
  have him := Set.Subset.antisymm (Set.image_subset_iff.mpr
    (hts'.trans Set.inter_subset_right)) (Set.image_mono hvt)
  refine ⟨T, hT, hvt, hts'', him, ?_⟩
  have hle := (hT.uniform f).mono hu hT.1.isIrreducible.nonempty hts''
  rw [him] at hle
  have ht' := ptDim_le_dim (F.obj X).hom hT.1 (hct (subset_closure (Set.mem_singleton t)))
  rw [ptDim_generic (hg.image (F.map f).left.continuous), hi.1.isClosed.closure_eq] at hd
  omega

/-- Special closure of the locus of a point commutes with distinguished maps. -/
lemma specialClosure_point_image (f : X ⟶ Y) (t : (F.obj X).left) :
    (F.map f).left '' specialClosure F (closure {t}) =
      specialClosure F (closure {(F.map f).left t}) := by
  rw [← specialClosure_image F f (isSubvariety_closure_point t),
    closure_image_closure (F.map f).left.continuous, Set.image_singleton]

/-- The key case of Theorem 7.2. The smaller subvariety need not be weakly special.
We lift its generic point to the presenting fiber, then generalize the lift
inside the enlargement without changing its image. -/
lemma IsWeaklySpecial.defect_anti (hW : IsWeaklySpecial F W) (hV : IsSubvariety V)
    (hVW : V ⊆ W) : defect F W ≤ defect F V := by
  obtain ⟨A, Z, f, g, z, hirr, rfl⟩ := hW.presentation
  let B := (F.map g).left ⁻¹' {z.val}
  let S := specialClosure F B
  have hb : IsWeaklySpecial F B := by
    refine HasPresentation.isWeaklySpecial ⟨A, Z, 𝟙 A, g, z, hirr, ?_⟩
    rw [F.map_id, Over.id_left]
    exact Set.image_id _
  have hs : IsSpecial F S := hb.1.specialClosure F
  obtain ⟨T, ht, hbt, hts, htf, hdim⟩ := hb.exists_enlargement f
  have hsf : (F.map f).left '' S = specialClosure F ((F.map f).left '' B) := by
    rw [← hW.1.isClosed.closure_eq, specialClosure_image F f hb.1]
  have hgdim := (ht.uniform g).eq_of_component (hs.uniform g) hts hs.isSubvariety.isClosed
    (y := z.val) (B := B) ⟨⟨hirr, Set.subset_inter (subset_specialClosure F B)
      Set.Subset.rfl⟩, fun _ hu _ => hu.2.trans Set.inter_subset_right⟩ hbt
  have hv := hV.isIrreducible.isGenericPoint_genericPoint hV.isClosed
  obtain ⟨b, hbz, hbf⟩ := hVW hv.mem
  obtain ⟨t, htt, htb, hft, htd⟩ := (ht.uniform f).lift b (hbt hbz)
  let S' := specialClosure F (closure {t})
  have hs' : IsSpecial F S' := (isSubvariety_closure_point t).specialClosure F
  have hsub : S' ⊆ S := hs.closure_subset
    (closure_minimal (Set.singleton_subset_iff.mpr (hts htt)) hs.isSubvariety.isClosed)
  have ht' : t ∈ S' := subset_specialClosure F _ (subset_closure rfl)
  have hsf' : (F.map f).left '' S' = specialClosure F V := by
    unfold S'
    rw [specialClosure_point_image, hft, hbf, hv.def]
  have hsg : (F.map g).left '' S' = (F.map g).left '' S := by
    refine Set.Subset.antisymm (Set.image_mono hsub) ?_
    have hmem : z.val ∈ (F.map g).left '' S' :=
      ⟨b, subset_specialClosure F _ htb.mem_closure, hbz⟩
    rw [show S = specialClosure F B from rfl, ← specialClosure_image F g hb.1]
    have hi := hs'.image g
    apply hi.closure_subset
    apply closure_minimal _ hi.isSubvariety.isClosed
    rintro _ ⟨a, ha, rfl⟩
    exact (show (F.map g).left a = z.val from ha).symm ▸ hmem
  have le₁ := (hs'.uniform f).mono (hs.uniform f) hs'.isSubvariety.isIrreducible.nonempty hsub
  have le₂ := (hs'.uniform g).bound t ht'
  have le₃ := ptDim_le_dim (F.obj Z).hom (ht.image g).1
    (Set.mem_image_of_mem (F.map g).left htt)
  rw [hsf', hsf] at le₁
  rw [hsg] at le₂
  rw [hbf, ptDim_generic hv, htf] at htd
  change dim S - dim ((F.map f).left '' S) = _ at hdim
  rw [hsf] at hdim
  change defect F ((F.map f).left '' B) ≤ _
  unfold defect
  change ptDim t = dim V + (dim T - dim ((F.map f).left '' B)) at htd
  omega

variable (F)

/-- Theorem 7.2 (defect condition), expressed as the difference of the two defects. -/
theorem defect_condition (hV : IsSubvariety V) (hW : IsSubvariety W) (hVW : V ⊆ W) :
    defect F W - weakDefect F W ≤ defect F V - weakDefect F V := by
  have h := (hW.weaklySpecialClosure F).defect_anti (hV.weaklySpecialClosure F).1
    (weaklySpecialClosure_mono F hVW)
  unfold defect at h
  rw [specialClosure_weaklySpecialClosure F hV, specialClosure_weaklySpecialClosure F hW] at h
  unfold defect weakDefect
  omega

end DistinguishedCategories
