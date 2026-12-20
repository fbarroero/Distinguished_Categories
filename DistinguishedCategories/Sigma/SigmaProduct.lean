/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Sigma.SigmaSpecial

/-!
# Products of Σ-special and point-special subvarieties (Proposition 5.11(2))

Prove irreducibility of products using rational slices, then show that products preserve both
Σ-special and point-special subvarieties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

open TopologicalSpace

/-- The support of the product, including nonclosed scheme points. -/
noncomputable def productSet (S : Set (F.obj Y).left) (T : Set (F.obj Z).left) :
    Set (F.obj (Y ⨯ Z)).left :=
  (F.map prod.fst).left ⁻¹' S ∩ (F.map prod.snd).left ⁻¹' T

variable {F} {x : Point F X} {S : Set (F.obj Y).left} {T : Set (F.obj Z).left}

lemma pairPoint_mem_productSet {y : Point F Y} {z : Point F Z}
    (hy : y.val ∈ S) (hz : z.val ∈ T) : (pairPoint y z).val ∈ productSet F S T := by
  obtain ⟨e, e'⟩ := ((exists_pair_point F y z).choose_spec (pairPoint y z).val).mp rfl
  exact ⟨by rw [Set.mem_preimage, e]; exact hy, by rw [Set.mem_preimage, e']; exact hz⟩

/-- Irreducibility by varying one rational coordinate at a time. -/
lemma IsSubvariety.productSet (hs : IsSubvariety S) (ht : IsSubvariety T) :
    IsSubvariety (DistinguishedCategories.productSet F S T) := by
  let p := (F.map (prod.fst : Y ⨯ Z ⟶ Y)).left
  let q := (F.map (prod.snd : Y ⨯ Z ⟶ Z)).left
  let P := DistinguishedCategories.productSet F S T
  have hc : IsClosed P :=
    (hs.isClosed.preimage p.continuous).inter (ht.isClosed.preimage q.continuous)
  refine ⟨hc, ?_, ?_⟩
  · obtain ⟨s, hs', hsc⟩ := nonempty_inter_closedPoints hs.isIrreducible.nonempty
      hs.isClosed.isLocallyClosed
    obtain ⟨t, ht', htc⟩ := nonempty_inter_closedPoints ht.isIrreducible.nonempty
      ht.isClosed.isLocallyClosed
    exact ⟨_, pairPoint_mem_productSet (y := ⟨s, hsc⟩) (z := ⟨t, htc⟩) hs' ht'⟩
  intro U V hu hv hU hV
  have aux (D : Set (F.obj (Y ⨯ Z)).left) (hd : IsOpen D) (hne : (P ∩ D).Nonempty) :
      ∃ W, IsOpen W ∧ (T ∩ W).Nonempty ∧ ∀ z ∈ W, ∃ t ∈ D, q t = z ∧ p t ∈ S := by
    obtain ⟨a, ⟨⟨ha, ha'⟩, had⟩, hac⟩ := nonempty_inter_closedPoints hne
      (hc.isLocallyClosed.inter hd.isLocallyClosed)
    let y : Point F Y := ⟨p a, p.closedPoints_subset_preimage_closedPoints hac⟩
    let z : Point F Z := ⟨q a, q.closedPoints_subset_preimage_closedPoints hac⟩
    obtain ⟨i, _, hi, hj, _⟩ := exists_slice F Z y
    let j := i ≫ (F.map (prod.lift prod.snd prod.fst : Z ⨯ Y ⟶ Y ⨯ Z)).left
    have e (b) : p (j b) = y.val ∧ q (j b) = b := by
      unfold p q j
      rw [Scheme.Hom.comp_apply, ← map_comp_apply, ← map_comp_apply F _ prod.snd,
        prod.lift_fst, prod.lift_snd]
      exact ⟨hj b, hi b⟩
    have he := (exists_pair_point F y z).choose_spec
    have heq : j (q a) = a := ((he _).mpr (e _)).trans ((he _).mpr ⟨rfl, rfl⟩).symm
    refine ⟨j ⁻¹' D, hd.preimage j.continuous, ⟨q a, ha', ?_⟩,
      fun b hb => ⟨j b, hb, (e b).2, ?_⟩⟩
    · rwa [Set.mem_preimage, heq]
    · rw [(e b).1]; exact ha
  obtain ⟨A, ha, hta, hA⟩ := aux U hu hU
  obtain ⟨B, hb, htb, hB⟩ := aux V hv hV
  obtain ⟨b, ⟨hbt, hba, hbb⟩, hbc⟩ := nonempty_inter_closedPoints
    (ht.isIrreducible.2 A B ha hb hta htb)
    (ht.isClosed.isLocallyClosed.inter (ha.inter hb).isLocallyClosed)
  obtain ⟨i, _, hi, hj, hk⟩ := exists_slice F Y (show Point F Z from ⟨b, hbc⟩)
  obtain ⟨u, hu', eu, hsu⟩ := hA b hba
  obtain ⟨v, hv', ev, hsv⟩ := hB b hbb
  obtain ⟨s, hss, hsu', hsv'⟩ := hs.isIrreducible.2 _ _ (hu.preimage i.continuous)
    (hv.preimage i.continuous) ⟨p u, hsu, by rw [Set.mem_preimage]; exact (hk u eu).symm ▸ hu'⟩
    ⟨p v, hsv, by rw [Set.mem_preimage]; exact (hk v ev).symm ▸ hv'⟩
  exact ⟨i s, ⟨by rw [Set.mem_preimage, hi]; exact hss,
    by rw [Set.mem_preimage, hj]; exact hbt⟩, hsu', hsv'⟩

/-- Products of fiber images are themselves fiber images. It suffices to
lift closed target points, since the image on the left is closed. -/
lemma FiberFamily.product_member (A : FiberFamily Y) (B : FiberFamily Z)
    (a : Point F A.parameter) (b : Point F B.parameter) :
    (F.map (prod.map A.projection B.projection)).left ''
      ((F.map (prod.map A.index B.index)).left ⁻¹' {(pairPoint a b).val}) =
      productSet F (A.member F a) (B.member F b) := by
  let f := prod.map A.projection B.projection
  let g := prod.map A.index B.index
  have he (u) : (F.map g).left u = (pairPoint a b).val ↔
      (F.map A.index).left ((F.map prod.fst).left u) = a.val ∧
      (F.map B.index).left ((F.map prod.snd).left u) = b.val := by
    rw [pairPoint, (exists_pair_point F a b).choose_spec, ← map_comp_apply,
      ← map_comp_apply F g prod.snd]
    unfold g
    rw [prod.map_fst, prod.map_snd, map_comp_apply, map_comp_apply]
  have ef (u) : (F.map prod.fst).left ((F.map f).left u) =
      (F.map A.projection).left ((F.map prod.fst).left u) := by
    unfold f
    rw [← map_comp_apply, prod.map_fst, map_comp_apply]
  have es (u) : (F.map prod.snd).left ((F.map f).left u) =
      (F.map B.projection).left ((F.map prod.snd).left u) := by
    unfold f
    rw [← map_comp_apply, prod.map_snd, map_comp_apply]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h, h'⟩ := (he u).mp hu
    exact ⟨⟨_, h, (ef u).symm⟩, ⟨_, h', (es u).symm⟩⟩
  · have hc : IsClosed (productSet F (A.member F a) (B.member F b)) :=
      ((isClosed_fiberImage F A.projection A.index a).preimage
        (F.map prod.fst).left.continuous).inter
      ((isClosed_fiberImage F B.projection B.index b).preimage (F.map prod.snd).left.continuous)
    refine subset_closure.trans
      ((JacobsonSpace.closure_inter_closedPoints_eq_closure hc.isLocallyClosed).ge.trans
        (closure_minimal ?_ (isClosed_fiberImage F f g (pairPoint a b))))
    rintro z ⟨⟨⟨s, hs, hs'⟩, ⟨t, ht, ht'⟩⟩, hz⟩
    obtain ⟨u, hu, hv⟩ := Scheme.exists_preimage_of_isPullback
      (product_isPullback F A.source B.source) s t (Subsingleton.elim _ _)
    refine ⟨u, (he u).mpr (by rw [hu, hv]; exact ⟨hs, ht⟩), ?_⟩
    let v : Point F (Y ⨯ Z) := ⟨z, hz⟩
    have eq := (exists_pair_point F (mapPoint F prod.fst v) (mapPoint F prod.snd v)).choose_spec
    exact ((eq _).mpr ⟨by rw [ef, hu]; exact hs', by rw [es, hv]; exact ht'⟩).trans
      ((eq z).mpr ⟨rfl, rfl⟩).symm

lemma pairPoint_mem_sigmaOrbit {y : Point F Y} {z : Point F Z}
    (hy : y ∈ sigmaOrbit F x Y) (hz : z ∈ sigmaOrbit F x Z) :
    pairPoint y z ∈ sigmaOrbit F x (Y ⨯ Z) := by
  obtain ⟨e, e'⟩ := (eq_pairPoint_iff (pairPoint y z) y z).mp rfl
  rw [mem_sigmaOrbit_prod_iff, e, e']
  exact ⟨hy, hz⟩

/-- Proposition 5.11(2) for Σ-special subvarieties. -/
theorem IsSigmaSpecial.product (h : IsSigmaSpecial F (sigmaOrbit F x) S)
    (h' : IsSigmaSpecial F (sigmaOrbit F x) T) :
    IsSigmaSpecial F (sigmaOrbit F x) (productSet F S T) := by
  have hi := (h.isWeaklySpecial.1.productSet h'.isWeaklySpecial.1).isIrreducible
  obtain ⟨A, a, ha, rfl⟩ := h.presentation
  obtain ⟨B, b, hb, rfl⟩ := h'.presentation
  exact IsSigmaSpecial.of_image _ _ (pairPoint_mem_sigmaOrbit ha hb) hi
    (A.product_member B a b)

lemma IsWeaklySpecial.product (hs : IsWeaklySpecial F S) (ht : IsWeaklySpecial F T) :
    IsWeaklySpecial F (productSet F S T) := by
  have h := hs.1.productSet ht.1
  obtain ⟨D, E, p, q, a, _, rfl⟩ := hs.presentation
  obtain ⟨U, V, f, g, b, _, rfl⟩ := ht.presentation
  refine ⟨h, D ⨯ U, E ⨯ V, prod.map p f, prod.map q g, pairPoint a b, ?_⟩
  rw [FiberFamily.product_member (F := F) (A := ⟨D, E, p, q⟩) (B := ⟨U, V, f, g⟩) a b]
  exact ⟨⟨h.isIrreducible, Set.Subset.rfl⟩, fun _ hu _ => hu.2⟩

/-- Proposition 5.11(2) for point-special subvarieties. -/
theorem IsSigmaPointSpecial.product (h : IsSigmaPointSpecial F (sigmaOrbit F x Y) S)
    (h' : IsSigmaPointSpecial F (sigmaOrbit F x Z) T) :
    IsSigmaPointSpecial F (sigmaOrbit F x (Y ⨯ Z)) (productSet F S T) := by
  obtain ⟨hs, y, hy, hys⟩ := h
  obtain ⟨ht, z, hz, hzt⟩ := h'
  exact ⟨hs.product ht, _, pairPoint_mem_sigmaOrbit hy hz, pairPoint_mem_productSet hys hzt⟩

end DistinguishedCategories
