/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Sigma.SigmaOrbit

/-!
# Σ-special and point-special subvarieties (Section 5 of the second paper)

Define both notions of specialness relative to an orbit. Characterize Σ-special subvarieties
by slices and prove that point-special implies Σ-special under (A5).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- Definition 5.1 for an arbitrary collection of sets of closed points. -/
def IsSigmaSpecial (σ : ∀ Y, Set (Point F Y)) (S : Set (F.obj Z).left) : Prop :=
  ∃ (A : FiberFamily Z) (t : Point F A.parameter), t ∈ σ A.parameter ∧
    IsComponent S (A.member F t)

/-- Definition 5.5. A weakly special subvariety containing a point of the given set. -/
def IsSigmaPointSpecial (σ : Set (Point F Z)) (S : Set (F.obj Z).left) : Prop :=
  IsWeaklySpecial F S ∧ ∃ z ∈ σ, z.val ∈ S

/-- Definition 5.7. A point whose singleton is Σ-special. -/
def IsSigmaSpecialPoint (x : Point F X) (z : Point F Z) : Prop :=
  IsSigmaSpecial F (sigmaOrbit F x) {z.val}

variable {F} {x : Point F X} {S : Set (F.obj Z).left}

lemma IsSigmaSpecial.isWeaklySpecial {σ : ∀ Y, Set (Point F Y)}
    (h : IsSigmaSpecial F σ S) : IsWeaklySpecial F S := by
  obtain ⟨A, t, _, hc⟩ := h
  exact ⟨hc.isSubvariety (isClosed_fiberImage F A.projection A.index t), A.source, A.parameter,
    A.projection, A.index, t, hc⟩

lemma IsSigmaSpecial.of_image (f : Y ⟶ Z) {T : C} (g : Y ⟶ T) {t : Point F T}
    (ht : t ∈ sigmaOrbit F x T) (hi : IsIrreducible S)
    (he : (F.map f).left '' ((F.map g).left ⁻¹' {t.val}) = S) :
    IsSigmaSpecial F (sigmaOrbit F x) S := by
  refine ⟨⟨Y, T, f, g⟩, t, ht, ?_⟩
  change IsComponent S ((F.map f).left '' ((F.map g).left ⁻¹' {t.val}))
  rw [he]
  exact ⟨⟨hi, Set.Subset.rfl⟩, fun _ h _ => h.2⟩

/-- Lemma 5.2. All special subvarieties are Σ-special for every orbit. -/
theorem IsSpecial.isSigmaSpecial (h : IsSpecial F S) (x : Point F X) :
    IsSigmaSpecial F (sigmaOrbit F x) S := by
  have hi := h.isSubvariety.isIrreducible
  obtain ⟨Y, f, rfl⟩ := h
  let t := mapPoint F (terminal.from X) x
  apply IsSigmaSpecial.of_image f (terminal.from Y)
    (mapPoint_mem_sigmaOrbit (mem_sigmaOrbit_self x) (terminal.from X)) hi
  have he : (F.map (terminal.from Y)).left ⁻¹' {t.val} = Set.univ :=
    Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
  rw [he, Set.image_univ]

/-- Refinement of a fiber image through a prescribed point, retaining
membership of the new parameter in the same orbit. -/
lemma sigma_piece_through (f : Y ⟶ Z) {T : C} (g : Y ⟶ T)
    {t : Point F T} (ht : t ∈ sigmaOrbit F x T) {z}
    (hz : z ∈ (F.map f).left '' ((F.map g).left ⁻¹' {t.val})) :
    ∃ (A : FiberFamily Z) (a : Point F A.parameter), a ∈ sigmaOrbit F x A.parameter ∧
      IsIrreducible (A.member F a) ∧ z ∈ A.member F a ∧
      A.member F a ⊆ (F.map f).left '' ((F.map g).left ⁻¹' {t.val}) := by
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨W, D, p, q, r, comm, _, hp, hr, _, d, hd⟩ :=
    IsDistinguished.factorization (F := F) g
  obtain ⟨w, rfl⟩ := (F.map p).left.surjective y
  have eq (b : (F.obj W).left) :
      (F.map r).left ((F.map q).left b) = (F.map g).left ((F.map p).left b) := by
    rw [← map_comp_apply, ← map_comp_apply, comm]
  have hw : (F.map r).left ((F.map q).left w) = t.val := (eq w).trans hy
  let a : Point F D := ⟨(F.map q).left w, hr.isClosed_of_apply _ (by rw [hw]; exact t.property)⟩
  have ha := (mem_sigmaOrbit_mapPoint_iff x r hr a).mp
    (show mapPoint F r a ∈ sigmaOrbit F x T by rwa [show mapPoint F r a = t from Subtype.ext hw])
  have hi : IsIrreducible ((F.map q).left ⁻¹' {a.val}) :=
    isIrreducible_iff_irreducibleSpace.mpr
      (((F.map q).left.fiberHomeo a.val).irreducibleSpace_iff.mp (hd a.val).1)
  refine ⟨⟨W, D, p ≫ f, q⟩, a, ha, hi.image _ (F.map (p ≫ f)).left.continuous.continuousOn,
    ⟨w, rfl, map_comp_apply ..⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨(F.map p).left b, (eq b).symm.trans ((congrArg (F.map r).left hb).trans hw),
    (map_comp_apply ..).symm⟩

/-- Lemma 5.3. A Σ-special subvariety is an entire fiber image. -/
theorem IsSigmaSpecial.presentation (h : IsSigmaSpecial F (sigmaOrbit F x) S) :
    ∃ (A : FiberFamily Z) (a : Point F A.parameter),
      a ∈ sigmaOrbit F x A.parameter ∧ A.member F a = S := by
  have hs := h.isWeaklySpecial.1
  obtain ⟨B, t, ht, hc⟩ := h
  have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  obtain ⟨A, a, ha, hi, hm, hsub⟩ := sigma_piece_through B.projection B.index ht (hc.1.2 hg.mem)
  have he := (hg.mem_closed_set_iff (isClosed_fiberImage F A.projection A.index a)).mp hm
  exact ⟨A, a, ha, Set.Subset.antisymm (hc.2 ⟨hi, hsub⟩ he) he⟩

lemma ptDim_point (t : Point F X) : ptDim t.val = 0 := by
  rw [ptDim, (show IsClosed {t.val} from t.property).closure_eq, dim_singleton t]

/-- Every fiber image has point dimensions bounded by the dimension of
any nonempty irreducible fiber image of the same family. -/
lemma FiberFamily.ptDim_le (A : FiberFamily Z) (a b : Point F A.parameter)
    (ha : IsSubvariety (A.member F a)) {u} (hu : u ∈ A.member F b) :
    ptDim u ≤ dim (A.member F a) := by
  obtain ⟨d, hd⟩ := uniform_univ F A.index
  obtain ⟨e, he⟩ := uniform_fiber_all F A.projection A.index
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨w, hw, _, _, hwe⟩ := (he b).lift v hv
  have hwd := hd.bound w trivial
  rw [show (F.map A.index).left w = b.val from hw, ptDim_point b] at hwd
  obtain ⟨s, hs⟩ := ha.isIrreducible.nonempty
  obtain ⟨t, ht, _⟩ := hs
  obtain ⟨r, _, _, hr, hrd⟩ := hd.lift t trivial
  rw [show (F.map A.index).left t = a.val from ht] at hr hrd
  rw [ptDim_point a] at hrd
  have hre := (he a).bound r hr
  have le := ptDim_le_dim (F.obj Z).hom ha (show (F.map A.projection).left r ∈ A.member F a
    from ⟨r, hr, rfl⟩)
  omega

/-- Lemma 5.4, (1) ↔ (3). The original starting point suffices as parameter. -/
theorem isSigmaSpecial_iff_start :
    IsSigmaSpecial F (sigmaOrbit F x) S ↔ ∃ (Y : C) (f : Y ⟶ Z) (g : Y ⟶ X),
      IsComponent S ((F.map f).left '' ((F.map g).left ⁻¹' {x.val})) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hs := h.isWeaklySpecial.1
    obtain ⟨A, a, ha, rfl⟩ := h.presentation
    obtain ⟨B, p, q, b, hq, hb, rfl⟩ := ha
    have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
    obtain ⟨y, hy, he⟩ := hg.mem
    obtain ⟨W, u, v, w, hw, hw', eq⟩ := exists_span F A.index p y b.val hy
    let f := u ≫ A.projection
    let g := v ≫ q
    have hsub : A.member F (mapPoint F p b) ⊆
        (F.map f).left '' ((F.map g).left ⁻¹' {x.val}) := by
      apply (hg.mem_closed_set_iff (isClosed_fiberImage F f g x)).mp
      refine ⟨w, ?_, ?_⟩
      · unfold g
        rw [Set.mem_preimage, map_comp_apply, hw']
        exact congrArg Subtype.val hb
      · unfold f
        rw [map_comp_apply, hw, he]
    refine ⟨W, f, g, ⟨hs.isIrreducible, hsub⟩, fun T ht hst => ?_⟩
    have hgen := ht.1.isGenericPoint_genericPoint_closure
    obtain ⟨c, hc, hct⟩ := closure_minimal ht.2 (isClosed_fiberImage F f g x) hgen.mem
    have hx : (F.map q).left ((F.map v).left c) = x.val := by
      rw [← map_comp_apply]; exact hc
    let t : Point F B := ⟨(F.map v).left c, hq.isClosed_of_apply _ (by rw [hx]; exact x.property)⟩
    have hm : ht.1.genericPoint ∈ A.member F (mapPoint F p t) := by
      refine ⟨(F.map u).left c, ?_, ?_⟩
      · rw [Set.mem_preimage, Set.mem_singleton_iff, ← map_comp_apply, eq, map_comp_apply]
        rfl
      · rw [← map_comp_apply]; exact hct
    have le := A.ptDim_le _ _ hs hm
    have heq : ht.1.genericPoint = hs.isIrreducible.genericPoint := by
      by_contra hn
      have lt := ptDim_strict (F.obj Z).hom (hgen.specializes (subset_closure (hst hg.mem))) hn
      rw [ptDim_generic hg] at lt
      exact lt.not_ge le
    exact subset_closure.trans (hgen.def.ge.trans (by rw [heq, hg.def]))
  · rintro ⟨Y, f, g, hc⟩
    exact ⟨⟨Y, X, f, g⟩, x, mem_sigmaOrbit_self x, hc⟩

/-- The copy of `S` at the second coordinate `x` inside the distinguished product. -/
noncomputable def sliceAt (S : Set (F.obj Z).left) (x : Point F X) : Set (F.obj (Z ⨯ X)).left :=
  (F.map prod.fst).left ⁻¹' S ∩ (F.map prod.snd).left ⁻¹' {x.val}

lemma sliceAt_component_iff {B : Set (F.obj (Z ⨯ X)).left} :
    IsComponent (sliceAt S x) (B ∩ (F.map prod.snd).left ⁻¹' {x.val}) ↔
      IsComponent S ((F.map prod.fst).left '' (B ∩ (F.map prod.snd).left ⁻¹' {x.val})) := by
  obtain ⟨i, _, hi, hj, hk⟩ := exists_slice F Z x
  let p := (F.map (prod.fst : Z ⨯ X ⟶ Z)).left
  let A := B ∩ (F.map (prod.snd : Z ⨯ X ⟶ X)).left ⁻¹' {x.val}
  have eq : sliceAt S x = i '' S := by
    ext t
    exact ⟨fun h => ⟨p t, h.1, hk t h.2⟩, by rintro ⟨s, hs, rfl⟩; exact ⟨by
      rw [Set.mem_preimage, hi]; exact hs, hj s⟩⟩
  have inv (T : Set (F.obj Z).left) : p '' (i '' T) = T := by
    rw [Set.image_image]
    exact (show (fun z => p (i z)) = id from funext hi) ▸ Set.image_id T
  have back (T) (ht : T ⊆ A) : i '' (p '' T) = T := by
    rw [Set.image_image]
    refine Set.Subset.antisymm ?_ <|
      fun s hs => ⟨s, hs, hk s (ht hs).2⟩
    rintro _ ⟨s, hs, rfl⟩
    change i (p s) ∈ T
    rwa [show i (p s) = s from hk s (ht hs).2]
  rw [eq]
  constructor
  · intro h
    refine ⟨⟨by rw [← inv S]; exact h.1.1.image p p.continuous.continuousOn,
      (inv S).ge.trans (Set.image_mono h.1.2)⟩, fun T ht hst => ?_⟩
    have le := h.2 ⟨ht.1.image i i.continuous.continuousOn,
      (Set.image_mono ht.2).trans (back A Set.Subset.rfl).le⟩ (Set.image_mono hst)
    exact (inv T).ge.trans ((Set.image_mono le).trans (inv S).le)
  · intro h
    refine ⟨⟨h.1.1.image i i.continuous.continuousOn,
      (Set.image_mono h.1.2).trans (back A Set.Subset.rfl).le⟩, fun T ht hst => ?_⟩
    have le := h.2 ⟨ht.1.image p p.continuous.continuousOn, Set.image_mono ht.2⟩
      ((inv S).ge.trans (Set.image_mono hst))
    exact (back T ht.2).ge.trans (Set.image_mono le)

omit [IsAlgClosed K] [CharZero K] [HasTerminal C] [IsDistinguished F] in
lemma image_slice_range (k : Y ⟶ Z ⨯ X) (x : Point F X) :
    (F.map prod.fst).left '' (Set.range (F.map k).left ∩ (F.map prod.snd).left ⁻¹' {x.val}) =
      (F.map (k ≫ prod.fst)).left '' ((F.map (k ≫ prod.snd)).left ⁻¹' {x.val}) := by
  ext t
  constructor
  · rintro ⟨_, ⟨⟨u, rfl⟩, hu⟩, rfl⟩
    exact ⟨u, by rw [Set.mem_preimage, map_comp_apply]; exact hu, map_comp_apply ..⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨Set.mem_range_self u, by
      rw [Set.mem_preimage, ← map_comp_apply]; exact hu⟩, (map_comp_apply ..).symm⟩

/-- Lemma 5.4, (1) ↔ (2). The special slice characterization. -/
theorem isSigmaSpecial_iff_slice :
    IsSigmaSpecial F (sigmaOrbit F x) S ↔ ∃ B : Set (F.obj (Z ⨯ X)).left,
      IsSpecial F B ∧ IsComponent (sliceAt S x) (B ∩ (F.map prod.snd).left ⁻¹' {x.val}) := by
  rw [isSigmaSpecial_iff_start]
  constructor
  · rintro ⟨Y, f, g, hc⟩
    refine ⟨_, isSpecial_range F (prod.lift f g), ?_⟩
    rwa [sliceAt_component_iff, image_slice_range, prod.lift_fst, prod.lift_snd]
  · rintro ⟨_, ⟨Y, k, rfl⟩, hc⟩
    rw [sliceAt_component_iff, image_slice_range] at hc
    exact ⟨Y, k ≫ prod.fst, k ≫ prod.snd, hc⟩

theorem isSigmaSpecialPoint_iff (x : Point F X) (z : Point F Z) :
    IsSigmaSpecialPoint F x z ↔ z ∈ sigmaOrbit F x Z := by
  have eq : sliceAt {z.val} x = {(pairPoint z x).val} :=
    Set.ext fun t => ((exists_pair_point F z x).choose_spec t).symm
  rw [IsSigmaSpecialPoint, isSigmaSpecial_iff_slice, eq, mem_sigmaOrbit_iff_component]

/-- Lemma 5.6. For singletons the two notions coincide. -/
theorem isSigmaPointSpecial_singleton_iff (x : Point F X) (z : Point F Z) :
    IsSigmaPointSpecial F (sigmaOrbit F x Z) {z.val} ↔ IsSigmaSpecialPoint F x z := by
  rw [isSigmaSpecialPoint_iff]
  exact ⟨fun ⟨_, t, ht, he⟩ => (show t = z from Subtype.ext he) ▸ ht,
    fun hz => ⟨isWeaklySpecial_singleton z, z, hz, rfl⟩⟩

/-- The weaker hypothesis of Remark 5.9. Only one finite-fiber presentation
per weakly special subvariety is required. -/
def HasFinitePresentations (F : C ⥤ Over (Spec ↧K)) : Prop :=
  ∀ {Z : C} {S : Set (F.obj Z).left}, IsWeaklySpecial F S →
    ∃ (A : FiberFamily Z) (t : Point F A.parameter),
      HasFiniteFibers (F.map A.projection).left ∧ A.member F t = S

/-- Lemma 5.8. Weak finiteness supplies the required presentation by
applying the refined families to a weakly special subvariety itself. -/
theorem finitePresentations_of_weakFiniteness [WeakFiniteness F] :
    HasFinitePresentations F := by
  intro Z S hs
  have ho : IsWeaklyOptimal F S S :=
    ⟨hs.1, hs.1, Set.Subset.rfl, fun _ _ h h' => (h.2 h').elim⟩
  obtain ⟨n, A, ha, _, hh⟩ := WeakFiniteness.refined_families (F := F) hs.1
  obtain ⟨i, t, ht⟩ := hh S ho
  exact ⟨A i, t, ha i, ht.trans hs.closure_eq⟩

/-- Lemma 5.10 under the weaker hypothesis of Remark 5.9. -/
theorem IsSigmaPointSpecial.of_finitePresentations
    (h : IsSigmaPointSpecial F (sigmaOrbit F x Z) S) (hp : HasFinitePresentations F) :
    IsSigmaSpecial F (sigmaOrbit F x) S := by
  obtain ⟨hs, z, hz, hzs⟩ := h
  obtain ⟨A, t, ha, rfl⟩ := hp hs
  obtain ⟨y, hy, he⟩ := hzs
  let v : Point F A.source := ⟨y, ha.isClosed_of_apply _ (by rw [he]; exact z.property)⟩
  have hv := (mem_sigmaOrbit_mapPoint_iff x A.projection ha v).mp
    (show mapPoint F A.projection v ∈ sigmaOrbit F x Z by
      rwa [show mapPoint F A.projection v = z from Subtype.ext he])
  have ht := mapPoint_mem_sigmaOrbit hv A.index
  rw [show mapPoint F A.index v = t from Subtype.ext hy] at ht
  exact IsSigmaSpecial.of_image A.projection A.index ht hs.1.isIrreducible rfl

/-- Lemma 5.10. Under (A5), point-special implies Σ-special. -/
theorem IsSigmaPointSpecial.isSigmaSpecial [WeakFiniteness F]
    (h : IsSigmaPointSpecial F (sigmaOrbit F x Z) S) :
    IsSigmaSpecial F (sigmaOrbit F x) S :=
  h.of_finitePresentations finitePresentations_of_weakFiniteness

end DistinguishedCategories
