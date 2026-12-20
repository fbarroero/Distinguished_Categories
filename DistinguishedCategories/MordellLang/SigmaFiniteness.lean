/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.MordellLang.SigmaLift
public import DistinguishedCategories.ZilberPink.PositiveDimension
public import DistinguishedCategories.MordellLang.MordellLangTransfer

/-!
# Finiteness of Σ-optimal subvarieties (Theorems 7.9 and 7.10)

For each family in (A5), weak Mordell–Lang confines the relevant parameters to a proper
closed subset unless the image is weakly special. Use smoothness and weak optimality to
handle that case and induct on the dimension of the ambient subvariety.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {x : Point F X} {V W : Set (F.obj Z).left} {m : ℕ}

lemma finite_sigmaOptimal_in_closed (hv : IsSubvariety V)
    (ih : ∀ U : Set (F.obj Z).left, IsSubvariety U → dim U < dim V →
      {T | IsSigmaOptimal F x T U}.Finite)
    {D} (hc : IsClosed D) (hne : ¬ V ⊆ D) :
    {W | IsSigmaOptimal F x W V ∧ W ⊆ D}.Finite := by
  obtain ⟨C, hC, hcl, he⟩ := finite_subvariety_cover (hv.isClosed.inter hc)
  have hall := hC.biUnion fun U hu => ih U (hcl U hu).1
    (dim_strict (F.obj Z).hom (hcl U hu).1 hv ⟨(hcl U hu).2.trans Set.inter_subset_left,
      fun h => hne (h.trans ((hcl U hu).2.trans Set.inter_subset_right))⟩)
  refine hall.subset fun T ⟨ht, htd⟩ => ?_
  obtain ⟨U, hu, htu⟩ := he T ht.1.subvariety (Set.subset_inter ht.1.subset htd)
  exact Set.mem_biUnion hu
    ⟨ht.1.restrict (hcl U hu).1 htu ((hcl U hu).2.trans Set.inter_subset_left), ht.2⟩

lemma IsSigmaOptimal.not_weaklySpecial_image (h : IsSigmaOptimal F x W V) (hne : W ≠ V)
    (f : Z ⟶ Y) (hs : HasSmoothRestriction (F.map f).left V W)
    (y : Point F Y) (hc : IsComponent (weaklySpecialClosure F W) ((F.map f).left ⁻¹' {y.val})) :
    ¬ IsWeaklySpecial F (closure ((F.map f).left '' V)) := by
  intro hi
  have ho := (h.1.imageClosure f hs hc Set.Subset.rfl).2
  have hlt : closure ((F.map f).left '' W) ⊂ closure ((F.map f).left '' V) := by
    refine ⟨ho.subset, fun he => hne (Set.Subset.antisymm h.1.subset ?_)⟩
    have le : V ⊆ (F.map f).left ⁻¹' {y.val} := by
      apply Set.image_subset_iff.mp
      exact subset_closure.trans (he.trans (closure_minimal (Set.image_subset_iff.mpr
        ((subset_weaklySpecialClosure F W).trans hc.1.2)) y.property))
    exact (h.1.fiber_component f y hc).2 ⟨h.1.ambient.isIrreducible,
      Set.subset_inter Set.Subset.rfl le⟩ h.1.subset
  have lt := ho.lt _ hi.1 hlt Set.Subset.rfl
  have le := weakDefect_nonneg F ho.subvariety
  exact lt.not_ge ((show weakDefect F _ = 0 by
    rw [weakDefect, hi.closure_eq, sub_self]).le.trans le)

/-- One parameter map. Outside the exceptional locus for smoothness,
proper Σ-optimal subvarieties project to orbit points in a non-weakly-special image. -/
lemma finite_sigmaOptimal_fiber (hml : WML F x Y m) (hv : IsSubvariety V) (hm : dim V ≤ m)
    (ih : ∀ U : Set (F.obj Z).left, IsSubvariety U → dim U < dim V →
      {T | IsSigmaOptimal F x T U}.Finite)
    (f : Z ⟶ Y) :
    {W | IsSigmaOptimal F x W V ∧ ∃ y : Point F Y,
      IsComponent (weaklySpecialClosure F W) ((F.map f).left ⁻¹' {y.val})}.Finite := by
  let g := (F.map f).left
  let B := closure (g '' V)
  have hb := hv.imageClosure g
  have hg := hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed
  have le : dim B ≤ m := by
    have h := ptDim_image_le (F.obj Y).hom g hv.isIrreducible.genericPoint
    rw [ptDim_generic hg, ptDim_generic (hg.image g.continuous)] at h
    exact h.trans hm
  obtain ⟨U, hu, hx, hr⟩ := hv.exists_smooth_restriction (F.obj Y).hom g
  have bad := finite_sigmaOptimal_in_closed hv ih hu.isClosed_compl (fun h => h hg.mem hx)
  let D := closure (orbitLocus F x B)
  have good : {W | IsSigmaOptimal F x W V ∧ W ⊆ g ⁻¹' D ∧ ¬ IsWeaklySpecial F B}.Finite := by
    by_cases h : IsWeaklySpecial F B
    · simp [h]
    have hn : ¬ V ⊆ g ⁻¹' D := fun he =>
      h (hml B hb le (closure_minimal (Set.image_subset_iff.mpr he) isClosed_closure))
    exact (finite_sigmaOptimal_in_closed hv ih (isClosed_closure.preimage g.continuous) hn).subset
      fun _ hw => ⟨hw.1, hw.2.1⟩
  refine ((bad.union good).insert V).subset ?_
  rintro W ⟨hw, y, hc⟩
  by_cases h : W = V
  · exact Or.inl h
  refine Or.inr ?_
  by_cases hwu : (W ∩ U).Nonempty
  · refine Or.inr ⟨hw, ?_, hw.not_weaklySpecial_image h f (hr W hw.1.subset hwu) y hc⟩
    intro w hwm
    have he : g w = y.val := hc.1.2 (subset_weaklySpecialClosure F W hwm)
    exact subset_closure ⟨subset_closure ⟨w, hw.1.subset hwm, rfl⟩, y, hw.parameter f y hc, he.symm⟩
  exact Or.inl ⟨hw, fun w hw' hu' => hwu ⟨w, hw', hu'⟩⟩

lemma FiberFamily.finite_sigmaOptimal (A : FiberFamily Z)
    (hf : HasFiniteFibers (F.map A.projection).left) (hml : WML F x A.parameter m)
    (hv : IsSubvariety V) (hm : dim V ≤ m)
    (ih : ∀ U : Set (F.obj A.source).left, IsSubvariety U → dim U < dim V →
      {T | IsSigmaOptimal F x T U}.Finite) :
    {W | IsSigmaOptimal F x W V ∧ ∃ z : Point F A.parameter,
      IsComponent (weaklySpecialClosure F W) (A.member F z)}.Finite := by
  let f := (F.map A.projection).left
  let g := (F.map A.index).left
  obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover (hv.isClosed.preimage f.continuous)
  have hall : (⋃ U ∈ C, {T | IsSigmaOptimal F x T U ∧ ∃ z : Point F A.parameter,
      IsComponent (weaklySpecialClosure F T) (g ⁻¹' {z.val})}).Finite := by
    refine hc.biUnion fun U hu => ?_
    obtain ⟨hU, huv⟩ := hcl U hu
    have le := dim_mono (F.obj Z).hom (hU.imageClosure f) hv
      (closure_minimal (Set.image_subset_iff.mpr huv) hv.isClosed)
    have le' := (hf.dim_imageClosure (F.obj Z).hom hU).ge.trans le
    exact finite_sigmaOptimal_fiber hml hU (le'.trans hm)
      (fun S hs hlt => ih S hs (hlt.trans_le le')) A.index
  refine (hall.image (fun T => closure (f '' T))).subset ?_
  rintro W ⟨hw, z, hz⟩
  obtain ⟨T, ht, eq, ht'⟩ := A.lift_component hf z hw.1.subvariety hz
  have htv : T ⊆ f ⁻¹' V :=
    Set.image_subset_iff.mp (Set.Subset.trans subset_closure (eq.le.trans hw.1.subset))
  obtain ⟨U, hu, htu⟩ := he T ht htv
  obtain ⟨hU, huv⟩ := hcl U hu
  have ho := IsSigmaOptimal.of_imageClosure (x := x) A.projection hf hU ht htu huv (by rwa [eq])
  exact ⟨T, Set.mem_biUnion hu ⟨ho, z, ht'⟩, eq⟩

/-- Theorem 7.9, with the family condition restricted to the given class. -/
theorem finite_sigmaOptimal {S : Set C} (ha : WeakFinitenessOn F S)
    (hml : ∀ Y ∈ S, WML F x Y m) (hz : Z ∈ S) (hv : IsSubvariety V) (hm : dim V ≤ m) :
    {W | IsSigmaOptimal F x W V}.Finite := by
  suffices aux : ∀ n : ℕ, ∀ Y ∈ S, ∀ U : Set (F.obj Y).left, IsSubvariety U →
      dim U ≤ m → dim U < n → {T | IsSigmaOptimal F x T U}.Finite from
    aux (m + 1) Z hz V hv hm (by omega)
  intro n
  induction n with
  | zero =>
    intro Y _ U _ _ h
    have : 0 ≤ dim U := Int.natCast_nonneg _
    omega
  | succ n ih =>
    intro Y hy U hu hd hn
    obtain ⟨k, A, hA, he⟩ := ha Y hy U hu
    have hall := Set.finite_iUnion fun i => (A i).finite_sigmaOptimal (hA i).2.2
      (hml _ (hA i).2.1) hu hd (fun T ht lt => ih _ (hA i).1 T ht (lt.le.trans hd) (by omega))
    refine hall.subset fun T ht => ?_
    obtain ⟨i, z, hz⟩ := he T ht.1
    exact Set.mem_iUnion.mpr ⟨i, ht, z, hz⟩

/-- The finite cover in Theorem 7.10 for a single ambient subvariety. -/
def HasSigmaSpecialCover (x : Point F X) (V : Set (F.obj Z).left) : Prop :=
    ∃ D : Set (Set (F.obj Z).left), D.Finite ∧
      (∀ U ∈ D, IsSigmaSpecial F (sigmaOrbit F x) U ∧ ¬ V ⊆ U) ∧
      ∀ W, IsSigmaOptimal F x W V → W ≠ V → ∃ U ∈ D, W ⊆ U

lemma sigmaSpecial_cover_of_finite (hv : IsSubvariety V)
    (hf' : {W | IsSigmaOptimal F x W V}.Finite) : HasSigmaSpecialCover x V := by
  let A := {W | IsSigmaOptimal F x W V ∧ W ≠ V}
  have hf : A.Finite := hf'.subset fun _ h => h.1
  refine ⟨_, hf.image (weaklySpecialClosure F), ?_, fun W hw hn =>
    ⟨_, Set.mem_image_of_mem _ (show W ∈ A from ⟨hw, hn⟩), subset_weaklySpecialClosure F W⟩⟩
  rintro _ ⟨W, ⟨hw, hn⟩, rfl⟩
  refine ⟨hw.2, fun he => ?_⟩
  have hlt : W ⊂ V := Set.ssubset_iff_subset_ne.mpr ⟨hw.1.subset, hn⟩
  have lt := hw.1.lt V hv hlt Set.Subset.rfl
  have le := dim_mono (F.obj Z).hom (hv.weaklySpecialClosure F).1 hw.2.isWeaklySpecial.1
    (hw.2.isWeaklySpecial.closure_subset he)
  have hd' := dim_strict (F.obj Z).hom hw.1.subvariety hv hlt
  unfold weakDefect at lt
  omega

/-- Theorem 7.10. The weakly special closures provide a finite cover of all
proper Σ-optimal subvarieties, with no member containing the ambient variety. -/
theorem finite_sigmaSpecial_cover {S : Set C} (ha : WeakFinitenessOn F S)
    (hml : ∀ Y ∈ S, WML F x Y m) (hz : Z ∈ S) (hv : IsSubvariety V) (hm : dim V ≤ m) :
    HasSigmaSpecialCover x V :=
  sigmaSpecial_cover_of_finite hv (finite_sigmaOptimal ha hml hz hv hm)

/-- Equivalence of the two finiteness statements at a fixed dimension bound.
The reverse implication uses the cover on smaller closed subvarieties as well. -/
theorem finite_sigmaOptimal_iff_cover :
    (∀ V : Set (F.obj Z).left, IsSubvariety V → dim V ≤ m → {W | IsSigmaOptimal F x W V}.Finite) ↔
    ∀ V : Set (F.obj Z).left, IsSubvariety V → dim V ≤ m → HasSigmaSpecialCover x V := by
  refine ⟨fun h V hv hm => sigmaSpecial_cover_of_finite hv (h V hv hm), fun h V hv hm => ?_⟩
  suffices aux : ∀ n : ℕ, ∀ T : Set (F.obj Z).left, IsSubvariety T → dim T ≤ m →
      dim T < n → {W | IsSigmaOptimal F x W T}.Finite from aux (m + 1) V hv hm (by omega)
  intro n
  induction n with
  | zero =>
    intro T _ _ hlt
    have : 0 ≤ dim T := Int.natCast_nonneg _
    omega
  | succ n ih =>
    intro T ht hd hn
    obtain ⟨D, hf, hc, he⟩ := h _ ht hd
    have hall := hf.biUnion fun U hu => finite_sigmaOptimal_in_closed (x := x) ht
      (fun B hb hlt => ih B hb (hlt.le.trans hd) (by omega))
      (hc U hu).1.isWeaklySpecial.1.isClosed (hc U hu).2
    refine (hall.insert T).subset fun W hw => ?_
    by_cases hn : W = (T : Set (F.obj Z).left)
    · exact Or.inl hn
    obtain ⟨U, hu, hwu⟩ := he W hw hn
    exact Or.inr (Set.mem_biUnion hu ⟨hw, hwu⟩)

/-- Corollary 7.11. Weak Mordell–Lang across the class implies the strong
statement for each of its members. -/
theorem sml_of_wml {S : Set C} (ha : WeakFinitenessOn F S)
    (hml : ∀ Y ∈ S, WML F x Y m) (hz : Z ∈ S) : SML F x Z m :=
  fun _ hv hm => (finite_sigmaOptimal ha hml hz hv hm).subset fun _ h =>
    sigmaOptimal_of_maximal_sigmaSpecial hv h

theorem wml_iff_sml_univ [WeakFiniteness F] :
    (∀ Y, WML F x Y m) ↔ ∀ Y, SML F x Y m :=
  ⟨fun h Y => sml_of_wml (weakFinitenessOn_univ F) (fun Z _ => h Z) (Set.mem_univ Y),
    fun h Y => (h Y).wml⟩

/-- Apply Theorem 7.9 to a single object satisfying strong Mordell–Lang
in every dimension. Lemmas 7.12 and 7.13 supply a suitable class. -/
theorem SML.finite_sigmaOptimal [WeakFiniteness F] (h : ∀ n, SML F x Z n)
    (hv : IsSubvariety V) : {W | IsSigmaOptimal F x W V}.Finite := by
  let S := {Y | ∀ n, SML F x Y n}
  have ha : WeakFinitenessOn F S := by
    intro Y hy T ht
    obtain ⟨n, A, hf, hs, hd, he⟩ := WeakFiniteness.surjective_families (F := F) ht
    refine ⟨n, A, fun i => ?_, fun W hw => ?_⟩
    · have := hs i
      have hh := SML.family (x := x) hy (A i) (hf i)
      exact ⟨hh.1, hh.2, hf i⟩
    · obtain ⟨i, t, ht'⟩ := he W hw
      refine ⟨i, t, ?_⟩
      rw [ht']
      exact ⟨⟨(hw.subvariety.weaklySpecialClosure F).1.isIrreducible, Set.Subset.rfl⟩,
        fun _ h' _ => h'.2⟩
  exact DistinguishedCategories.finite_sigmaOptimal (x := x) (m := (dim V).toNat) ha
    (fun Y hy => (hy _).wml) h hv (by omega)

end DistinguishedCategories
