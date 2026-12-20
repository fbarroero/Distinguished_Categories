/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.ZilberPink.PositiveDimension
public import DistinguishedCategories.ZilberPink.OptimalDescent

/-!
# The transcendence degree one step of Theorem 10.7

Prove both transfer statements for extensions of transcendence degree at most one by
separating subvarieties that descend from those that do not.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  (L : Type u) [Field L] [Algebra K L]
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {V W : Set ((baseChange F L).obj X).left} {m d : ℕ}

/-- A subvariety defined over the original ground field. -/
def DefinedOver (V : Set ((baseChange F L).obj X).left) : Prop :=
  ∃ U, IsSubvariety U ∧ projection F L X ⁻¹' U = V

local instance extension_finite_type (X : C) :
    LocallyOfFiniteType ((baseChange F L).obj X).hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd (F.obj X).hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))))

local instance extension_noetherian (X : C) :
    AlgebraicGeometry.IsNoetherian ((baseChange F L).obj X).left := by
  let p := ((baseChange F L).obj X).hom
  have : QuasiCompact p := inferInstanceAs (QuasiCompact (pullback.snd (F.obj X).hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  exact @AlgebraicGeometry.IsNoetherian.mk _ (LocallyOfFiniteType.isLocallyNoetherian p)
    (QuasiCompact.compactSpace_of_compactSpace p)

/-- A subvariety which does not descend gains exactly one dimension on projection.
Its defect decreases by one. -/
lemma dimension_defect_of_not_defined (ht : Algebra.trdeg K L ≤ 1) (hv : IsSubvariety V)
    (hn : ¬ DefinedOver F L V) :
    dim (closure (projection F L X '' V)) = dim V + 1 ∧
      defect F (closure (projection F L X '' V)) = defect (baseChange F L) V - 1 := by
  let i := projection F L X
  have hu := hv.imageClosure i
  have hlt : V ⊂ i ⁻¹' closure (i '' V) := ⟨subset_extended_projection F L V,
    fun h => hn ⟨_, hu, Set.Subset.antisymm h (subset_extended_projection F L V)⟩⟩
  have lt := dim_strict ((baseChange F L).obj X).hom hv (hu.extend F L) hlt
  rw [dim_extend F L hu] at lt
  have hg := hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed
  have he : dim (closure (i '' V)) = dim V + 1 := by
    have le := ptDim_le_of_extension (F.obj X).hom ((baseChange F L).obj X).hom i
      pullback.condition (n := 1) (by simpa using ht) hv.isIrreducible.genericPoint
    rw [ptDim_generic (hg.image i.continuous), ptDim_generic hg, Nat.cast_one] at le
    omega
  refine ⟨he, ?_⟩
  unfold defect
  rw [specialClosure_projection F L hv, dim_extend F L (hu.specialClosure F).isSubvariety]
  change dim (specialClosure F (closure (i '' V))) - dim (closure (i '' V)) =
    dim (specialClosure F (closure (i '' V))) - dim V - 1
  omega

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F] in
/-- All subvarieties of `V` defined over the original field are contained
in a single proper closed subset if `V` itself does not descend. -/
lemma closed_subset_for_defined (hv : IsSubvariety V) (hn : ¬ DefinedOver F L V) :
    ∃ T, IsClosed T ∧ ¬ V ⊆ T ∧ ∀ W ⊆ V, DefinedOver F L W → W ⊆ T := by
  let i := projection F L X
  let U := (i '' Vᶜ)ᶜ
  have ho : IsOpenMap i := (pullback.fst (F.obj X).hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))).isOpenMap
  have hu : IsClosed U := (ho _ hv.isClosed.isOpen_compl).isClosed_compl
  refine ⟨i ⁻¹' U, hu.preimage i.continuous, fun h => ?_, ?_⟩
  · have hs : closure (i '' V) ⊆ U := closure_minimal (Set.image_subset_iff.mpr h) hu
    apply hn
    refine ⟨_, hv.imageClosure i, Set.Subset.antisymm ?_ (subset_extended_projection F L V)⟩
    intro x hx
    by_contra he
    exact hs hx ⟨x, he, rfl⟩
  · rintro _ hw ⟨A, _, rfl⟩ x hx ⟨y, hy, he⟩
    exact hy (hw (show i y ∈ A from he.symm ▸ (show i x ∈ A from hx)))

lemma exists_projected_optimal (ht : Algebra.trdeg K L ≤ 1)
    (hv : IsSubvariety V) (hn : ¬ DefinedOver F L V)
    (hw : W ∈ boundedOptimal (baseChange F L) V d) (hne : W ≠ V)
    (hnw : ¬ DefinedOver F L W) :
    ∃ U ∈ boundedOptimal F (closure (projection F L X '' V)) (d - 1),
      0 < dim U ∧ ¬ V ⊆ projection F L X ⁻¹' U ∧ W ⊆ projection F L X ⁻¹' U := by
  let i := projection F L X
  obtain ⟨_, hvd⟩ := dimension_defect_of_not_defined F L ht hv hn
  obtain ⟨he, hwd⟩ := dimension_defect_of_not_defined F L ht hw.1.subvariety hnw
  obtain ⟨U, hu, hwu, hd⟩ := exists_optimal (F := F) (hv.imageClosure i)
    (hw.1.subvariety.imageClosure i) (closure_mono (Set.image_mono hw.1.subset))
  have hle := hw.2
  have hlt := hw.1.lt V hv (Set.ssubset_iff_subset_ne.mpr ⟨hw.1.subset, hne⟩) Set.Subset.rfl
  change defect F (closure (i '' V)) = _ at hvd
  change defect F (closure (i '' W)) = _ at hwd
  refine ⟨U, ⟨hu, by omega⟩, ?_, ?_, Set.image_subset_iff.mp (subset_closure.trans hwu)⟩
  · have le := dim_mono (F.obj X).hom (hw.1.subvariety.imageClosure i) hu.subvariety hwu
    have : 0 ≤ dim W := Int.natCast_nonneg _
    change dim (closure (i '' W)) = _ at he
    omega
  · intro h
    have eq : U = closure (i '' V) := Set.Subset.antisymm hu.subset
      (closure_minimal (Set.image_subset_iff.mpr h) hu.subvariety.isClosed)
    rw [eq] at hd
    omega

variable {S : Set C}

/-- The inductive step for a subvariety that does not descend. -/
lemma finite_of_not_defined (ht : Algebra.trdeg K L ≤ 1) (ha : WeakFinitenessOn F S)
    (hx : X ∈ S) (hzp : ∀ Y ∈ S, ZP F Y (m + 1) (d - 1))
    (hind : ZP (baseChange F L) X m d)
    (hv : IsSubvariety V) (hm : dim V ≤ (m : ℤ) + 1) (hn : ¬ DefinedOver F L V) :
    (boundedOptimal (baseChange F L) V d).Finite := by
  let i := projection F L X
  have he := (dimension_defect_of_not_defined F L ht hv hn).1
  change dim (closure (i '' V)) = _ at he
  have hp := finite_positive_optimal ha hzp hx (hv.imageClosure i) (by omega)
  let A := {U ∈ boundedOptimal F (closure (i '' V)) (d - 1) |
    0 < dim U ∧ ¬ V ⊆ i ⁻¹' U}
  have hA : A.Finite := hp.subset fun _ hu => ⟨hu.1, hu.2.1⟩
  have hall := hA.biUnion fun U hu => hind.finite_on_proper_closed hv hm
    (hu.1.1.subvariety.isClosed.preimage i.continuous) hu.2.2
  obtain ⟨T, ht', hne, hT⟩ := closed_subset_for_defined F L hv hn
  have hdef := hind.finite_on_proper_closed hv hm ht' hne
  refine ((hdef.union hall).insert V).subset fun W hw => ?_
  by_cases he : W = V
  · exact Or.inl he
  refine Or.inr ?_
  by_cases hw' : DefinedOver F L W
  · exact Or.inl ⟨hw, hT W hw.1.subset hw'⟩
  obtain ⟨U, hu, hd, hnU, hwu⟩ := exists_projected_optimal F L ht hv hn hw he hw'
  exact Or.inr (Set.mem_biUnion (show U ∈ A from ⟨hu, hd, hnU⟩) ⟨hw, hwu⟩)

/-- Theorem 10.7(1) for extensions of transcendence degree at most one. -/
theorem zp_extension_one (ht : Algebra.trdeg K L ≤ 1) (ha : WeakFinitenessOn F S)
    (hx : X ∈ S) (hzp : ∀ Y ∈ S, ZP F Y m d) : ZP (baseChange F L) X m d := by
  induction m with
  | zero => exact zp_zero _ _ _
  | succ m ih =>
    intro V hv hm
    by_cases hn : DefinedOver F L V
    · obtain ⟨U, hu, rfl⟩ := hn
      rw [dim_extend F L hu] at hm
      exact ZP.finite_extend F L (hzp X hx) hu hm
    exact finite_of_not_defined F L ht ha hx
      (fun Y hy => (hzp Y hy).mono le_rfl (Nat.sub_le _ _))
      (ih fun Y hy => (hzp Y hy).mono (Nat.le_succ _) le_rfl) hv (by omega) hn

/-- Theorem 10.7(2) for extensions of transcendence degree at most one. -/
theorem finite_extension_one (ht : Algebra.trdeg K L ≤ 1) (ha : WeakFinitenessOn F S)
    (hx : X ∈ S) (hdim : ∀ Y ∈ S, ZP F Y (m - 1) d)
    (hdef : ∀ Y ∈ S, ZP F Y m (d - 1))
    (hv : IsSubvariety V) (hm : dim V ≤ m) (hn : ¬ DefinedOver F L V) :
    (boundedOptimal (baseChange F L) V d).Finite := by
  cases m with
  | zero => exact zp_zero (baseChange F L) X d V hv hm
  | succ m =>
    exact finite_of_not_defined F L ht ha hx hdef
      (zp_extension_one F L ht ha hx hdim) hv (by omega) hn

end DistinguishedCategories
