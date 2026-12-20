/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.SubvarietySmooth

/-!
# Finiteness of optimal subvarieties (Definition 10.1)

Define the bounded finiteness assertion and prove basic cases using the characterization of
optimal subvarieties as components of intersections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}

/-- The subvarieties optimal in `V` with defect at most `d`. -/
def boundedOptimal (V : Set (F.obj X).left) (d : ℕ) : Set (Set (F.obj X).left) :=
  {W | IsOptimal F W V ∧ defect F W ≤ d}

/-- Definition 10.1. Zilber–Pink for ambient variety `X`, dimension at most `m`
and defect at most `d`. -/
def ZP (X : C) (m d : ℕ) : Prop :=
  ∀ V : Set (F.obj X).left, IsSubvariety V → dim V ≤ m → (boundedOptimal F V d).Finite

variable {F} {V W : Set (F.obj X).left} {m d : ℕ}

lemma ZP.mono {m' d' : ℕ} (h : ZP F X m d) (hm : m' ≤ m) (hd : d' ≤ d) :
    ZP F X m' d' := by
  intro V hv hV
  exact (h V hv (hV.trans (by exact_mod_cast hm))).subset
    fun _ hw => ⟨hw.1, hw.2.trans (by exact_mod_cast hd)⟩

lemma OptimalFor.restrict {A : Scheme} {δ : Set A → ℤ} {S T U : Set A}
    (h : OptimalFor δ S T) (hu : IsSubvariety U) (hsu : S ⊆ U) (hut : U ⊆ T) :
    OptimalFor δ S U :=
  ⟨h.subvariety, hu, hsu, fun Z hz hsz hzu => h.lt Z hz hsz (hzu.trans hut)⟩

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

lemma IsOptimal.component (h : IsOptimal F W V) :
    IsComponent W (V ∩ specialClosure F W) := by
  refine ⟨⟨h.subvariety.isIrreducible, Set.subset_inter h.subset
    (subset_specialClosure F W)⟩, fun T ht hwt => ?_⟩
  let U := closure T
  have hu : IsSubvariety U := ⟨isClosed_closure, ht.1.closure⟩
  have huv : U ⊆ V := closure_minimal (ht.2.trans Set.inter_subset_left) h.ambient.isClosed
  have hus : U ⊆ specialClosure F W := closure_minimal (ht.2.trans Set.inter_subset_right)
    (h.subvariety.specialClosure F).isSubvariety.isClosed
  have hwu : W ⊆ U := hwt.trans subset_closure
  by_contra hn
  have lt := h.lt U hu ⟨hwu, fun h' => hn (Set.Subset.trans subset_closure h')⟩ huv
  have he : specialClosure F U = specialClosure F W :=
    Set.Subset.antisymm ((h.subvariety.specialClosure F).closure_subset hus)
      (specialClosure_mono F hwu)
  unfold defect at lt
  rw [he] at lt
  exact (not_lt_of_ge (sub_le_sub le_rfl (dim_mono (F.obj X).hom h.subvariety hu hwu))) lt

/-- Finiteness of the possible special closures suffices for finiteness of the
optimal subvarieties, by taking components of intersections. -/
theorem finite_of_finite_specialClosures (hv : IsSubvariety V)
    (h : (specialClosure F '' boundedOptimal F V d).Finite) :
    (boundedOptimal F V d).Finite := by
  refine (h.biUnion (fun S hs => finite_components
    (hv.isClosed.inter (show IsClosed S from ?_)))).subset ?_
  · obtain ⟨W, hw, rfl⟩ := hs
    exact (hw.1.subvariety.specialClosure F).isSubvariety.isClosed
  · intro W hw
    exact Set.mem_biUnion (Set.mem_image_of_mem _ hw) hw.1.component

theorem zp_of_finite_special (h : {S : Set (F.obj X).left | IsSpecial F S}.Finite) :
    ZP F X m d := by
  intro V hv _
  apply finite_of_finite_specialClosures hv
  exact h.subset (Set.image_subset_iff.mpr fun _ hw => hw.1.subvariety.specialClosure F)

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F] in
theorem zp_zero (F : C ⥤ Over (Spec ↧K)) (X : C) [LocallyOfFiniteType (F.obj X).hom] (d : ℕ) :
    ZP F X 0 d := by
  intro V hv he
  refine (Set.finite_singleton V).subset fun W hw => ?_
  apply Set.Subset.antisymm hw.1.subset
  by_contra hn
  have hlt := dim_strict (F.obj X).hom hw.1.subvariety hv ⟨hw.1.subset, hn⟩
  have : 0 ≤ dim W := Int.natCast_nonneg _
  omega

end DistinguishedCategories
