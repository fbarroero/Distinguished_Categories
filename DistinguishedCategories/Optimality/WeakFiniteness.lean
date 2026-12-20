/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Optimality.Optimal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.FieldTheory.FinTrdeg

/-!
# Weak finiteness and very distinguished categories (Section 9)

State (A5) using finite families of fiber images, refine their presentations and define very
distinguished categories by base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}

/-- A pair of distinguished morphisms with a common source, as in (A5). -/
structure FiberFamily (X : C) where
  source : C
  parameter : C
  projection : source ⟶ X
  index : source ⟶ parameter

/-- The image in the ambient variety of the fiber with parameter `z`. -/
noncomputable def FiberFamily.member (A : FiberFamily X) (z : Point F A.parameter) :
    Set (F.obj X).left :=
  (F.map A.projection).left '' ((F.map A.index).left ⁻¹' {z.val})

/-- (A5). For a fixed subvariety, finitely many families suffice for the weakly
special closures of all its weakly optimal subvarieties. -/
class WeakFiniteness : Prop where
  families {X : C} {V : Set (F.obj X).left} (hv : IsSubvariety V) :
    ∃ (n : ℕ) (A : Fin n → FiberFamily X),
      (∀ i, HasFiniteFibers (F.map (A i).projection).left) ∧
      ∀ W, IsWeaklyOptimal F W V → ∃ i, ∃ z : Point F (A i).parameter,
        IsComponent (weaklySpecialClosure F W) ((A i).member F z)

/-- Extend the realization functor by pullback along `Spec L ⟶ Spec K`. -/
noncomputable def baseChange (L : Type u) [Field L] [Algebra K L] : C ⥤ Over (Spec ↧L) :=
  F ⋙ Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- Definition 9.1. Weak finiteness after every algebraically closed extension
of finite transcendence degree, in the same universe as the ground field. -/
class IsVeryDistinguished [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C]
    [IsDistinguished F] : Prop where
  weakFiniteness (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] [FinTrdeg K L] :
    WeakFiniteness (baseChange F L)

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- A single factorization in (A4) works simultaneously for every parameter
and every component of a family. -/
lemma FiberFamily.refine_surjective (A : FiberFamily X)
    (hf : HasFiniteFibers (F.map A.projection).left) :
    ∃ B : FiberFamily X, HasFiniteFibers (F.map B.projection).left ∧
      Surjective (F.map B.index).left ∧
      HasIrreducibleFibersOfConstantDimension (F.map B.index).left ∧
      ∀ (z : Point F A.parameter) (S : Set (F.obj X).left), IsComponent S (A.member F z) →
        ∃ t : Point F B.parameter, B.member F t = S := by
  obtain ⟨W, T, p, q, r, comm, hp, hs, hr, hqsurj, hq⟩ :=
    IsDistinguished.factorization (F := F) A.index
  let B : FiberFamily X := ⟨W, T, p ≫ A.projection, q⟩
  refine ⟨B, ?_, hqsurj, hq, fun z S hc => ?_⟩
  · change HasFiniteFibers (F.map (p ≫ A.projection)).left
    rw [F.map_comp, Over.comp_left]
    exact hf.comp (F.map p).left.finite_preimage_singleton
  have hv := hc.isSubvariety (isClosed_fiberImage F A.projection A.index z)
  have hg := hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed
  obtain ⟨y, hy, he⟩ := hc.1.2 hg.mem
  obtain ⟨w, rfl⟩ := (F.map p).left.surjective y
  have eq (a : (F.obj W).left) :
      (F.map r).left ((F.map q).left a) = (F.map A.index).left ((F.map p).left a) := by
    rw [← map_comp_apply, ← map_comp_apply, comm]
  have hw : (F.map r).left ((F.map q).left w) = z.val := (eq w).trans hy
  let t : Point F T := ⟨(F.map q).left w, hr.isClosed_of_apply _ (hw.symm ▸
    (show IsClosed {z.val} from z.property))⟩
  have hsub : S ⊆ B.member F t :=
    (hg.mem_closed_set_iff (isClosed_fiberImage F (p ≫ A.projection) q t)).mp
      ⟨w, rfl, (map_comp_apply ..).trans he⟩
  refine ⟨t, Set.Subset.antisymm (hc.2 ⟨?_, ?_⟩ hsub) hsub⟩
  · obtain ⟨d, hd⟩ := hq
    have hi : IsIrreducible ((F.map q).left ⁻¹' {t.val}) :=
      isIrreducible_iff_irreducibleSpace.mpr
        (((F.map q).left.fiberHomeo t.val).irreducibleSpace_iff.mp (hd t.val).1)
    exact hi.image _ (F.map B.projection).left.continuous.continuousOn
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨(F.map p).left a, (eq a).symm.trans ((congrArg (F.map r).left ha).trans hw),
      (map_comp_apply ..).symm⟩

lemma FiberFamily.refine (A : FiberFamily X) (hf : HasFiniteFibers (F.map A.projection).left) :
    ∃ B : FiberFamily X, HasFiniteFibers (F.map B.projection).left ∧
      HasIrreducibleFibersOfConstantDimension (F.map B.index).left ∧
      ∀ (z : Point F A.parameter) (S : Set (F.obj X).left), IsComponent S (A.member F z) →
        ∃ t : Point F B.parameter, B.member F t = S := by
  obtain ⟨B, hb, _, hd, he⟩ := A.refine_surjective F hf
  exact ⟨B, hb, hd, he⟩

/-- Lemma 7.12 of the second paper. The parameter maps can be taken surjective.
Under (A5) the families can be chosen with irreducible fibers of constant
dimension. Each weakly special closure is then an entire member. -/
theorem WeakFiniteness.surjective_families [WeakFiniteness F] {V : Set (F.obj X).left}
    (hv : IsSubvariety V) :
    ∃ (n : ℕ) (B : Fin n → FiberFamily X),
      (∀ i, HasFiniteFibers (F.map (B i).projection).left) ∧
      (∀ i, Surjective (F.map (B i).index).left) ∧
      (∀ i, HasIrreducibleFibersOfConstantDimension (F.map (B i).index).left) ∧
      ∀ W, IsWeaklyOptimal F W V → ∃ i, ∃ z : Point F (B i).parameter,
        (B i).member F z = weaklySpecialClosure F W := by
  obtain ⟨n, A, ha, hc⟩ := WeakFiniteness.families (F := F) hv
  choose B hb hs hd he using fun i => (A i).refine_surjective F (ha i)
  refine ⟨n, B, hb, hs, hd, fun W hw => ?_⟩
  obtain ⟨i, z, hz⟩ := hc W hw
  exact ⟨i, he i z _ hz⟩

theorem WeakFiniteness.refined_families [WeakFiniteness F] {V : Set (F.obj X).left}
    (hv : IsSubvariety V) :
    ∃ (n : ℕ) (B : Fin n → FiberFamily X),
      (∀ i, HasFiniteFibers (F.map (B i).projection).left) ∧
      (∀ i, HasIrreducibleFibersOfConstantDimension (F.map (B i).index).left) ∧
      ∀ W, IsWeaklyOptimal F W V → ∃ i, ∃ z : Point F (B i).parameter,
        (B i).member F z = weaklySpecialClosure F W := by
  obtain ⟨n, B, hb, _, hd, he⟩ := WeakFiniteness.surjective_families (F := F) hv
  exact ⟨n, B, hb, hd, he⟩

end DistinguishedCategories
