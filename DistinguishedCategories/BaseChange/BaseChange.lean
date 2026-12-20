/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange.Descent

/-!
# Subvarieties and special subvarieties after extending the ground field

Prove that subvarieties stay irreducible after field extension and identify the special
subvarieties over the larger field.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open CategoryTheory.Limits

variable {L : Type u} [Field L]

lemma range_of_cartesian {P A B S : Scheme.{u}} {a : P ⟶ A} {b : P ⟶ B}
    {f : A ⟶ S} {g : B ⟶ S} (h : IsPullback a b f g) :
    Set.range b = g ⁻¹' Set.range f := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback h Set.univ

lemma baseChange_range (p : X ⟶ Spec ↧K) (e : Spec ↧L ⟶ Spec ↧K)
    {A : Scheme.{u}} (q : A ⟶ Spec ↧K) (f : A ⟶ X) (h : f ≫ p = q) :
    Set.range (pullback.lift (pullback.fst q e ≫ f) (pullback.snd q e)
      (by rw [Category.assoc, h, pullback.condition])) =
      pullback.fst p e ⁻¹' Set.range f := by
  apply range_of_cartesian (a := pullback.fst q e)
  apply IsPullback.flip
  refine IsPullback.of_right ?_ (pullback.lift_fst ..)
    (IsPullback.of_hasPullback p e).flip
  rw [pullback.lift_snd, h]
  exact (IsPullback.of_hasPullback q e).flip

lemma extension_surjective (p : X ⟶ Spec ↧K) (e : Spec ↧L ⟶ Spec ↧K) :
    Function.Surjective (pullback.fst p e) := by
  rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
  exact Set.eq_univ_of_forall fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩

/-- A rational point has just one point above it after extension of the ground field. -/
lemma unique_over_closed [IsAlgClosed K] (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (e : Spec ↧L ⟶ Spec ↧K) (x : X) (hx : IsClosed {x}) :
    (pullback.fst p e ⁻¹' {x}).Subsingleton := by
  let i := pointOfClosedPoint p x hx
  have he : Set.range i = {x} := by
    ext y
    simp [i, pointOfClosedPoint_apply, eq_comm]
  rw [← he, ← baseChange_range p e _ i (pointOfClosedPoint_comp p x hx)]
  have : Subsingleton ↥(pullback (𝟙 (Spec ↧K)) e : Scheme.{u}) :=
    (pullback.snd (𝟙 (Spec ↧K)) e).homeomorph.injective.subsingleton
  exact Set.subsingleton_range _

lemma extension_irreducible [IsAlgClosed K] (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (e : Spec ↧L ⟶ Spec ↧K) {V : Set X} (hv : IsSubvariety V) :
    IsIrreducible (pullback.fst p e ⁻¹' V) := by
  let i := pullback.fst p e
  have := LocallyOfFiniteType.jacobsonSpace p
  have ho : IsOpenMap i := i.isOpenMap
  refine ⟨hv.isIrreducible.nonempty.preimage (extension_surjective p e), ?_⟩
  rintro U D hu hd ⟨u, hV, hu'⟩ ⟨v, hV', hd'⟩
  have hn := hv.isIrreducible.isPreirreducible _ _ (ho U hu) (ho D hd)
    ⟨i u, hV, u, hu', rfl⟩ ⟨i v, hV', v, hd', rfl⟩
  obtain ⟨x, ⟨hx, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩, hc⟩ :=
    nonempty_inter_closedPoints hn
      (hv.isClosed.isLocallyClosed.inter ((ho U hu).inter (ho D hd)).isLocallyClosed)
  have he : a = b := unique_over_closed p e x hc ea eb
  exact ⟨a, show i a ∈ V from ea.symm ▸ hx, ha, he.symm ▸ hb⟩

universe v w

variable {C : Type w} [Category.{v} C] (F : C ⥤ Over (Spec ↧K))
    (L : Type u) [Field L] [Algebra K L]

/-- The projection from the extended variety to its original realization. -/
noncomputable def projection (X : C) : ((baseChange F L).obj X).left ⟶ (F.obj X).left :=
  pullback.fst (F.obj X).hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))

lemma projection_surjective (X : C) : Function.Surjective (projection F L X) :=
  extension_surjective (F.obj X).hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))

lemma isSpecial_baseChange_iff {X : C} {S : Set ((baseChange F L).obj X).left} :
    IsSpecial (baseChange F L) S ↔
      ∃ V : Set (F.obj X).left, IsSpecial F V ∧ projection F L X ⁻¹' V = S := by
  have eq {A : C} (f : A ⟶ X) :
      Set.range ((baseChange F L).map f).left = projection F L X ⁻¹' Set.range (F.map f).left :=
    baseChange_range (F.obj X).hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (F.obj A).hom (F.map f).left (Over.w _)
  constructor
  · rintro ⟨A, f, rfl⟩
    exact ⟨_, isSpecial_range F f, (eq f).symm⟩
  · rintro ⟨_, ⟨A, f, rfl⟩, rfl⟩
    exact ⟨A, f, eq f⟩

end DistinguishedCategories
