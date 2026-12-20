/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange.FiberExtension
public import toMathlib.ClosedFibers.Chevalley

/-!
# Checking irreducibility of fibers on closed points

Use Chevalley's theorem to detect reducible fibers at closed points. Apply this criterion to
products with a finite type parameter scheme.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

export AlgebraicGeometry (constructible_has_closed preirreducible_of_closed_fibers)

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open Topology TopologicalSpace CategoryTheory.Limits

variable [IsAlgClosed K] {T : Scheme.{u}} (p : X ⟶ Spec ↧K) (q : T ⟶ Spec ↧K)
    [LocallyOfFiniteType q]

/-- Over a closed parameter, every point in the slice comes from the rational
section. This also applies to nonclosed points of the original variety. -/
lemma rational_slice (t : T) (ht : IsClosed {t}) :
    ∃ i : X ⟶ pullback p q, i ≫ pullback.fst _ _ = 𝟙 X ∧
      (∀ x, pullback.snd p q (i x) = t) ∧
      ∀ a, pullback.snd p q a = t → i (pullback.fst p q a) = a := by
  let r := pointOfClosedPoint q t ht
  have hr : r ≫ q = 𝟙 _ := pointOfClosedPoint_comp ..
  let i := pullback.lift (𝟙 X) (p ≫ r) (show 𝟙 X ≫ p = _ ≫ q by simp [hr])
  have hi : i ≫ pullback.fst p q = 𝟙 _ := pullback.lift_fst ..
  have hj : i ≫ pullback.snd p q = p ≫ r := pullback.lift_snd ..
  refine ⟨i, hi, fun x => ?_, fun a ha => ?_⟩
  · rw [← Scheme.Hom.comp_apply, hj, Scheme.Hom.comp_apply]
    exact pointOfClosedPoint_apply ..
  · have hs : IsPullback i p (pullback.snd p q) r :=
      IsPullback.of_right (by rw [hi, hr]; exact .id_horiz _) hj (.of_hasPullback p q)
    obtain ⟨x, rfl, _⟩ := Scheme.exists_preimage_of_isPullback hs a
      (IsLocalRing.closedPoint K) (ha.trans (pointOfClosedPoint_apply _ _ _ _).symm)
    apply congrArg i
    rw [← Scheme.Hom.comp_apply, hi]
    rfl

lemma fiber_over_finite_base (r : Y ⟶ Spec ↧K) [LocallyOfFiniteType r]
    [LocallyOfFiniteType p] [CompactSpace X] [CompactSpace Y] [CompactSpace T]
    (f : X ⟶ Y) (g : pullback p q ⟶ pullback r q)
    (hf : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f)
    (hg : g ≫ pullback.snd _ _ = pullback.snd _ _)
    (h : ∀ y, IsPreirreducible (f ⁻¹' {y})) (b : ↥(pullback r q : Scheme.{u})) :
    IsPreirreducible (g ⁻¹' {b}) := by
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := LocallyOfFiniteType.jacobsonSpace q
  have hnoeth {A : Scheme.{u}} (a : A ⟶ Spec ↧K)
      [LocallyOfFiniteType a] [CompactSpace A] :
      AlgebraicGeometry.IsNoetherian (pullback a q) := by
    have : QuasiCompact a := inferInstance
    exact @AlgebraicGeometry.IsNoetherian.mk _
      (LocallyOfFiniteType.isLocallyNoetherian (pullback.snd a q ≫ q))
      (QuasiCompact.compactSpace_of_compactSpace (pullback.snd a q))
  have := hnoeth p
  have := hnoeth r
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd r q ≫ q)
  have : LocallyOfFiniteType (g ≫ pullback.snd r q) := by rw [hg]; infer_instance
  have := locallyOfFiniteType_of_comp g (pullback.snd r q)
  apply preirreducible_of_closed_fibers g _ b
  intro y hy
  let t := pullback.snd r q y
  have ht : IsClosed {t} := (pullback.snd r q).closedPoints_subset_preimage_closedPoints hy
  obtain ⟨i, hi, hi', hi''⟩ := rational_slice p q t ht
  obtain ⟨j, _, _, hj⟩ := rational_slice r q t ht
  have eq : g ⁻¹' {y} = i '' (f ⁻¹' {pullback.fst r q y}) := by
    ext x
    constructor
    · intro hx
      change g x = y at hx
      refine ⟨pullback.fst p q x, ?_, hi'' x ?_⟩
      · change f _ = _
        rw [← Scheme.Hom.comp_apply, ← hf, Scheme.Hom.comp_apply, hx]
      · rw [← hg, Scheme.Hom.comp_apply, hx]
    · rintro ⟨u, hu, rfl⟩
      have he : pullback.snd r q (g (i u)) = t := by
        rw [← Scheme.Hom.comp_apply, hg, hi']
      have he' : pullback.fst r q (g (i u)) = pullback.fst r q y := by
        rw [← Scheme.Hom.comp_apply, hf, ← Scheme.Hom.comp_apply, ← Category.assoc, hi,
          Category.id_comp]
        exact hu
      exact (hj _ he).symm.trans ((congrArg j he').trans (hj y rfl))
  rw [eq]
  exact (h _).image i i.continuous.continuousOn

end DistinguishedCategories
