/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.FiberExtension

/-!
# Checking irreducibility of fibers on closed points

Use Chevalley's theorem to detect reducible fibers at closed points. Apply this criterion to
products with a finite type parameter scheme.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open Topology TopologicalSpace CategoryTheory.Limits

lemma constructible_has_closed {A : Type*} [TopologicalSpace A] [JacobsonSpace A]
    {S : Set A} (hs : IsConstructible S) (hne : S.Nonempty) :
    (S ∩ closedPoints A).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have aux : ∀ T : Set A, IsConstructible T →
      ∃ U, IsLocallyClosed U ∧ x ∈ U ∧ ∀ y ∈ U, (y ∈ T ↔ x ∈ T) := by
    intro T ht
    induction ht using IsConstructible.empty_union_induction with
    | open_retrocompact U hu _ =>
      by_cases h : x ∈ U
      · exact ⟨U, hu.isLocallyClosed, h, fun y hy => iff_of_true hy h⟩
      · exact ⟨Uᶜ, hu.isClosed_compl.isLocallyClosed, h, fun y hy => iff_of_false hy h⟩
    | union S _ T _ ih ih' =>
      obtain ⟨U, hu, hx, he⟩ := ih
      obtain ⟨V, hv, hy, he'⟩ := ih'
      exact ⟨U ∩ V, hu.inter hv, ⟨hx, hy⟩, fun y h => or_congr (he y h.1) (he' y h.2)⟩
    | compl S _ ih =>
      obtain ⟨U, hu, hx, he⟩ := ih
      exact ⟨U, hu, hx, fun y h => not_congr (he y h)⟩
  obtain ⟨U, hu, hx', he⟩ := aux S hs
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints ⟨x, hx'⟩ hu
  exact ⟨y, (he y hy).mpr hx, hc⟩

/-- Two open subsets meeting a common fiber must meet there. If this fails,
Chevalley's theorem produces a closed point witnessing failure. -/
lemma preirreducible_of_closed_fibers [NoetherianSpace X] [NoetherianSpace Y] [JacobsonSpace Y]
    (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (h : ∀ y : Y, IsClosed {y} → IsPreirreducible (f ⁻¹' {y})) (y : Y) :
    IsPreirreducible (f ⁻¹' {y}) := by
  rintro U V hu hv ⟨u, heu, hu'⟩ ⟨v, hev, hv'⟩
  have hc (T : Set X) (ht : IsOpen T) : IsConstructible (f '' T) :=
    f.isConstructible_image ((NoetherianSpace.isCompact _).isConstructible ht)
  by_contra hn
  have he : y ∉ f '' (U ∩ V) := by
    rintro ⟨x, hx, hy⟩
    exact hn ⟨x, hy, hx⟩
  obtain ⟨t, ⟨⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩, ht⟩, hcl⟩ :=
    constructible_has_closed (((hc U hu).inter (hc V hv)).sdiff (hc _ (hu.inter hv)))
      ⟨y, ⟨⟨u, hu', heu⟩, ⟨v, hv', hev⟩⟩, he⟩
  obtain ⟨x, hx, hx'⟩ := h t hcl _ _ hu hv ⟨a, ea, ha⟩ ⟨b, eb, hb⟩
  exact ht ⟨x, hx', hx⟩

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
