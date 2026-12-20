/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Testing preirreducibility on closed fibers

Over a Jacobson target, Chevalley’s theorem detects failures at closed points.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

open Topology TopologicalSpace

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

end AlgebraicGeometry
