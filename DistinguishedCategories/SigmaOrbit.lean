/-
Copyright (c) 2026 Distinguished Categories contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Distinguished Categories contributors
-/
module

public import DistinguishedCategories.Basic

/-!
# Σ-orbits

Definition 3.1 of Barroero and Dill,
[Hecke orbits and the Mordell-Lang conjecture in distinguished categories](https://arxiv.org/abs/2401.11193).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C]
  [IsDistinguished F]

/-- The Σ-orbit of `x` in `Z`. The finite-fiber condition is on the arrow to the
source of the orbit. Varying `Z` gives the full family of sets associated to `x`. -/
def sigmaOrbit (x : Point F X) (Z : C) : Set (Point F Z) :=
  {z | ∃ (Y : C) (f : Y ⟶ Z) (g : Y ⟶ X) (y : Point F Y),
    HasFiniteFibers (F.map g).left ∧ mapPoint F g y = x ∧ mapPoint F f y = z}

variable {F}

@[simp]
lemma mem_sigmaOrbit_self (x : Point F X) : x ∈ sigmaOrbit F x X := by
  exact ⟨X, 𝟙 X, 𝟙 X, x, by simp, mapPoint_id F x, mapPoint_id F x⟩

/-- A distinguished morphism carries the orbit into the orbit in the target. -/
lemma mapPoint_mem_sigmaOrbit {x : Point F X} {y : Point F Y}
    (hy : y ∈ sigmaOrbit F x Y) (f : Y ⟶ Z) : mapPoint F f y ∈ sigmaOrbit F x Z := by
  obtain ⟨W, p, q, w, hq, hw, rfl⟩ := hy
  exact ⟨W, p ≫ f, q, w, hq, hw, mapPoint_comp F p f w⟩

/-- One inclusion in Proposition 3.3, by composition on the finite-fiber side. -/
lemma sigmaOrbit_subset_mapPoint (x : Point F X) (f : X ⟶ Y)
    (hf : HasFiniteFibers (F.map f).left) (Z : C) :
    sigmaOrbit F x Z ⊆ sigmaOrbit F (mapPoint F f x) Z := by
  rintro z ⟨W, p, q, w, hq, rfl, hw⟩
  refine ⟨W, p, q ≫ f, w, ?_, mapPoint_comp F q f w, hw⟩
  rw [F.map_comp, Over.comp_left]
  exact hf.comp hq

end DistinguishedCategories
