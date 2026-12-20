/-
Copyright (c) 2026 Distinguished Categories contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Distinguished Categories contributors
-/
module

public import DistinguishedCategories.Basic

/-!
# Special and weakly special subvarieties

We use the underlying closed irreducible sets of subvarieties. The references below
are to §6 of [Barroero–Dill](https://arxiv.org/abs/2103.07422) and §2 of their
[paper on Hecke orbits](https://arxiv.org/abs/2401.11193).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}

/-- A subvariety is identified with its underlying irreducible closed subset. -/
structure IsSubvariety {T : Scheme} (S : Set T) : Prop where
  isClosed : IsClosed S
  isIrreducible : IsIrreducible S

/-- A special subvariety is the image of a distinguished morphism
(Definitions 6.1 and 2.2). Closedness follows from (A4). -/
def IsSpecial (S : Set (F.obj X).left) : Prop :=
  ∃ (Y : C) (f : Y ⟶ X), Set.range (F.map f).left = S

/-- A rational point is special when its singleton is special (Definition 2.2). -/
def IsSpecialPoint (x : Point F X) : Prop :=
  IsSpecial F {x.val}

/-- A weakly special subvariety is an irreducible component of the image of a
fiber over a rational point (Definitions 6.3 and 2.5). Maximality is taken among
all irreducible subsets of this image. -/
def IsWeaklySpecial (S : Set (F.obj X).left) : Prop :=
  IsSubvariety S ∧ ∃ (Y Z : C) (f : Y ⟶ X) (g : Y ⟶ Z) (z : Point F Z),
    Maximal (fun T => IsIrreducible T ∧ T ⊆ (F.map f).left '' ((F.map g).left ⁻¹' {z.val})) S

lemma isSpecial_range (f : Y ⟶ X) : IsSpecial F (Set.range (F.map f).left) :=
  ⟨Y, f, rfl⟩

@[simp]
lemma isSpecial_univ (X : C) : IsSpecial F (X := X) Set.univ := by
  refine ⟨X, 𝟙 X, ?_⟩
  rw [F.map_id, Over.id_left]
  exact Set.range_id

variable {F} {S : Set (F.obj X).left}

/-- Distinguished images of special subvarieties are special. -/
lemma IsSpecial.image (hS : IsSpecial F S) (f : X ⟶ Y) :
    IsSpecial F ((F.map f).left '' S) := by
  obtain ⟨Z, g, rfl⟩ := hS
  refine ⟨Z, g ≫ f, ?_⟩
  rw [F.map_comp, Over.comp_left]
  exact Set.range_comp (F.map f).left (F.map g).left

/-- Every rational point is weakly special, using two identity morphisms. -/
lemma isWeaklySpecial_singleton (x : Point F X) : IsWeaklySpecial F {x.val} := by
  refine ⟨⟨x.property, isIrreducible_singleton⟩, X, X, 𝟙 X, 𝟙 X, x, ?_⟩
  rw [F.map_id, Over.id_left]
  change Maximal (fun T => IsIrreducible T ∧ T ⊆ id '' (id ⁻¹' {x.val})) {x.val}
  rw [Set.preimage_id, Set.image_id]
  exact ⟨⟨isIrreducible_singleton, Set.Subset.rfl⟩, fun _ hT _ => hT.2⟩

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C]
  [IsDistinguished F]

lemma IsSpecial.isSubvariety (hS : IsSpecial F S) : IsSubvariety S := by
  obtain ⟨Y, f, rfl⟩ := hS
  refine ⟨IsDistinguished.closedRange f, ?_⟩
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (F.map f).left.continuous.continuousOn

/-- Lemma 6.5. Taking the fiber over the unique point of the terminal object
realizes any distinguished image as the image of a fiber. -/
lemma IsSpecial.isWeaklySpecial (hS : IsSpecial F S) : IsWeaklySpecial F S := by
  refine ⟨hS.isSubvariety, ?_⟩
  have hirr := hS.isSubvariety.isIrreducible
  obtain ⟨Y, f, rfl⟩ := hS
  obtain ⟨t⟩ := (inferInstance : Nonempty (F.obj (⊤_ C)).left)
  refine ⟨Y, ⊤_ C, f, terminal.from Y, ⟨t, isClosed_singleton⟩, ?_⟩
  have h : (F.map (terminal.from Y)).left ⁻¹' {t} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [h, Set.image_univ]
  exact ⟨⟨hirr, Set.Subset.rfl⟩, fun _ hT _ => hT.2⟩

/-- Lemma 2.3, first assertion. In the factorization (A4) the last arrow
has the original image, since both preceding maps out of the cover are surjective. -/
lemma IsSpecial.exists_finiteFibers (hS : IsSpecial F S) :
    ∃ (Y : C) (f : Y ⟶ X), HasFiniteFibers (F.map f).left ∧ Set.range (F.map f).left = S := by
  obtain ⟨Y, f, rfl⟩ := hS
  obtain ⟨W, Z, p, q, r, comm, _, hp, hr, hq, _⟩ := IsDistinguished.factorization (F := F) f
  refine ⟨Z, r, hr, ?_⟩
  calc
    _ = Set.range (F.map (q ≫ r)).left := by
      rw [F.map_comp, Over.comp_left]
      exact ((F.map q).left.surjective.range_comp _).symm
    _ = Set.range (F.map (p ≫ f)).left := by rw [comm]
    _ = _ := by
      rw [F.map_comp, Over.comp_left]
      exact (F.map p).left.surjective.range_comp _

/-- Lemma 2.3, second assertion. The source of a finite-fiber presentation of a
special point is a finite irreducible Jacobson space, hence has just one point. -/
lemma IsSpecialPoint.exists_point_source {x : Point F X} (hx : IsSpecialPoint F x) :
    ∃ (Y : C) (f : Y ⟶ X), IsIso (F.obj Y).hom ∧ Set.range (F.map f).left = {x.val} := by
  obtain ⟨Y, f, hf, he⟩ := IsSpecial.exists_finiteFibers hx
  refine ⟨Y, f, ?_, he⟩
  have : Finite (F.obj Y).left := by
    have h := hf x.val
    rwa [← he, Set.preimage_range, Set.finite_univ_iff] at h
  have : Subsingleton (F.obj Y).left :=
    Set.subsingleton_univ_iff.mp PreirreducibleSpace.isPreirreducible_univ.subsingleton
  exact isIso_of_subsingleton F Y

/-- Lemma 2.4. The morphisms in the cover in (A2) may be taken to have finite fibers. -/
lemma fiberProducts_finiteFibers (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (n : ℕ) (W : Fin n → C) (h : ∀ i, W i ⟶ X ⨯ Y),
      (∀ i, HasFiniteFibers (F.map (h i)).left) ∧
      (⋃ i, Set.range (F.map (h i)).left) = fiberProductLocus F f g := by
  obtain ⟨n, W, h, he⟩ := IsDistinguished.fiberProducts (F := F) f g
  choose V k hk heq using fun i => (isSpecial_range F (h i)).exists_finiteFibers
  exact ⟨n, V, k, hk, (congrArg Set.iUnion (funext heq)).trans he⟩

end DistinguishedCategories
