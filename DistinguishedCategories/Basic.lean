/-
Copyright (c) 2026 Distinguished Categories contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Distinguished Categories contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Topology.KrullDimension

/-!
# Distinguished categories

Definition 2.1 of both papers by Barroero and Dill. The objects and arrows live in an
arbitrary category `C`. A functor `F` realizes them as schemes and morphisms over `Spec K`.
We impose the variety conditions on its objects, without assuming that `F` is faithful.

* [Distinguished categories and the Zilber-Pink conjecture](https://arxiv.org/abs/2103.07422)
* [Hecke orbits and the Mordell-Lang conjecture](https://arxiv.org/abs/2401.11193)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

/-- Finiteness of the underlying sets of fibers, weaker than finiteness of the morphism. -/
def HasFiniteFibers {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  ∀ y : Y, (f ⁻¹' {y}).Finite

@[simp]
lemma HasFiniteFibers.id (X : Scheme) : HasFiniteFibers (𝟙 X) :=
  fun x => Set.finite_singleton x

lemma HasFiniteFibers.comp {X Y Z : Scheme} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : HasFiniteFibers g) (hf : HasFiniteFibers f) : HasFiniteFibers (f ≫ g) := by
  intro z
  apply Set.Finite.of_finite_fibers f
  · exact (hg z).subset (Set.image_preimage_subset f (g ⁻¹' {z}))
  · exact fun y _ => (hf y).subset Set.inter_subset_right

/-- The middle map in (A4) has irreducible fibers of one common dimension.
On an irreducible fiber its dimension at any point is the dimension of the fiber. -/
def HasIrreducibleFibersOfConstantDimension {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  ∃ d : ℕ, ∀ y : Y, IrreducibleSpace (f.fiber y) ∧ topologicalKrullDim (f.fiber y) = d

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K))

/-- The closed points represent the `K`-points of a variety over an algebraically closed
field via `AlgebraicGeometry.pointEquivClosedPoint`. -/
abbrev Point (X : C) := ↥(closedPoints (F.obj X).left)

/-- The support of the reduced fiber product inside the product of (A1).
We take the scheme equalizer of the two maps from the product. Equality of their
values on topological points alone would give the wrong locus over nonclosed points.
Reduction does not change this support. -/
noncomputable def fiberProductLocus [HasBinaryProducts C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Set (F.obj (X ⨯ Y)).left :=
  Set.range (equalizer.ι (F.map (prod.fst ≫ f)).left (F.map (prod.snd ≫ g)).left)

/-- The factorization in (A4), diagram (2.1) of the first paper. -/
def HasFiberFactorization {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (W Z : C) (p : W ⟶ X) (q : W ⟶ Z) (r : Z ⟶ Y),
    p ≫ f = q ≫ r ∧ IsFinite (F.map p).left ∧ Surjective (F.map p).left ∧
    HasFiniteFibers (F.map r).left ∧ Surjective (F.map q).left ∧
    HasIrreducibleFibersOfConstantDimension (F.map q).left

/-- A distinguished category in the sense of Barroero and Dill, Definition 2.1.
Existence of binary products and a terminal object is supplied by the corresponding
Mathlib typeclasses. Weak finiteness (A5) is a separate, additional condition. -/
class IsDistinguished [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] :
    Prop where
  /-- The underlying varieties are integral. -/
  integral (X : C) : AlgebraicGeometry.IsIntegral (F.obj X).left
  /-- The underlying varieties are separated over the base field. -/
  separated (X : C) : IsSeparated (F.obj X).hom
  /-- Local finite type together with quasi-compactness gives finite type. -/
  locallyOfFiniteType (X : C) : LocallyOfFiniteType (F.obj X).hom
  /-- The structure morphisms are quasi-compact. -/
  quasiCompact (X : C) : QuasiCompact (F.obj X).hom
  /-- (A1) Direct products are realized as products over the base field. -/
  products : PreservesLimitsOfShape (Discrete WalkingPair) F
  /-- (A2) The fiber product is a finite union of distinguished images, possibly empty. -/
  fiberProducts {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (n : ℕ) (W : Fin n → C) (h : ∀ i, W i ⟶ X ⨯ Y),
      (⋃ i, Set.range (F.map (h i)).left) = fiberProductLocus F f g
  /-- (A3) The terminal object is realized by the base point. -/
  terminal : IsIso (F.obj (⊤_ C)).hom
  /-- (A4) Distinguished morphisms have closed image. -/
  closedRange {X Y : C} (f : X ⟶ Y) : IsClosed (Set.range (F.map f).left)
  /-- (A4) Distinguished morphisms admit the fiber dimension factorization. -/
  factorization {X Y : C} (f : X ⟶ Y) : HasFiberFactorization F f

attribute [instance] IsDistinguished.integral IsDistinguished.separated
  IsDistinguished.locallyOfFiniteType IsDistinguished.quasiCompact
  IsDistinguished.products IsDistinguished.terminal

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C]
  [IsDistinguished F] {X Y Z : C}

instance (X : C) : JacobsonSpace (F.obj X).left :=
  LocallyOfFiniteType.jacobsonSpace (F.obj X).hom

instance (f : X ⟶ Y) : LocallyOfFiniteType (F.map f).left := by
  have : LocallyOfFiniteType ((F.map f).left ≫ (F.obj Y).hom) := by
    rw [Over.w]
    infer_instance
  exact locallyOfFiniteType_of_comp _ (F.obj Y).hom

instance : Subsingleton (F.obj (⊤_ C)).left :=
  (F.obj (⊤_ C)).hom.homeomorph.injective.subsingleton

/-- A distinguished variety with a single underlying point is isomorphic to `Spec K`
over `K`. The inverse of its structure map is the rational point. -/
lemma isIso_of_subsingleton (X : C) [Subsingleton (F.obj X).left] :
    IsIso (F.obj X).hom := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (F.obj X).left)
  let p := pointOfClosedPoint (F.obj X).hom x isClosed_singleton
  have hp : p ≫ (F.obj X).hom = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  refine ⟨p, ?_, hp⟩
  symm
  apply ext_of_apply_eq (F.obj X).hom Set.univ isClosed_univ.isLocallyClosed dense_univ
  · exact fun _ _ _ => Subsingleton.elim _ _
  · simp [hp]

/-- The map on rational points induced by a distinguished morphism. -/
noncomputable def mapPoint (f : X ⟶ Y) (x : Point F X) : Point F Y :=
  ⟨(F.map f).left x.val, (F.map f).left.closedPoints_subset_preimage_closedPoints x.property⟩

@[simp]
lemma mapPoint_id (x : Point F X) : mapPoint F (𝟙 X) x = x := by
  apply Subtype.ext
  simp [mapPoint]

@[simp]
lemma mapPoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Point F X) :
    mapPoint F (f ≫ g) x = mapPoint F g (mapPoint F f x) := by
  apply Subtype.ext
  simp [mapPoint]

end DistinguishedCategories
