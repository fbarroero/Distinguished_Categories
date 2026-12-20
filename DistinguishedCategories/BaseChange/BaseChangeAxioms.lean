/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange.FiberIrreducibility
public import DistinguishedCategories.BaseChange.ReducedExtension

/-!
# Products, equalizers and factorizations under base change

Prove that a distinguished category remains distinguished after extending the algebraically
closed ground field. The proof checks (A1)–(A4) on the base-changed functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  (L : Type u) [Field L] [Algebra K L]

lemma map_cartesian (f : X ⟶ Y) :
    IsPullback (projection F L X) ((baseChange F L).map f).left
      (F.map f).left (projection F L Y) := by
  exact cartesian_of_projections (F.obj X).hom (F.obj Y).hom (F.map f).left
    (scalarMap K L) _ (Over.w _) (pullback.lift_fst ..) (pullback.lift_snd ..)

lemma range_baseChange_map (f : X ⟶ Y) :
    Set.range ((baseChange F L).map f).left =
      projection F L Y ⁻¹' Set.range (F.map f).left :=
  range_of_cartesian (map_cartesian F L f)

lemma equalizer_range_baseChange (f g : X ⟶ Y) :
    Set.range (equalizer.ι ((baseChange F L).map f).left ((baseChange F L).map g).left) =
      projection F L X ⁻¹' Set.range (equalizer.ι (F.map f).left (F.map g).left) := by
  let G := baseChange F L
  let a := equalizer.ι (G.map f).left (G.map g).left
  let b := equalizer.ι (F.map f).left (F.map g).left
  have hf : (G.map f).left ≫ projection F L Y = projection F L X ≫ (F.map f).left :=
    (map_cartesian F L f).w.symm
  have hg : (G.map g).left ≫ projection F L Y = projection F L X ≫ (F.map g).left :=
    (map_cartesian F L g).w.symm
  refine Set.Subset.antisymm ?_ ?_
  · have eq : (a ≫ projection F L X) ≫ (F.map f).left =
        (a ≫ projection F L X) ≫ (F.map g).left := by
      rw [Category.assoc, ← hf, ← Category.assoc, equalizer.condition, Category.assoc,
        hg, Category.assoc]
    rintro _ ⟨x, rfl⟩
    exact ⟨equalizer.lift _ eq x, by
      rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, Scheme.Hom.comp_apply]⟩
  · let c := pullback.fst (projection F L X) b
    have eq : c ≫ (G.map f).left = c ≫ (G.map g).left := by
      apply (IsPullback.of_hasPullback (F.obj Y).hom (scalarMap K L)).hom_ext
      · change _ ≫ projection F L Y = _ ≫ projection F L Y
        rw [Category.assoc, hf, ← Category.assoc, pullback.condition, Category.assoc,
          equalizer.condition, ← Category.assoc, ← pullback.condition, Category.assoc,
          ← hg, Category.assoc]
      · change _ ≫ (G.obj Y).hom = _ ≫ (G.obj Y).hom
        rw [Category.assoc, Category.assoc, Over.w, Over.w]
    rw [← Scheme.Pullback.range_fst]
    rintro _ ⟨x, rfl⟩
    exact ⟨equalizer.lift _ eq x, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

lemma baseChange_products : PreservesLimitsOfShape (Discrete WalkingPair) (baseChange F L) := by
  unfold baseChange
  infer_instance

lemma baseChange_terminal : IsIso ((baseChange F L).obj (⊤_ C)).hom :=
  inferInstanceAs (IsIso (pullback.snd (F.obj (⊤_ C)).hom (scalarMap K L)))

lemma baseChange_fiberProducts (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (n : ℕ) (W : Fin n → C) (h : ∀ i, W i ⟶ X ⨯ Y),
      (⋃ i, Set.range ((baseChange F L).map (h i)).left) =
        fiberProductLocus (baseChange F L) f g := by
  obtain ⟨n, W, h, he⟩ := IsDistinguished.fiberProducts (F := F) f g
  refine ⟨n, W, h, ?_⟩
  unfold fiberProductLocus at *
  rw [equalizer_range_baseChange, ← he, Set.preimage_iUnion]
  exact congrArg Set.iUnion (funext fun i => range_baseChange_map F L (h i))

lemma baseChange_finiteFibers (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left) :
    HasFiniteFibers ((baseChange F L).map f).left := by
  have h : LocallyQuasiFinite (F.map f).left :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr hf
  have : LocallyQuasiFinite ((baseChange F L).map f).left :=
    MorphismProperty.of_isPullback (map_cartesian F L f) h
  have : QuasiCompact ((baseChange F L).map f).left :=
    MorphismProperty.of_isPullback (map_cartesian F L f)
      (inferInstance : QuasiCompact (F.map f).left)
  exact ((baseChange F L).map f).left.finite_preimage_singleton

lemma baseChange_irreducibleFibers (f : X ⟶ Y)
    (h : HasIrreducibleFibersOfConstantDimension (F.map f).left) :
    HasIrreducibleFibersOfConstantDimension ((baseChange F L).map f).left := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun y => ?_⟩
  let g := ((baseChange F L).map f).left
  have ht (z) : IsIrreducible ((F.map f).left ⁻¹' {z}) :=
    isIrreducible_iff_irreducibleSpace.mpr
      (((F.map f).left.fiberHomeo z).irreducibleSpace_iff.mp (hd z).1)
  have he : IsPreirreducible (g ⁻¹' {y}) :=
    fiber_preirreducible_extension (L := L) (F.obj X).hom (F.obj Y).hom (F.map f).left g
      (Over.w _) (pullback.lift_fst ..) (pullback.lift_snd ..) (fun z => (ht z).2) y
  have hy : y ∈ Set.range g := by
    rw [range_baseChange_map]
    obtain ⟨x, hx⟩ := (ht (projection F L Y y)).1
    exact ⟨x, hx⟩
  have hi : IrreducibleSpace (g.fiber y) :=
    (g.fiberHomeo y).irreducibleSpace_iff.mpr
      (isIrreducible_iff_irreducibleSpace.mp ⟨hy, he⟩)
  obtain ⟨hz, hz'⟩ := hd (projection F L Y y)
  exact ⟨hi, (fiber_dim_cartesian (map_cartesian F L f) y).trans hz'⟩

lemma baseChange_factorization (f : X ⟶ Y) : HasFiberFactorization (baseChange F L) f := by
  obtain ⟨W, Z, p, q, r, h, hp, hp', hr, hq, hq'⟩ :=
    IsDistinguished.factorization (F := F) f
  exact ⟨W, Z, p, q, r, h, MorphismProperty.of_isPullback (map_cartesian F L p) hp,
    MorphismProperty.of_isPullback (map_cartesian F L p) hp', baseChange_finiteFibers F L r hr,
    MorphismProperty.of_isPullback (map_cartesian F L q) hq, baseChange_irreducibleFibers F L q hq'⟩

/-- Stability of (A1)–(A4) under algebraically closed extension, as used
before Definition 9.1. -/
instance baseChange_distinguished [IsAlgClosed L] [CharZero L] :
    IsDistinguished (baseChange F L) where
  integral X := integral_extension L (F.obj X).hom
  separated X := inferInstanceAs (IsSeparated (pullback.snd (F.obj X).hom (scalarMap K L)))
  locallyOfFiniteType X :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (F.obj X).hom (scalarMap K L)))
  quasiCompact X := inferInstanceAs (QuasiCompact (pullback.snd (F.obj X).hom (scalarMap K L)))
  products := baseChange_products F L
  fiberProducts := baseChange_fiberProducts F L
  terminal := baseChange_terminal F L
  closedRange f := by
    rw [range_baseChange_map]
    exact (IsDistinguished.closedRange (F := F) f).preimage (projection F L _).continuous
  factorization := baseChange_factorization F L

end DistinguishedCategories
