/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Smoothness at the generic point in characteristic zero

Find a dense smooth open for a dominant morphism of integral schemes over a field.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

section
variable [CharZero K] [AlgebraicGeometry.IsIntegral Y]

set_option backward.isDefEq.respectTransparency false in
lemma generic_smooth [AlgebraicGeometry.IsIntegral X] (p : Y ⟶ Spec ↧K)
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] (hg : f (genericPoint X) = genericPoint Y) :
    genericPoint X ∈ f.smoothLocus := by
  have aux (y : Y) (hy : y = genericPoint Y)
      (φ : Y.presheaf.stalk y ⟶ X.functionField) (hφ : φ.hom.EssFiniteType) :
      φ.hom.FormallySmooth := by
    subst y
    let ψ : ↧K ⟶ Y.functionField := (Scheme.ΓSpecIso ↧K).inv ≫ p.appTop ≫
      Y.presheaf.germ ⊤ (genericPoint Y) trivial
    have : CharZero Y.functionField := charZero_of_injective_ringHom ψ.hom.injective
    let : Field (Y.presheaf.stalk (genericPoint Y)) := inferInstanceAs (Field Y.functionField)
    have : PerfectField (Y.presheaf.stalk (genericPoint Y)) :=
      inferInstanceAs (PerfectField Y.functionField)
    algebraize [φ.hom]
    exact Algebra.FormallySmooth.of_perfectField
  exact aux _ hg (f.stalkMap _) (LocallyOfFiniteType.stalkMap _ _)

omit [AlgebraicGeometry.IsIntegral Y] in
lemma smooth_on_locus (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    Smooth (f.smoothLocus.ι ≫ f) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, ← top_le_iff]
  exact fun x _ => x.property

end

/-- The smooth restriction has open dense source and open dense
image. Its factorization through that open image is smooth as well. -/
theorem exists_dense_smooth_open [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] [CharZero K] (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f] :
    ∃ U : X.Opens, Dense (U : Set X) ∧ Smooth (U.ι ≫ f) ∧
      IsOpen (Set.range (U.ι ≫ f)) ∧ DenseRange (U.ι ≫ f) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hg := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_eq] at hg
  have he := generic_smooth p f (hg.eq (genericPoint_spec Y))
  have hs := smooth_on_locus f
  have : Nonempty f.smoothLocus := ⟨⟨_, he⟩⟩
  have ho := (f.smoothLocus.ι ≫ f).isOpenMap
  exact ⟨_, f.smoothLocus.isOpen.dense ⟨_, he⟩, hs, ho.isOpen_range,
    ho.denseRange_of_isPreirreducibleSpace⟩

end AlgebraicGeometry
