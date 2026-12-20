/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange.BaseChangeDimension

/-!
# Dimension of irreducible fibers after base change

Compare the Krull dimensions of corresponding irreducible scheme fibers in a cartesian square,
allowing nonreduced fibers.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open CategoryTheory.Limits

variable {L : Type u} [Field L]

lemma krullDim_eq_of_dim_eq [IrreducibleSpace X] [IrreducibleSpace Y]
    (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] (q : Y ⟶ Spec ↧L) [LocallyOfFiniteType q]
    (h : dim (Set.univ : Set X) = dim (Set.univ : Set Y)) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  obtain ⟨a, ha, _⟩ := point_dimension p (genericPoint X)
  obtain ⟨b, hb, _⟩ := point_dimension q (genericPoint Y)
  rw [genericPoint_closure] at ha hb
  rw [dim_of_eq ha, dim_of_eq hb] at h
  have he : a = b := by exact_mod_cast h
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph] at ha hb
  rw [ha, hb, he]

lemma fiber_dim_cartesian {P Z : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) [LocallyOfFiniteType f] (y : Y)
    [IrreducibleSpace (b.fiber y)] [IrreducibleSpace (f.fiber (g y))] :
    topologicalKrullDim (b.fiber y) = topologicalKrullDim (f.fiber (g y)) := by
  let p := f.fiberToSpecResidueField (g y)
  let e := Spec.map (g.residueFieldMap y)
  let i : b.fiber y ≃ₜ ↥(pullback p e : Scheme.{u}) :=
    (isPullback_fiberToSpecResidueField_of_isPullback h y).isoPullback.hom.homeomorph
  have : LocallyOfFiniteType p :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (Z.fromSpecResidueField (g y))))
  have : IrreducibleSpace ↥(pullback p e : Scheme.{u}) := i.irreducibleSpace_iff.mp inferInstance
  rw [IsHomeomorph.topologicalKrullDim_eq i i.isHomeomorph]
  exact krullDim_eq_of_dim_eq (K := ↑(Y.residueField y)) (L := ↑(Z.residueField (g y)))
    (pullback.snd p e) p (dim_irreducible_extension (K := ↑(Z.residueField (g y)))
      (L := ↑(Y.residueField y)) p e)

end DistinguishedCategories
