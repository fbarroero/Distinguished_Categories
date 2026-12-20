/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Transfer.Tower
public import DistinguishedCategories.BaseChange.AffineExtension

/-!
# Descending a subvariety to a field of finite transcendence degree

Use finitely many coefficients and the comparison of iterated base changes to descend a
subvariety to an intermediate field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  (E L : Type u) [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L]

/-- The transition from a direct extension to an intermediate field. -/
def transition (X : C) :
    ((baseChange F L).obj X).left ⟶ ((baseChange F E).obj X).left :=
  (towerIso F E L X).inv ≫ projection (baseChange F E) L X

lemma transition_open (X : C) : IsOpenMap (transition F E L X) :=
  (pullback.fst ((baseChange F E).obj X).hom (scalarMap E L)).isOpenMap.comp
    (towerIso F E L X).inv.homeomorph.isOpenMap

lemma transition_fst (X : C) :
    transition F E L X ≫ projection F E X = projection F L X := by
  rw [transition, Category.assoc, ← towerIso_projection, Iso.inv_hom_id_assoc]

lemma transition_snd (X : C) :
    transition F E L X ≫ ((baseChange F E).obj X).hom =
      ((baseChange F L).obj X).hom ≫ scalarMap E L := by
  rw [transition, Category.assoc]
  have ht : projection (baseChange F E) L X ≫ ((baseChange F E).obj X).hom =
      ((baseChange (baseChange F E) L).obj X).hom ≫ scalarMap E L := pullback.condition
  rw [ht, ← Category.assoc]
  exact congrArg (· ≫ scalarMap E L) (projection_cartesian F E L X).isoPullback_inv_snd

section Definition

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- The first reduction in Theorem 10.7. Any intermediate field containing a
suitable finite set of coefficients is a field of definition. -/
theorem exists_field_of_definition {V : Set ((baseChange F L).obj X).left}
    (hv : IsSubvariety V) :
    ∃ s : Set L, s.Finite ∧ ∀ D : IntermediateField K L, s ⊆ D →
      ∃ U : Set ((baseChange F D).obj X).left, IsSubvariety U ∧
        projection (baseChange F D) L X ⁻¹' U = (towerIso F D L X).hom ⁻¹' V := by
  obtain ⟨s, hs, h⟩ := finite_field_of_definition L (F.obj X).hom hv
  refine ⟨s, hs, fun D hd => ⟨_, hv.imageClosure (transition F D L X), ?_⟩⟩
  have he : transition F D L X ⁻¹' closure (transition F D L X '' V) = V :=
    h D hd (transition F D L X) (transition_open F D L X)
      (transition_fst F D L X) (transition_snd F D L X)
  have he' := congrArg (fun T => (towerIso F D L X).hom ⁻¹' T) he
  change ((towerIso F D L X).hom ≫ transition F D L X) ⁻¹' closure (transition F D L X '' V) =
    (towerIso F D L X).hom ⁻¹' V at he'
  rw [transition, Iso.hom_inv_id_assoc] at he'
  exact he'

end Definition

end DistinguishedCategories
