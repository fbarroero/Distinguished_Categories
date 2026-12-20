/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Transfer.TranscendenceOne

/-!
# Comparing direct and iterated extensions of a realization

Transport subvarieties, defects and finiteness statements between direct and iterated base
changes along a tower of fields.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  (E L : Type u) [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L]

lemma projection_cartesian (X : C) :
    IsPullback (projection (baseChange F E) L X ≫ projection F E X)
      ((baseChange (baseChange F E) L).obj X).hom (F.obj X).hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have he : Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K E)) := by
    rw [← Spec.map_comp, IsScalarTower.algebraMap_eq K E L]
    rfl
  rw [he]
  exact (IsPullback.of_hasPullback (baseChange F E |>.obj X).hom
    (Spec.map (CommRingCat.ofHom (algebraMap E L)))).paste_horiz
    (IsPullback.of_hasPullback _ _)

/-- The canonical comparison of two ways of extending the ground field. -/
def towerIso (X : C) :
    ((baseChange (baseChange F E) L).obj X).left ≅ ((baseChange F L).obj X).left :=
  (projection_cartesian F E L X).isoPullback

lemma towerIso_projection (X : C) :
    (towerIso F E L X).hom ≫ projection F L X =
      projection (baseChange F E) L X ≫ projection F E X :=
  (projection_cartesian F E L X).isoPullback_hom_fst

lemma tower_preimage (V : Set (F.obj X).left) :
    (towerIso F E L X).hom ⁻¹' (projection F L X ⁻¹' V) =
      projection (baseChange F E) L X ⁻¹' (projection F E X ⁻¹' V) := by
  ext x
  simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, towerIso_projection]

lemma tower_special (V : Set ((baseChange F L).obj X).left) :
    IsSpecial (baseChange (baseChange F E) L) ((towerIso F E L X).hom ⁻¹' V) ↔
      IsSpecial (baseChange F L) V := by
  rw [isSpecial_baseChange_iff, isSpecial_baseChange_iff F L]
  constructor
  · rintro ⟨U, hu, he⟩
    obtain ⟨T, ht, rfl⟩ := (isSpecial_baseChange_iff F E).mp hu
    refine ⟨T, ht, (towerIso F E L X).hom.homeomorph.surjective.preimage_injective ?_⟩
    exact (tower_preimage F E L T).trans he
  · rintro ⟨T, ht, rfl⟩
    exact ⟨_, (isSpecial_baseChange_iff F E).mpr ⟨T, ht, rfl⟩, (tower_preimage F E L T).symm⟩

section Transport

variable {A B : Scheme.{u}}

lemma IsSubvariety.preimage_homeomorph (e : A ≃ₜ B) {V : Set B} (hv : IsSubvariety V) :
    IsSubvariety (e ⁻¹' V) := by
  refine ⟨hv.isClosed.preimage e.continuous, ?_⟩
  rw [← e.image_symm]
  exact hv.isIrreducible.image _ e.symm.continuous.continuousOn

lemma dim_preimage_homeomorph (e : A ≃ₜ B) (V : Set B) : dim (e ⁻¹' V) = dim V := by
  rw [← e.image_symm]
  unfold dim
  exact congrArg (fun n : WithBot ℕ∞ => (((n.unbotD 0).toNat : ℕ) : ℤ))
    (IsHomeomorph.topologicalKrullDim_eq _ (e.symm.isEmbedding.homeomorphImage V).symm.isHomeomorph)

variable {F} {G : C ⥤ Over (Spec ↧K)}
    (e : (G.obj X).left ≃ₜ (F.obj X).left)
    (hs : ∀ U, IsSpecial G (e ⁻¹' U) ↔ IsSpecial F U)

include hs in
lemma specialClosure_transport (V : Set (F.obj X).left) :
    specialClosure G (e ⁻¹' V) = e ⁻¹' specialClosure F V := by
  ext x
  constructor
  · intro hx
    apply Set.mem_sInter.mpr
    intro U hu
    exact ((hs U).mpr hu.1).closure_subset (Set.preimage_mono hu.2) hx
  · intro hx
    apply Set.mem_sInter.mpr
    intro T ht
    have hu : IsSpecial F (e '' T) := (hs _).mp (by rw [e.preimage_image]; exact ht.1)
    have hv : V ⊆ e '' T := e.surjective.preimage_subset_preimage_iff.mp
      (by rw [e.preimage_image]; exact ht.2)
    exact e.injective.mem_set_image.mp (hu.closure_subset hv hx)

include hs in
lemma defect_transport (V : Set (F.obj X).left) :
    defect G (e ⁻¹' V) = defect F V := by
  rw [defect, defect, specialClosure_transport e hs, dim_preimage_homeomorph,
    dim_preimage_homeomorph]

include hs in
lemma finite_transport {V : Set (F.obj X).left} {d : ℕ}
    (h : (boundedOptimal G (e ⁻¹' V) d).Finite) : (boundedOptimal F V d).Finite := by
  refine (h.preimage e.surjective.preimage_injective.injOn).subset ?_
  rintro W ⟨hw, hd⟩
  refine ⟨⟨hw.subvariety.preimage_homeomorph e, hw.ambient.preimage_homeomorph e,
    Set.preimage_mono hw.subset, fun U hu hwu huv => ?_⟩, (defect_transport e hs W).le.trans hd⟩
  have hi : IsSubvariety (e '' U) := by
    rw [← e.preimage_symm]
    exact hu.preimage_homeomorph e.symm
  have lt : W ⊂ e '' U := by
    refine ⟨e.surjective.preimage_subset_preimage_iff.mp (by rw [e.preimage_image]; exact hwu.1),
      fun hn => hwu.2 (Set.image_subset_iff.mp hn)⟩
  have hlt := hw.lt _ hi lt (Set.image_subset_iff.mpr huv)
  rw [← defect_transport e hs (e '' U), e.preimage_image] at hlt
  rwa [defect_transport e hs]

end Transport

lemma finite_tower {V : Set ((baseChange F L).obj X).left} {d : ℕ}
    (h : (boundedOptimal (baseChange (baseChange F E) L)
      ((towerIso F E L X).hom ⁻¹' V) d).Finite) :
    (boundedOptimal (baseChange F L) V d).Finite :=
  finite_transport (F := baseChange F L) (G := baseChange (baseChange F E) L)
    (towerIso F E L X).hom.homeomorph (tower_special F E L) h

lemma zp_tower {m d : ℕ} (h : ZP (baseChange (baseChange F E) L) X m d) :
    ZP (baseChange F L) X m d := by
  intro V hv hm
  let e := (towerIso F E L X).hom.homeomorph
  exact finite_tower F E L (h _ (hv.preimage_homeomorph e)
    ((dim_preimage_homeomorph e V).le.trans hm))

lemma not_defined_tower {V : Set ((baseChange F L).obj X).left}
    (hn : ¬ DefinedOver F L V) {U : Set ((baseChange F E).obj X).left}
    (he : projection (baseChange F E) L X ⁻¹' U = (towerIso F E L X).hom ⁻¹' V) :
    ¬ DefinedOver F E U := by
  rintro ⟨W, hw, rfl⟩
  exact hn ⟨W, hw, (towerIso F E L X).hom.homeomorph.surjective.preimage_injective
    ((tower_preimage F E L W).trans he)⟩

end DistinguishedCategories
