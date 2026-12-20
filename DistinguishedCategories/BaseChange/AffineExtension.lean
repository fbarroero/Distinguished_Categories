/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange.Coefficients

/-!
# Affine charts for extensions of the ground field

Describe affine charts after scalar extension by tensor products. A chart through the generic
point supplies finitely many coefficients defining a subvariety.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open CategoryTheory.Limits
open scoped TensorProduct

section
variable (K) (L : Type u) [CommRing L] [Algebra K L]

abbrev scalarMap := Spec.map (CommRingCat.ofHom (algebraMap K L))

variable {K} {R : CommRingCat.{u}} [Algebra K R] (p : X ⟶ Spec ↧K) (i : Spec R ⟶ X)
  (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K R)))

/-- The extension of an affine chart is described by a tensor product. -/
def scalarChart (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    Spec ↧(R ⊗[K] L) ⟶ pullback p (scalarMap K L) :=
  (pullbackSpecIso K R L).inv ≫ pullback.map _ _ p (scalarMap K L) i (𝟙 _) (𝟙 _)
    (by rw [hi, Category.comp_id]) (by simp [scalarMap])

instance [IsOpenImmersion i] : IsOpenImmersion (scalarChart L p i hi) := by
  unfold scalarChart
  infer_instance

lemma scalarChart_fst :
    scalarChart L p i hi ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[K] L))) ≫ i := by
  rw [scalarChart, Category.assoc, pullback.map, pullback.lift_fst, ← Category.assoc,
    pullbackSpecIso_inv_fst']

lemma scalarChart_snd :
    scalarChart L p i hi ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (R := L) (S := R ⊗[K] L)
        (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)) := by
  rw [scalarChart, Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id,
    pullbackSpecIso_inv_snd]

lemma range_scalarChart :
    Set.range (scalarChart L p i hi) = pullback.fst p (scalarMap K L) ⁻¹' Set.range i := by
  unfold scalarChart
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (pullbackSpecIso K R L).inv.surjective.range_eq, Set.image_univ,
    Scheme.Pullback.range_map]
  simp

end

variable (K) (L : Type u) [Field L] [Algebra K L]

variable {K} {R : CommRingCat.{u}} [Algebra K R] (p : X ⟶ Spec ↧K) (i : Spec R ⟶ X)
  (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K R)))

/-- Compatibility of the affine chart with the transition to a subalgebra. -/
lemma scalarChart_map (E : Subalgebra K L)
    (g : pullback p (scalarMap K L) ⟶ pullback p (scalarMap K E))
    (hf : g ≫ pullback.fst _ _ = pullback.fst _ _)
    (hs : g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom E.val.toRingHom)) :
    scalarChart L p i hi ≫ g =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id K R) E.val).toRingHom) ≫
        scalarChart E p i hi := by
  apply pullback.hom_ext
  · rw [Category.assoc, hf, scalarChart_fst, Category.assoc, scalarChart_fst,
      ← Category.assoc, ← Spec.map_comp]
    congr 2
  · rw [Category.assoc, hs, ← Category.assoc, scalarChart_snd, Category.assoc, scalarChart_snd,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1

/-- Compatibility of the affine chart with the transition to an intermediate field. -/
lemma scalarChart_comp (E : IntermediateField K L)
    (g : pullback p (scalarMap K L) ⟶ pullback p (scalarMap K E))
    (hf : g ≫ pullback.fst _ _ = pullback.fst _ _)
    (hs : g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ scalarMap E L) :
    scalarChart L p i hi ≫ g =
      Spec.map (CommRingCat.ofHom (tensorInclusion R E)) ≫ scalarChart E p i hi := by
  exact scalarChart_map L p i hi E.toSubalgebra g hf hs

/-- A closed irreducible set is determined by one chart through its generic
point. For sufficiently many coefficients any projection to an intermediate
field is saturated on that chart, and hence on the closed set by openness. -/
lemma finite_field_of_definition [LocallyOfFiniteType p]
    {V : Set ↥(pullback p (scalarMap K L) : Scheme.{u})} (hv : IsSubvariety V) :
    ∃ s : Set L, s.Finite ∧ ∀ E : IntermediateField K L, s ⊆ E →
      ∀ g : pullback p (scalarMap K L) ⟶ pullback p (scalarMap K E),
        IsOpenMap g → g ≫ pullback.fst _ _ = pullback.fst _ _ →
        g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ scalarMap E L →
        g ⁻¹' closure (g '' V) = V := by
  let x := hv.isIrreducible.genericPoint
  let j := pullback.fst p (scalarMap K L)
  have hg := hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed
  obtain ⟨A, a, ha, hx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show j x ∈ ⊤ from trivial)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ p)
  let _ := φ.hom.toAlgebra
  have he : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)) := hφ.symm
  have hft : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have : Algebra.FiniteType K A := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mp hft
  let b := scalarChart L p a he
  have hb : x ∈ Set.range b := by rw [range_scalarChart]; exact hx
  let T := V ∩ Set.range b
  have ht : closure T = V := Set.Subset.antisymm
    (closure_minimal Set.inter_subset_left hv.isClosed)
    (hg.def.ge.trans (closure_mono (Set.singleton_subset_iff.mpr ⟨hg.mem, hb⟩)))
  obtain ⟨s, hs, hd⟩ := affine_finite_coefficients (K := K) (L := L) (R := A)
    (V := b ⁻¹' V) (hv.isClosed.preimage b.continuous)
  refine ⟨s, hs, fun E hE g ho hf hq => ?_⟩
  have sat : g ⁻¹' (g '' T) ⊆ V := by
    rintro y ⟨_, ⟨hu, u, rfl⟩, hgy⟩
    have mem : y ∈ Set.range b := by
      have hy : b u ∈ Set.range b := Set.mem_range_self _
      rw [range_scalarChart, Set.mem_preimage, ← hf, Scheme.Hom.comp_apply] at hy ⊢
      rwa [hgy] at hy
    obtain ⟨v, rfl⟩ := mem
    apply hd E hE u v _ hu
    apply (scalarChart E p a he).isOpenEmbedding.injective
    let m := Spec.map (CommRingCat.ofHom (tensorInclusion A E))
    change scalarChart E p a he (m u) = scalarChart E p a he (m v)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      ← scalarChart_comp L p a he E g hf hq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hgy
  refine Set.Subset.antisymm ?_ (Set.image_subset_iff.mp subset_closure)
  have eq : closure (g '' V) = closure (g '' T) :=
    (congrArg (fun U => closure (g '' U)) ht.symm).trans (closure_image_closure g.continuous)
  rw [eq, ho.preimage_closure_eq_closure_preimage g.continuous]
  exact closure_minimal sat hv.isClosed

end DistinguishedCategories
