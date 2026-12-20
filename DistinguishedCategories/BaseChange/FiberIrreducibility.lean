/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.BaseChange.ClosedFibers
public import DistinguishedCategories.BaseChange.AffineExtension

/-!
# Irreducibility of fibers under arbitrary field extension

Descend open neighborhoods to a finitely generated subalgebra and use them to prove that
irreducibility of fibers survives arbitrary field extension.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open CategoryTheory.Limits
open scoped TensorProduct

variable {L : Type u} [Field L] [Algebra K L] (p : X ⟶ Spec ↧K)

def subalgebraTransition (D : Subalgebra K L) :
    pullback p (scalarMap K L) ⟶ pullback p (scalarMap K D) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom D.val.toRingHom))
    (by rw [pullback.condition, Category.assoc, scalarMap, scalarMap, ← Spec.map_comp]; rfl)

/-- A neighborhood of a point can be shrunk to one defined using finitely
many coefficients, without requiring the coefficients to form a field. -/
lemma descend_neighborhood {U : Set ↥(pullback p (scalarMap K L) : Scheme.{u})}
    (hu : IsOpen U) {x} (hx : x ∈ U) :
    ∃ s : Set L, s.Finite ∧ ∀ D : Subalgebra K L, s ⊆ D →
      ∃ V, IsOpen V ∧ subalgebraTransition p D x ∈ V ∧ subalgebraTransition p D ⁻¹' V ⊆ U := by
  obtain ⟨A, i, hi, hx', _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show pullback.fst p (scalarMap K L) x ∈ ⊤ from trivial)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (i ≫ p)
  let _ := φ.hom.toAlgebra
  have he : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)) := hφ.symm
  let b := scalarChart L p i he
  have hb : x ∈ Set.range b := by rw [range_scalarChart]; exact hx'
  obtain ⟨z, rfl⟩ := hb
  obtain ⟨_, ⟨r, rfl⟩, hz, hr⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show z ∈ b ⁻¹' U from hx) (hu.preimage b.continuous)
  obtain ⟨s, hs, hd⟩ := tensor_subalgebra_coefficients r
  refine ⟨s, hs, fun D hD => ?_⟩
  obtain ⟨a, rfl⟩ := hd D hD
  let c := scalarChart D p i he
  let f := (Algebra.TensorProduct.map (AlgHom.id K A) D.val).toRingHom
  let j := Spec.map (CommRingCat.ofHom f)
  have hc (w) : subalgebraTransition p D (b w) = c (j w) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun m : Spec ↧(A ⊗[K] L) ⟶ pullback p (scalarMap K D) => m w)
      (scalarChart_map L p i he D _ (pullback.lift_fst ..) (pullback.lift_snd ..))
  let W : Set ↥(Spec ↧(A ⊗[K] D)) := (PrimeSpectrum.basicOpen a).carrier
  have hw : IsOpen W := (PrimeSpectrum.basicOpen a).isOpen
  refine ⟨c '' W, c.isOpenEmbedding.isOpenMap W hw, ?_, ?_⟩
  · rw [hc]
    exact ⟨j z, hz, rfl⟩
  · rintro t ⟨v, hv, hvt⟩
    have ht : t ∈ Set.range b := by
      have h : subalgebraTransition p D t ∈ Set.range c := ⟨v, hvt⟩
      rw [range_scalarChart, Set.mem_preimage, ← Scheme.Hom.comp_apply, subalgebraTransition,
        pullback.lift_fst] at h
      rw [range_scalarChart]
      exact h
    obtain ⟨w, rfl⟩ := ht
    rw [hc] at hvt
    obtain rfl := c.isOpenEmbedding.injective hvt
    exact hr hv

variable (r : Y ⟶ Spec ↧K) (f : X ⟶ Y)

lemma cartesian_of_projections {T : Scheme.{u}} (q : T ⟶ Spec ↧K)
    (g : pullback p q ⟶ pullback r q) (e : f ≫ r = p)
    (hf : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f)
    (hg : g ≫ pullback.snd _ _ = pullback.snd _ _) :
    IsPullback (pullback.fst p q) g f (pullback.fst r q) := by
  apply IsPullback.flip
  refine IsPullback.of_right ?_ hf (IsPullback.of_hasPullback r q).flip
  rw [hg, e]
  exact (IsPullback.of_hasPullback p q).flip

/-- Descend two open witnesses to a finite type base and lift a common point
back to the specified fiber using a cartesian square. -/
lemma fiber_preirreducible_extension [IsAlgClosed K] [LocallyOfFiniteType p]
    [LocallyOfFiniteType r] [CompactSpace X] [CompactSpace Y]
    (g : pullback p (scalarMap K L) ⟶ pullback r (scalarMap K L)) (e : f ≫ r = p)
    (hf : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f)
    (hg : g ≫ pullback.snd _ _ = pullback.snd _ _)
    (h : ∀ y, IsPreirreducible (f ⁻¹' {y})) (b : ↥(pullback r (scalarMap K L) : Scheme.{u})) :
    IsPreirreducible (g ⁻¹' {b}) := by
  rintro U V hu hv ⟨x, hx, hux⟩ ⟨y, hy, hvy⟩
  obtain ⟨s, hs, hs'⟩ := descend_neighborhood p hu hux
  obtain ⟨t, ht, ht'⟩ := descend_neighborhood p hv hvy
  let D := Algebra.adjoin K (s ∪ t)
  have hD : s ∪ t ⊆ D := Algebra.subset_adjoin
  have hft : Algebra.FiniteType K D := Algebra.FiniteType.adjoin_of_finite (hs.union ht)
  have : LocallyOfFiniteType (scalarMap K D) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr hft)
  obtain ⟨A, ha, hax, hau⟩ := hs' D (Set.subset_union_left.trans hD)
  obtain ⟨B, hb, hby, hbv⟩ := ht' D (Set.subset_union_right.trans hD)
  let q := scalarMap K D
  let k := pullback.lift (pullback.fst p q ≫ f) (pullback.snd p q)
    (show (_ ≫ f) ≫ r = _ ≫ q by rw [Category.assoc, e, pullback.condition])
  have cart : IsPullback (subalgebraTransition p D) g k (subalgebraTransition r D) := by
    refine IsPullback.of_right ?_ ?_ (cartesian_of_projections p r f q k e
      (pullback.lift_fst ..) (pullback.lift_snd ..))
    · rw [subalgebraTransition, subalgebraTransition, pullback.lift_fst, pullback.lift_fst]
      exact cartesian_of_projections p r f _ g e hf hg
    · apply pullback.hom_ext
      · unfold k q
        rw [Category.assoc, pullback.lift_fst, Category.assoc, subalgebraTransition,
          subalgebraTransition, pullback.lift_fst_assoc, pullback.lift_fst, hf]
      · unfold k q
        rw [Category.assoc, pullback.lift_snd, Category.assoc, subalgebraTransition,
          subalgebraTransition, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, hg]
  have mem (a) (ha : g a = b) : k (subalgebraTransition p D a) = subalgebraTransition r D b := by
    rw [← Scheme.Hom.comp_apply, cart.w, Scheme.Hom.comp_apply, ha]
  obtain ⟨z, hz, hza, hzb⟩ := fiber_over_finite_base p q r f k
    (pullback.lift_fst ..) (pullback.lift_snd ..) h (subalgebraTransition r D b) A B ha hb
    ⟨_, mem x hx, hax⟩ ⟨_, mem y hy, hby⟩
  obtain ⟨w, hw, hw'⟩ := Scheme.exists_preimage_of_isPullback cart z b hz
  exact ⟨w, hw', hau (show subalgebraTransition p D w ∈ A by rwa [hw]),
    hbv (show subalgebraTransition p D w ∈ B by rwa [hw])⟩

end DistinguishedCategories
