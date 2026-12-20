/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Sigma.SigmaSpecial

/-!
# Images, inverse images and enlargement of Σ-special subvarieties

Prove the image and inverse-image assertions of Proposition 5.11 and show that a weakly
special enlargement of a Σ-special subvariety is Σ-special under (A5).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {x : Point F X} {S : Set (F.obj Y).left} {T : Set (F.obj Z).left}

/-- Proposition 5.11(1) for Σ-special subvarieties. -/
theorem IsSigmaSpecial.image (h : IsSigmaSpecial F (sigmaOrbit F x) S) (f : Y ⟶ Z) :
    IsSigmaSpecial F (sigmaOrbit F x) ((F.map f).left '' S) := by
  have hi := (h.isWeaklySpecial.image f).1.isIrreducible
  obtain ⟨A, a, ha, rfl⟩ := h.presentation
  apply IsSigmaSpecial.of_image (A.projection ≫ f) A.index ha hi
  rw [F.map_comp, Over.comp_left, FiberFamily.member, Set.image_image]
  rfl

/-- Proposition 5.11(1) for point-special subvarieties. -/
theorem IsSigmaPointSpecial.image (h : IsSigmaPointSpecial F (sigmaOrbit F x Y) S)
    (f : Y ⟶ Z) : IsSigmaPointSpecial F (sigmaOrbit F x Z) ((F.map f).left '' S) := by
  obtain ⟨hs, y, hy, hym⟩ := h
  exact ⟨hs.image f, _, mapPoint_mem_sigmaOrbit hy f, y.val, hym, rfl⟩

/-- A point over a Σ-special subvariety lies on a Σ-special piece of its inverse image. -/
lemma IsSigmaSpecial.preimage_through (h : IsSigmaSpecial F (sigmaOrbit F x) T)
    (f : Y ⟶ Z) {y} (hy : (F.map f).left y ∈ T) :
    ∃ U, IsSigmaSpecial F (sigmaOrbit F x) U ∧ y ∈ U ∧ U ⊆ (F.map f).left ⁻¹' T := by
  obtain ⟨A, a, ha, rfl⟩ := h.presentation
  obtain ⟨v, hv, he⟩ := hy
  obtain ⟨W, p, q, w, hp, hq, eq⟩ := exists_span F f A.projection _ v he.symm
  obtain ⟨B, b, hb, hi, hm, hsub⟩ := sigma_piece_through p (q ≫ A.index) ha
    ⟨w, by rw [Set.mem_preimage, map_comp_apply, hq]; exact hv, hp⟩
  have hle' : B.member F b ⊆ (F.map f).left ⁻¹' A.member F a := by
    intro t ht
    obtain ⟨s, hsq, rfl⟩ := hsub ht
    refine ⟨(F.map q).left s, ?_, ?_⟩
    · rw [Set.mem_preimage, ← map_comp_apply]; exact hsq
    · rw [← map_comp_apply, ← map_comp_apply, eq]
  exact ⟨_, IsSigmaSpecial.of_image B.projection B.index hb hi rfl, hm, hle'⟩

/-- Proposition 5.11(3). All components of the inverse image are Σ-special. -/
theorem IsSigmaSpecial.preimage_component (h : IsSigmaSpecial F (sigmaOrbit F x) T)
    (f : Y ⟶ Z) (hc : IsComponent S ((F.map f).left ⁻¹' T)) :
    IsSigmaSpecial F (sigmaOrbit F x) S := by
  have hs := (h.isWeaklySpecial.preimage_component f hc).1
  have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  obtain ⟨U, hu, hm, hsub⟩ := h.preimage_through f (hc.1.2 hg.mem)
  have he := (hg.mem_closed_set_iff hu.isWeaklySpecial.1.isClosed).mp hm
  rwa [Set.Subset.antisymm he (hc.2 ⟨hu.isWeaklySpecial.1.isIrreducible, hsub⟩ he)]

/-- Proposition 5.11(3). An equal-dimensional component maps onto the
point-special target when the map has finite fibers. -/
theorem IsSigmaPointSpecial.preimage_component (h : IsSigmaPointSpecial F (sigmaOrbit F x Z) T)
    (f : Y ⟶ Z) (hf : HasFiniteFibers (F.map f).left)
    (hc : IsComponent S ((F.map f).left ⁻¹' T)) (hd : dim S = dim T) :
    IsSigmaPointSpecial F (sigmaOrbit F x Y) S := by
  obtain ⟨ht, z, hz, hzt⟩ := h
  have hs := ht.preimage_component f hc
  have hi := (hs.image f).1
  have hd' := hf.dim_imageClosure (F.obj Z).hom hs.1
  rw [hi.isClosed.closure_eq, hd] at hd'
  have he : T ⊆ (F.map f).left '' S := by
    by_contra hn
    exact (dim_strict (F.obj Z).hom hi ht.1 ⟨Set.image_subset_iff.mpr hc.1.2, hn⟩).ne hd'
  obtain ⟨y, hy, hyz⟩ := he hzt
  let v : Point F Y := ⟨y, hf.isClosed_of_apply _ (by rw [hyz]; exact z.property)⟩
  refine ⟨hs, v, (mem_sigmaOrbit_mapPoint_iff x f hf v).mp ?_, hy⟩
  rwa [show mapPoint F f v = z from Subtype.ext hyz]

/-- Over the generic point of a closed irreducible set, each lift by a
finite-fiber morphism generates an entire component of the inverse image. -/
lemma component_of_generic_lift (f : Y ⟶ Z) (hf : HasFiniteFibers (F.map f).left)
    {y} (ht : IsSubvariety T) (hg : IsGenericPoint ((F.map f).left y) T) :
    IsComponent (closure {y}) ((F.map f).left ⁻¹' T) := by
  have hcl := ht.isClosed.preimage (F.map f).left.continuous
  refine ⟨⟨isIrreducible_singleton.closure,
    closure_minimal (Set.singleton_subset_iff.mpr hg.mem) hcl⟩, fun U hu hle => ?_⟩
  have h := hu.1.isGenericPoint_genericPoint_closure
  have hs := h.specializes (subset_closure (hle (subset_closure (Set.mem_singleton y))))
  have he := (hs.map (F.map f).left.continuous).antisymm
    (hg.specializes (closure_minimal hu.2 hcl h.mem))
  have eq := hf.eq_of_specializes f hs he.eq
  exact subset_closure.trans (h.def.ge.trans (by rw [eq]))

/-- Corollary 5.12 with the hypothesis of Remark 5.9. Lift the generic
point inside a fiber presenting the larger weakly special subvariety. -/
theorem IsSigmaSpecial.of_subset {V : Set (F.obj Y).left}
    (h : IsSigmaSpecial F (sigmaOrbit F x) S) (hv : IsWeaklySpecial F V) (hle : S ⊆ V)
    (hp : HasFinitePresentations F) : IsSigmaSpecial F (sigmaOrbit F x) V := by
  obtain ⟨A, t, ha, rfl⟩ := hp hv
  have hs := h.isWeaklySpecial.1
  have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  obtain ⟨y, hy, he⟩ := hle hg.mem
  have hc := component_of_generic_lift A.projection ha hs (y := y) (by rwa [he])
  have hi := (h.preimage_component A.projection hc).image A.index
  have eq : (F.map A.index).left '' closure {y} = {t.val} := by
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr (closure_minimal
      (Set.singleton_subset_iff.mpr hy) ((show IsClosed {t.val} from t.property).preimage
        (F.map A.index).left.continuous)))
      (Set.singleton_subset_iff.mpr ⟨y, subset_closure rfl, hy⟩)
  rw [eq] at hi
  exact IsSigmaSpecial.of_image A.projection A.index ((isSigmaSpecialPoint_iff x t).mp hi)
    hv.1.isIrreducible rfl

/-- Corollary 5.12. A weakly special enlargement of a Σ-special subvariety
is Σ-special under (A5). -/
theorem IsSigmaSpecial.enlarge [WeakFiniteness F] {V : Set (F.obj Y).left}
    (h : IsSigmaSpecial F (sigmaOrbit F x) S) (hv : IsWeaklySpecial F V) (hle : S ⊆ V) :
    IsSigmaSpecial F (sigmaOrbit F x) V :=
  h.of_subset hv hle finitePresentations_of_weakFiniteness

end DistinguishedCategories
