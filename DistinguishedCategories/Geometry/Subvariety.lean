/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.FiberDimension

/-!
# Strict dimension inequalities and finite decompositions of closed subsets

Prove strict dimension growth under proper inclusion and give finite covers by irreducible
closed subsets in Noetherian spaces.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open TopologicalSpace

lemma ptDim_strict (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] {x y : X}
    (h : x ⤳ y) (hne : x ≠ y) : ptDim y < ptDim x := by
  obtain ⟨R, i, hi, ⟨b, rfl⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show y ∈ ⊤ from trivial)
  obtain ⟨a, rfl⟩ := h.mem_open i.isOpenEmbedding.isOpen_range (Set.mem_range_self b)
  have hab : @LT.lt (PrimeSpectrum R) _ a b := by
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr ?_)
      (fun he => hne (congrArg i he))
    change (a : Spec R) ⤳ b
    rw [specializes_iff_mem_closure, i.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton]
    exact specializes_iff_mem_closure.mp h
  obtain ⟨m, hm, _⟩ := point_dimension (i ≫ p) a
  obtain ⟨n, hn, _⟩ := point_dimension (i ≫ p) b
  have aux (c : Spec R) :
      topologicalKrullDim (closure {c}) = ↑(Order.coheight (α := PrimeSpectrum R) c) :=
    (affine_locus_dimension R c).trans (quotient_dim_eq_coheight c)
  have le : (n : WithBot ℕ∞) + 1 ≤ m := by
    rw [← hn, ← hm, aux b, aux a, ← WithBot.coe_one, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr (Order.coheight_add_one_le hab)
  have hnm : n + 1 ≤ m := by exact_mod_cast le
  rw [← ptDim_preimmersion p i, ← ptDim_preimmersion p i, ptDim, ptDim,
    dim_of_eq hn, dim_of_eq hm]
  omega

lemma dim_strict (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] {S T : Set X}
    (hs : IsSubvariety S) (ht : IsSubvariety T) (h : S ⊂ T) : dim S < dim T := by
  have a := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  have b := ht.isIrreducible.isGenericPoint_genericPoint ht.isClosed
  rw [← ptDim_generic a, ← ptDim_generic b]
  exact ptDim_strict p (b.specializes (h.1 a.mem)) fun e =>
    h.2 (by rw [← b.def, e, a.def])

/-- Finitely many subvarieties suffice to contain every irreducible closed subset
of a closed set. -/
lemma finite_subvariety_cover [NoetherianSpace X] {S : Set X} (hs : IsClosed S) :
    ∃ C : Set (Set X), C.Finite ∧ (∀ T ∈ C, IsSubvariety T ∧ T ⊆ S) ∧
      ∀ W, IsSubvariety W → W ⊆ S → ∃ T ∈ C, W ⊆ T := by
  obtain ⟨C, hc, hcl, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  refine ⟨C, hc, fun T ht => ⟨⟨hcl T ht, hir T ht⟩, (Set.subset_sUnion_of_mem ht).trans_eq he.symm⟩,
    fun W hw hws => ?_⟩
  have hg := hw.isIrreducible.isGenericPoint_genericPoint hw.isClosed
  obtain ⟨T, ht, hx⟩ := Set.mem_sUnion.mp ((hws.trans_eq he) hg.mem)
  exact ⟨T, ht, (hg.mem_closed_set_iff (hcl T ht)).mp hx⟩

lemma finite_components [NoetherianSpace X] {S : Set X} (hs : IsClosed S) :
    {W | IsComponent W S}.Finite := by
  obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover hs
  refine hc.subset fun W (hw : IsComponent W S) => ?_
  obtain ⟨T, ht, hwt⟩ := he W (hw.isSubvariety hs) hw.1.2
  obtain ⟨hT, hts⟩ := hcl T ht
  rwa [Set.Subset.antisymm hwt (hw.2 ⟨hT.isIrreducible, hts⟩ hwt)]

end DistinguishedCategories
