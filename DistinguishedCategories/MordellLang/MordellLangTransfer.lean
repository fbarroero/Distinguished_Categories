/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.MordellLang.MordellLang

/-!
# Transfer of strong Mordell–Lang (Lemma 7.13 of the second paper)

Pull strong Mordell–Lang back along a map with finite fibers at a fixed dimension bound.
Descend it along a surjection when it holds in every dimension on the source.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {x : Point F X} {m : ℕ}

/-- The first part of Lemma 7.13 preserves the dimension bound. -/
theorem SML.of_finiteFibers (h : SML F x Z m) (f : Y ⟶ Z)
    (hf : HasFiniteFibers (F.map f).left) : SML F x Y m := by
  intro V hv hm
  let g := (F.map f).left
  suffices aux : ∀ T : TopologicalSpace.Closeds (F.obj Y).left,
      IsSubvariety (T : Set (F.obj Y).left) → dim (T : Set (F.obj Y).left) ≤ m →
      (maximalSigmaSpecial F x (T : Set (F.obj Y).left)).Finite from aux ⟨V, hv.isClosed⟩ hv hm
  intro T
  induction T using WellFoundedLT.induction with
  | ind T ih =>
    intro ht hd
    let B := closure (g '' (T : Set (F.obj Y).left))
    have hb : IsSubvariety B := ht.imageClosure g
    by_cases hs : IsSigmaSpecial F (sigmaOrbit F x) B
    · have hg := ht.isIrreducible.isGenericPoint_genericPoint ht.isClosed
      have hc := component_of_generic_lift f hf hb (hg.image g.continuous)
      rw [hg.def] at hc
      have hT := hs.preimage_component f hc
      exact (Set.finite_singleton (T : Set (F.obj Y).left)).subset fun S hS =>
        Set.Subset.antisymm hS.1.2 (hS.2 ⟨hT, Set.Subset.rfl⟩ hS.1.2)
    have hall : (⋃ U ∈ maximalSigmaSpecial F x B,
        {S ∈ maximalSigmaSpecial F x (T : Set (F.obj Y).left) | S ⊆ g ⁻¹' U}).Finite := by
      have he := hf.dim_imageClosure (F.obj Z).hom ht
      refine (h B hb (he.le.trans hd)).biUnion fun U hu => ?_
      have hc := hu.1.1.isWeaklySpecial.1.isClosed
      refine finite_maximal_in_closed ht ?_ (hc.preimage g.continuous) ?_
      · intro A ha hle
        exact ih ⟨A, ha.isClosed⟩ hle ha ((dim_mono (F.obj Y).hom ha ht hle.1).trans hd)
      · intro hle
        exact hs ((Set.Subset.antisymm hu.1.2
          (closure_minimal (Set.image_subset_iff.mpr hle) hc)) ▸ hu.1.1)
    refine hall.subset fun S hS => ?_
    obtain ⟨U, hu, hsu⟩ := exists_maximal_sigmaSpecial hb (hS.1.1.image f)
      ((Set.image_mono hS.1.2).trans subset_closure)
    exact Set.mem_biUnion hu ⟨hS, Set.image_subset_iff.mp hsu⟩

/-- The second part of Lemma 7.13. Lift the generic point of a maximal
Σ-special subvariety, then enlarge its lift inside a component upstairs. -/
theorem SML.of_surjective (h : ∀ m, SML F x Y m) (f : Y ⟶ Z)
    [Surjective (F.map f).left] (m : ℕ) : SML F x Z m := by
  intro V hv _
  let g := (F.map f).left
  obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover (hv.isClosed.preimage g.continuous)
  have hall : (⋃ U ∈ C, maximalSigmaSpecial F x U).Finite :=
    hc.biUnion fun U hu => h (dim U).toNat U (hcl U hu).1 (by omega)
  refine (hall.image (fun U => g '' U)).subset fun S hs => ?_
  have hS := hs.1.1.isWeaklySpecial.1
  have hg := hS.isIrreducible.isGenericPoint_genericPoint hS.isClosed
  obtain ⟨y, hy⟩ := g.surjective hS.isIrreducible.genericPoint
  obtain ⟨W, hw, hyw, hwS⟩ := hs.1.1.preimage_through f
    (show g y ∈ S from hy.symm ▸ hg.mem)
  obtain ⟨U, hu, hwu⟩ := he W hw.isWeaklySpecial.1 (hwS.trans (Set.preimage_mono hs.1.2))
  obtain ⟨T, ht, hwt⟩ := exists_maximal_sigmaSpecial (hcl U hu).1 hw hwu
  have ht' := ht.1.1.image f
  have hle : S ⊆ g '' T :=
    (hg.mem_closed_set_iff ht'.isWeaklySpecial.1.isClosed).mp ⟨y, hwt hyw, hy⟩
  exact ⟨T, Set.mem_biUnion hu ht, Set.Subset.antisymm
    (hs.2 ⟨ht', Set.image_subset_iff.mpr (ht.1.2.trans (hcl U hu).2)⟩ hle) hle⟩

/-- Lemma 7.13 for the two maps of a family as in Lemma 7.12. -/
theorem SML.family (h : ∀ m, SML F x Z m) (A : FiberFamily Z)
    (hf : HasFiniteFibers (F.map A.projection).left) [Surjective (F.map A.index).left] :
    (∀ m, SML F x A.source m) ∧ ∀ m, SML F x A.parameter m := by
  have h' := fun m => (h m).of_finiteFibers A.projection hf
  exact ⟨h', SML.of_surjective h' A.index⟩

end DistinguishedCategories
