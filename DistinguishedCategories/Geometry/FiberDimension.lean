/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Geometry.GenericSmooth

/-!
# The fiber dimension theorem over a dense open (Theorem 7.3(2))

Find a dense open in the target over which the fiber components have the expected dimension in
characteristic zero.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- A bound on point dimensions bounds the dimension of a possibly reducible scheme. -/
lemma dimension_le_of_ptDim (p : X ⟶ Spec ↧K) [LocallyOfFiniteType p] (n : ℕ)
    (h : ∀ x : X, ptDim x ≤ n) : topologicalKrullDim X ≤ n := by
  refine dimension_le_of_charts n fun x => ?_
  obtain ⟨R, i, hi, hx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ ⊤ from trivial)
  refine ⟨_, _, i, i.isOpenEmbedding, hx, ?_⟩
  change topologicalKrullDim (PrimeSpectrum R) ≤ n
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim,
    Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun a => ?_
  obtain ⟨m, hm, _⟩ := point_dimension (i ≫ p) a
  have he := (ptDim_preimmersion p i a).le.trans (h (i a))
  have hmn : (m : ℤ) ≤ n := (dim_of_eq hm).symm.le.trans he
  rw [← quotient_dim_eq_coheight]
  refine ((affine_locus_dimension R a).symm.trans hm).le.trans ?_
  exact_mod_cast hmn

lemma exists_maximal_generalization (x : X) :
    ∃ b : X, b ⤳ x ∧ ∀ t, t ⤳ b → t = b := by
  have hi := irreducibleComponent_mem_irreducibleComponents x
  have hg := hi.1.isGenericPoint_genericPoint isClosed_irreducibleComponent
  refine ⟨_, hg.specializes mem_irreducibleComponent, fun t ht => ?_⟩
  have he : closure {t} ⊆ irreducibleComponent x :=
    hi.2 isIrreducible_singleton.closure (hg.def.symm.le.trans ht.closure_subset)
  exact (isGenericPoint_closure (x := t)).eq (show IsGenericPoint _ (closure {t}) from
    Set.Subset.antisymm ht.closure_subset (he.trans hg.def.symm.le))

lemma exists_fiber_generic (f : X ⟶ Y) {y : Y} (hy : y ∈ Set.range f) :
    ∃ b : f.fiber y, ∀ t : X, t ⤳ f.fiberι y b → f t = f (f.fiberι y b) → t = f.fiberι y b := by
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨b, _, hm⟩ := exists_maximal_generalization (f.asFiber x)
  refine ⟨b, fun t ht he => ?_⟩
  have hb : f (f.fiberι (f x) b) = f x := (f.fiberHomeo (f x) b).property
  obtain ⟨z, rfl⟩ := (show t ∈ Set.range (f.fiberι (f x)) by
    rw [Scheme.Hom.range_fiberι]
    exact he.trans hb)
  refine congrArg (f.fiberι (f x)) (hm z ?_)
  rw [specializes_iff_mem_closure, (f.fiberι (f x)).isEmbedding.closure_eq_preimage_closure_image,
    Set.image_singleton]
  exact specializes_iff_mem_closure.mp ht

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

lemma fiber_dim_of_bound (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] {y : Y} (hy : y ∈ Set.range f)
    (h : ∀ x : X, f x = y →
      ptDim x - ptDim (f x) ≤ dim (Set.univ : Set X) - dim (Set.univ : Set Y)) :
    dim (f ⁻¹' {y}) = dim (Set.univ : Set X) - dim (Set.univ : Set Y) := by
  have hfib : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField y)))
  have eq (a : f.fiber y) : f (f.fiberι y a) = y := (f.fiberHomeo y a).property
  have le (a : f.fiber y) : ptDim a ≤ dim (Set.univ : Set X) - dim (Set.univ : Set Y) := by
    have hu := h _ (eq a)
    rw [eq, fiber_point_dimension p] at hu
    omega
  obtain ⟨b, hb⟩ := exists_fiber_generic f hy
  have hl := codim_le_of_fiber_generic p f _ hb
  rw [eq, fiber_point_dimension p] at hl
  obtain ⟨n, hn, _⟩ := point_dimension (K := ↑(Y.residueField y))
    (f.fiberToSpecResidueField y) b
  have he : ptDim b = n := dim_of_eq hn
  have hd : (n : ℤ) = dim (Set.univ : Set X) - dim (Set.univ : Set Y) := by
    specialize le b
    omega
  have hx : topologicalKrullDim (f ⁻¹' {y}) = n := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo y).isHomeomorph]
    apply le_antisymm
    · exact dimension_le_of_ptDim (K := ↑(Y.residueField y)) (f.fiberToSpecResidueField y) n
        (fun a => (le a).trans_eq hd.symm)
    · exact hn.ge.trans (topologicalKrullDim_subspace_le _ (closure {b}))
  exact (dim_of_eq hx).trans hd

/-- Theorem 7.3(2). In characteristic zero a dominant morphism has fibers of the
expected dimension over a dense open subset of the target contained in its image. -/
theorem fiber_dimension_on_dense_open [CharZero K] [TopologicalSpace.NoetherianSpace X]
    (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsDominant f] :
    ∃ U : Set Y, IsOpen U ∧ Dense U ∧ U ⊆ Set.range f ∧
      ∀ y ∈ U, dim (f ⁻¹' {y}) = dim (Set.univ : Set X) - dim (Set.univ : Set Y) := by
  obtain ⟨U, hu, hg, hr⟩ := open_in_range p f
  obtain ⟨V, hv, hh, hb⟩ := relative_dimension_bound p f
  refine ⟨U ∩ V, hu.inter hv, ?_, Set.inter_subset_left.trans hr, fun y hy =>
    fiber_dim_of_bound p f (hr hy.1) fun x he => hb x (he.symm ▸ hy.2)⟩
  rw [dense_iff_closure_eq, ← Set.univ_subset_iff, ← genericPoint_closure Y]
  exact closure_mono (Set.singleton_subset_iff.mpr ⟨hg, hh⟩)

end DistinguishedCategories
