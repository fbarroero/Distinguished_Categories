/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.FiberLowerBound

/-!
# Generic smoothness and relative point dimension in characteristic zero

Construct smooth pieces in characteristic zero and control relative dimension on them for the
dense-open fiber dimension theorem.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DistinguishedCategories

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

open TopologicalSpace

/-- A set with dense image contains an irreducible subset with dense image. -/
lemma exists_irreducible_dense_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [NoetherianSpace A] [IrreducibleSpace B] (f : A → B) (S : Set A)
    (h : closure (f '' S) = Set.univ) :
    ∃ T ⊆ S, IsIrreducible T ∧ closure (f '' T) = Set.univ := by
  obtain ⟨W, hw, hm⟩ := WellFoundedLT.exists_minimal inferInstance
    {W : Closeds A | closure (f '' (S ∩ W)) = Set.univ} ⟨⊤, by simpa using h⟩
  let T := S ∩ (W : Set A)
  change closure (f '' T) = Set.univ at hw
  refine ⟨T, Set.inter_subset_left, ⟨?_, ?_⟩, hw⟩
  · by_contra! he
    simp [he] at hw
    exact Set.univ_nonempty.ne_empty hw.symm
  · by_contra hi
    simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hi
    obtain ⟨U, V, hu, hv, he, hU, hV⟩ := hi
    have aux (Z : Set A) (hz : IsClosed Z) (hs : ¬ T ⊆ Z)
        (he : Set.univ ⊆ closure (f '' (T ∩ Z))) : False := by
      have hh : W ≤ (⟨W ∩ Z, W.isClosed.inter hz⟩ : Closeds A) := by
        apply hm _ Set.inter_subset_left
        change closure (f '' (S ∩ ((W : Set A) ∩ Z))) = Set.univ
        rw [← Set.inter_assoc]
        exact Set.univ_subset_iff.mp he
      exact hs ((Set.inter_subset_right.trans hh).trans Set.inter_subset_right)
    have eq : T = (T ∩ U) ∪ (T ∩ V) := by
      rw [← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left he]
    rw [eq, Set.image_union, closure_union] at hw
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ B).isPreirreducible _ _ isClosed_closure isClosed_closure
      hw.ge).elim (aux U hu hU) (aux V hv hV)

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


/-- An affine piece of the reduced closure of an irreducible set. -/
lemma exists_integral_piece {T : Set X} (ht : IsIrreducible T) :
    ∃ (Z : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral Z) (k : Z ⟶ X),
      IsImmersion k ∧ k (genericPoint Z) = ht.genericPoint ∧
        genericPoint Z ∈ closure (k ⁻¹' T) := by
  let w := ht.genericPoint
  have hw := ht.isGenericPoint_genericPoint_closure
  obtain ⟨R, i, hi, ⟨a, ha⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show w ∈ ⊤ from trivial)
  let Z := Spec ↧(R ⧸ a.asIdeal)
  let j : Z ⟶ Spec R := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk a.asIdeal))
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : a.asIdeal.IsPrime := a.isPrime
  have : AlgebraicGeometry.IsIntegral Z := (affine_isIntegral_iff _).mpr
    (Ideal.Quotient.isDomain a.asIdeal)
  let k := j ≫ i
  have hj : Set.range j = closure {a} := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk a.asIdeal)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.closure_singleton (R := R) a).symm
  have hr : Set.range k = closure T ∩ Set.range i := by
    change Set.range (i ∘ j) = _
    rw [Set.range_comp, hj, i.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton, ha, hw.def, Set.image_preimage_eq_inter_range]
  have eg : k (genericPoint Z) = w := by
    have hg := (genericPoint_spec Z).image k.continuous
    rw [Set.image_univ, hr] at hg
    apply hg.eq
    exact Set.Subset.antisymm (closure_mono (Set.singleton_subset_iff.mpr ⟨hw.mem, a, ha⟩))
      ((closure_minimal Set.inter_subset_left isClosed_closure).trans_eq hw.def.symm)
  refine ⟨Z, inferInstance, k, inferInstance, eg, ?_⟩
  rw [k.isEmbedding.closure_eq_preimage_closure_image, Set.image_preimage_eq_inter_range,
    hr, Set.mem_preimage, eg]
  have he : T ∩ (closure T ∩ Set.range i) = T ∩ Set.range i := by
    rw [← Set.inter_assoc, Set.inter_eq_self_of_subset_left subset_closure]
  rw [he]
  exact mem_closure_iff.mpr fun U hU hu => by
    obtain ⟨x, ⟨hx, hx'⟩, hxt⟩ := mem_closure_iff.mp hw.mem _
      (hU.inter i.isOpenEmbedding.isOpen_range)
      ⟨hu, a, ha⟩
    exact ⟨x, hx, hxt, hx'⟩


/-- Any set with dense image meets a smooth piece over the target. -/
lemma exists_smooth_piece [NoetherianSpace X] (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (S : Set X) (h : closure (f '' S) = Set.univ) :
    ∃ (Z : Scheme.{u}) (l : Z ⟶ X), IsImmersion l ∧ Smooth (l ≫ f) ∧
      ∃ x, l x ∈ S := by
  obtain ⟨T, hs, ht, hd⟩ := exists_irreducible_dense_image f S h
  obtain ⟨Z, hz, k, hk, eg, hc⟩ := exists_integral_piece ht
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hg : (k ≫ f) (genericPoint Z) = genericPoint Y := by
    rw [Scheme.Hom.comp_apply, eg]
    have hi := ht.isGenericPoint_genericPoint_closure.image f.continuous
    rw [closure_image_closure f.continuous, hd] at hi
    exact hi.eq (genericPoint_spec Y)
  have he := generic_smooth p (k ≫ f) hg
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp hc _ (k ≫ f).smoothLocus.isOpen he
  refine ⟨_, (k ≫ f).smoothLocus.ι ≫ k, inferInstance, ?_, ⟨x, hx⟩, hs hx'⟩
  rw [Category.assoc]
  exact smooth_on_locus _

variable [AlgebraicGeometry.IsIntegral X]

lemma relative_dimension_bound [NoetherianSpace X] (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] :
    ∃ U : Set Y, IsOpen U ∧ genericPoint Y ∈ U ∧ ∀ x : X, f x ∈ U →
      ptDim x - ptDim (f x) ≤ dim (Set.univ : Set X) - dim (Set.univ : Set Y) := by
  let S := {x : X | dim (Set.univ : Set X) - dim (Set.univ : Set Y) < ptDim x - ptDim (f x)}
  refine ⟨(closure (f '' S))ᶜ, isClosed_closure.isOpen_compl, ?_,
    fun x hx => le_of_not_gt fun he => hx (subset_closure ⟨x, he, rfl⟩)⟩
  intro hg
  have he := Set.univ_subset_iff.mp
    (((genericPoint_spec Y).mem_closed_set_iff isClosed_closure).mp hg)
  obtain ⟨Z, l, hl, hsm, x, hx⟩ := exists_smooth_piece p f S he
  obtain ⟨t, _, _, h⟩ := smooth_dimensionLifts p (l ≫ f) x (genericPoint Y)
    ((genericPoint_spec Y).specializes trivial)
  rw [ptDim_preimmersion (f ≫ p) l x, ptDim_preimmersion (f ≫ p) l t,
    Scheme.Hom.comp_apply, ptDim_generic (genericPoint_spec Y)] at h
  have le := ptDim_mono (f ≫ p) ((genericPoint_spec X).specializes (Set.mem_univ (l t)))
  rw [ptDim_generic (genericPoint_spec X)] at le
  exact not_lt_of_ge (h.trans (sub_le_sub le le_rfl)) hx


lemma open_in_range (p : Y ⟶ Spec ↧K) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f] :
    ∃ U : Set Y, IsOpen U ∧ genericPoint Y ∈ U ∧ U ⊆ Set.range f := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hg := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, denseRange_iff_closure_range.mp ((isDominant_iff f).mp inferInstance)] at hg
  have he := hg.eq (genericPoint_spec Y)
  have hs := generic_smooth p f he
  have := smooth_on_locus f
  refine ⟨_, (f.smoothLocus.ι ≫ f).isOpenMap.isOpen_range, ⟨⟨_, hs⟩, he⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, Scheme.Hom.comp_apply _ _ _ |>.symm⟩

end DistinguishedCategories
