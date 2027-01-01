/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Uniform.Geometry

/-!
# Dimension bounds in a projected fiber

We use the fiber dimension inequality on the image factorization of a closed
subvariety. Under arbitrary field extension a point's dimension can only decrease.
Applying this in a scheme fiber bounds the growth of the locus of a tuple.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K L : Type u} [Field K] [Field L] {A B : Scheme.{u}}

lemma component_dimension_lower [TopologicalSpace.NoetherianSpace A]
    (p : B ⟶ Spec ↧K) [LocallyOfFiniteType p] (f : A ⟶ B) [LocallyOfFiniteType f]
    {S T : Set A} (hs : IsSubvariety S) {y : B} (hy : IsClosed {y})
    (ht : IsComponent T (S ∩ f ⁻¹' {y})) :
    dim S - dim (closure (f '' S)) ≤ dim T := by
  obtain ⟨P, i, hi, hci, hr⟩ := hs.closed_immersion
  have : CompactSpace P := i.isClosedEmbedding.compactSpace
  let g := i ≫ f
  have := integral_image g
  have : LocallyOfFiniteType g.toImage := by
    have : LocallyOfFiniteType (g.toImage ≫ g.imageι) := by
      rw [g.toImage_imageι]
      infer_instance
    exact locallyOfFiniteType_of_comp _ g.imageι
  obtain ⟨b, hb, hby, he, hm⟩ := ht.exists_fiber_generic hs.isClosed
  obtain ⟨x, rfl⟩ := hr.ge hb
  have le := codim_le_of_fiber_generic (g.imageι ≫ p) g.toImage x (by
    intro t ht' h
    apply i.isEmbedding.injective
    refine hm _ (hr.le (Set.mem_range_self t)) (ht'.map i.continuous) ?_
    change g t = g x
    rw [← g.toImage_imageι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h])
  have e : dim (closure (f '' S)) = dim (Set.univ : Set g.image) := by
    rw [← dim_range_of_embedding g.imageι, range_imageι, ← hr, ← Set.range_comp]
    rfl
  have ed : dim S = dim (Set.univ : Set P) := by rw [← hr, dim_range_of_embedding]
  have ey : ptDim (f (i x)) = 0 := by
    rw [hby, ptDim, hy.closure_eq]
    obtain ⟨n, hn, _⟩ := point_dimension p y
    rw [hy.closure_eq] at hn
    have le := hn.ge.trans (topologicalKrullDim_zero_of_discreteTopology _)
    have : n ≤ 0 := by exact_mod_cast le
    rw [dim_of_eq hn]
    omega
  rw [ptDim_preimmersion (f ≫ p) i] at le
  have hnn : 0 ≤ ptDim (g.toImage x) := Int.natCast_nonneg _
  rw [ed, e, he, ← hby, (fiber_locus p f _).2, ey]
  omega

/-- A point on a scalar extension has dimension at most that of its projection. -/
lemma ptDim_pullback_le (p : A ⟶ Spec ↧K) [LocallyOfFiniteType p] (e : Spec ↧L ⟶ Spec ↧K)
    (x : ↥(pullback p e : Scheme.{u})) : ptDim x ≤ ptDim (pullback.fst p e x) := by
  obtain ⟨R, i, hi, ⟨a, ha⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show pullback.fst p e x ∈ ⊤ from trivial)
  let Q := CommRingCat.of (R ⧸ a.asIdeal)
  let j : Spec Q ⟶ Spec R := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk a.asIdeal))
  have hj : Set.range j = closure {a} := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk a.asIdeal)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.closure_singleton (R := R) a).symm
  have : IsClosedImmersion j := by
    apply IsClosedImmersion.spec_of_surjective
    exact Ideal.Quotient.mk_surjective
  let r := j ≫ i
  let k := pullback.lift (pullback.fst (r ≫ p) e ≫ r) (pullback.snd (r ≫ p) e)
    (show _ ≫ p = _ ≫ e by rw [Category.assoc]; exact pullback.condition (f := r ≫ p) (g := e))
  have hx : x ∈ Set.range k := by
    rw [show Set.range k = _ from baseChange_range p e _ r rfl, Set.mem_preimage, ← ha]
    obtain ⟨b, hb⟩ := hj.ge (subset_closure (Set.mem_singleton a))
    exact ⟨b, congrArg i hb⟩
  obtain ⟨b, hb⟩ := hx
  have : LocallyOfFiniteType k := by
    have : LocallyOfFiniteType (k ≫ pullback.snd p e) := by
      rw [show k ≫ pullback.snd p e = _ from pullback.lift_snd ..]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (pullback.snd p e)
  have : Nontrivial Q := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨pullback.fst (r ≫ p) e b⟩
  obtain ⟨n, hn, _⟩ := point_dimension (pullback.snd (r ≫ p) e) b
  obtain ⟨m, hm, _⟩ := point_dimension (i ≫ p) a
  have he : topologicalKrullDim (Spec Q) = m :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      ((affine_locus_dimension R a).symm.trans hm)
  have hle := topologicalKrullDim_subspace_le _ (closure {b})
  rw [hn, krullDim_affine_extension, he] at hle
  rw [← ha, ← ptDim_preimmersion p i, ← hb]
  refine (ptDim_image_le (pullback.snd p e) k b).trans ?_
  rw [ptDim, dim_of_eq hn, ptDim, dim_of_eq hm]
  exact_mod_cast hle

set_option backward.isDefEq.respectTransparency false in
lemma relative_ptDim_le {P T : Scheme.{u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ T} {g : B ⟶ T}
    (h : IsPullback a b f g) [LocallyOfFiniteType f] [LocallyOfFiniteType b]
    (p : T ⟶ Spec ↧K) [LocallyOfFiniteType p] (q : B ⟶ Spec ↧L) [LocallyOfFiniteType q]
    (t : P) : ptDim t - ptDim (b t) ≤ ptDim (a t) - ptDim (f (a t)) := by
  let y := b t
  let r := f.fiberToSpecResidueField (g y)
  let e := Spec.map (g.residueFieldMap y)
  have : LocallyOfFiniteType r :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (T.fromSpecResidueField (g y))))
  have H := isPullback_fiberToSpecResidueField_of_isPullback h y
  let x : b.fiber y := b.asFiber t
  let z := H.isoPullback.hom x
  have le := ptDim_pullback_le (K := ↑(T.residueField (g y))) (L := ↑(B.residueField y)) r e z
  have ez : ptDim x = ptDim z := by
    let i := H.isoPullback.hom.homeomorph
    have he : i '' closure {x} = closure {z} := by
      rw [i.image_closure]
      exact congrArg closure (Set.image_singleton (f := ⇑i) (a := x))
    unfold ptDim dim
    rw [← he, IsHomeomorph.topologicalKrullDim_eq _
      (i.isEmbedding.homeomorphImage (closure {x})).isHomeomorph]
  have ex : b.fiberι y x = t := b.fiberι_asFiber t
  have ea : f.fiberι (g y) (pullback.fst r e z) = a t := by
    have eq : H.isoPullback.hom ≫ pullback.fst r e ≫ f.fiberι (g y) = b.fiberι y ≫ a := by
      rw [← Category.assoc, H.isoPullback_hom_fst]
      exact pullback.lift_fst ..
    exact (congrArg (fun u : b.fiber y ⟶ A => u x) eq).trans (congrArg a ex)
  have d := fiber_point_dimension p f (g y) (pullback.fst r e z)
  have d' := fiber_point_dimension q b y x
  have ey : g y = f (a t) := by
    unfold y
    rw [← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply]
  rw [ea, show ptDim (g y) = ptDim (f (a t)) from congrArg ptDim ey] at d
  rw [ex] at d'
  exact (sub_le_iff_le_add'.mpr d'.le).trans (ez.le.trans (le.trans (le_sub_iff_add_le'.mpr d.ge)))

end DistinguishedCategories
