/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.MordellLang.SigmaOptimal

/-!
# Lifting Σ-optimal subvarieties in a family

Prove the weak-defect versions of the image and lifting results. Use the finite-fiber
projection in (A5) to lift Σ-optimal subvarieties without changing their weak defect.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {V W : Set (F.obj X).left}

theorem weakDefect_image_of_finiteFibers (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left)
    (h : IsSubvariety W) : weakDefect F (closure ((F.map f).left '' W)) = weakDefect F W := by
  have hc := ((h.weaklySpecialClosure F).image f).1.isClosed
  unfold weakDefect
  rw [weaklySpecialClosure_image F f h, hf.dim_imageClosure (F.obj Y).hom h,
    ← hc.closure_eq, hf.dim_imageClosure (F.obj Y).hom (h.weaklySpecialClosure F).1]

lemma IsWeaklyOptimal.of_imageClosure (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left)
    {T : Set (F.obj Y).left} (hv : IsSubvariety V) (hw : IsSubvariety W) (hwv : W ⊆ V)
    (ht : V ⊆ (F.map f).left ⁻¹' T) (h : IsWeaklyOptimal F (closure ((F.map f).left '' W)) T) :
    IsWeaklyOptimal F W V := by
  refine ⟨hw, hv, hwv, fun U hu hwu huv => ?_⟩
  have hlt : closure ((F.map f).left '' W) ⊂ closure ((F.map f).left '' U) := by
    refine ⟨closure_mono (Set.image_mono hwu.1), fun hn => ?_⟩
    have le := dim_mono (F.obj Y).hom (hu.imageClosure _) (hw.imageClosure _) hn
    rw [hf.dim_imageClosure (F.obj Y).hom hu, hf.dim_imageClosure (F.obj Y).hom hw] at le
    exact (dim_strict (F.obj X).hom hw hu hwu).not_ge le
  have lt := h.lt _ (hu.imageClosure _) hlt
    (closure_minimal (Set.image_subset_iff.mpr (huv.trans ht)) h.ambient.isClosed)
  rwa [weakDefect_image_of_finiteFibers f hf hw, weakDefect_image_of_finiteFibers f hf hu] at lt

/-- The weak version of Lemma 8.3(1) from the first paper. -/
theorem IsWeaklyOptimal.imageClosure (h : IsWeaklyOptimal F W V) (f : X ⟶ Y)
    (hs : HasSmoothRestriction (F.map f).left V W)
    {B : Set (F.obj X).left} {y : (F.obj Y).left}
    (hb : IsComponent B ((F.map f).left ⁻¹' {y})) (hbs : B ⊆ weaklySpecialClosure F W) :
    weakDefect F (closure ((F.map f).left '' W)) ≤ weakDefect F W ∧
    IsWeaklyOptimal F (closure ((F.map f).left '' W)) (closure ((F.map f).left '' V)) := by
  have hw := h.subvariety
  have hcl := hw.weaklySpecialClosure F
  have hu := (isSpecial_univ F X).isWeaklySpecial.uniform f
  have hr := (hcl.uniform f).eq_of_component hu (Set.subset_univ _) isClosed_univ
    (B := B) (y := y) (by rwa [Set.univ_inter]) hbs
  have hg := hw.isIrreducible.isGenericPoint_genericPoint hw.isClosed
  have hd := hu.bound _ (Set.mem_univ hw.isIrreducible.genericPoint)
  rw [ptDim_generic hg, ptDim_generic (hg.image (F.map f).left.continuous)] at hd
  refine ⟨?_, hw.imageClosure _, h.ambient.imageClosure _,
    closure_mono (Set.image_mono h.subset), fun T ht hlt hle => ?_⟩
  · unfold weakDefect
    rw [weaklySpecialClosure_image F f hw]
    omega
  · obtain ⟨U, hU, hwu, huv, rfl, hdim⟩ := hs.lift (F.obj Y).hom hw h.ambient h.subset ht hlt hle
    have le := ((hU.weaklySpecialClosure F).uniform f).mono hu
      (hU.weaklySpecialClosure F).1.isIrreducible.nonempty (Set.subset_univ _)
    have lt := h.lt U hU hwu huv
    unfold weakDefect at lt ⊢
    rw [weaklySpecialClosure_image F f hw, weaklySpecialClosure_image F f hU]
    omega

lemma IsSigmaOptimal.of_imageClosure {P : C} {x : Point F P}
    (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left)
    {T : Set (F.obj Y).left} (hv : IsSubvariety V) (hw : IsSubvariety W) (hwv : W ⊆ V)
    (ht : V ⊆ (F.map f).left ⁻¹' T) (h : IsSigmaOptimal F x (closure ((F.map f).left '' W)) T) :
    IsSigmaOptimal F x W V := by
  refine ⟨IsWeaklyOptimal.of_imageClosure f hf hv hw hwv ht h.1, ?_⟩
  have hs := h.2
  rw [weaklySpecialClosure_image F f hw] at hs
  have hu := (hw.weaklySpecialClosure F).1
  have hg := hu.isIrreducible.isGenericPoint_genericPoint hu.isClosed
  have he := hg.image (F.map f).left.continuous
  rw [hs.isWeaklySpecial.1.isClosed.closure_eq] at he
  have hc := component_of_generic_lift f hf hs.isWeaklySpecial.1 he
  rw [hg.def] at hc
  exact hs.preimage_component f hc

lemma IsSigmaOptimal.parameter {P : C} {x : Point F P} (h : IsSigmaOptimal F x W V)
    (f : X ⟶ Y) (y : Point F Y)
    (hc : IsComponent (weaklySpecialClosure F W) ((F.map f).left ⁻¹' {y.val})) :
    y ∈ sigmaOrbit F x Y := by
  have hs := h.2.image f
  obtain ⟨w, hw⟩ := hc.1.1.nonempty
  have he : (F.map f).left '' weaklySpecialClosure F W = {y.val} :=
    Set.Subset.antisymm (Set.image_subset_iff.mpr hc.1.2)
      (Set.singleton_subset_iff.mpr ⟨w, hw, hc.1.2 hw⟩)
  rw [he] at hs
  exact (isSigmaSpecialPoint_iff x y).mp hs

end DistinguishedCategories
