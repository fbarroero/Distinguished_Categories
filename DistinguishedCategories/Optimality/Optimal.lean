/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Optimality.Defect
public import DistinguishedCategories.Geometry.Smooth

/-!
# Optimality (Section 8)

Define optimality for defect and weak defect. Prove that optimality implies weak optimality
and study the image of an optimal subvariety under a smooth restriction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- Optimality relative to a numerical invariant of subvarieties. -/
structure OptimalFor {A : Scheme} (d : Set A → ℤ) (W V : Set A) : Prop where
  subvariety : IsSubvariety W
  ambient : IsSubvariety V
  subset : W ⊆ V
  lt : ∀ U, IsSubvariety U → W ⊂ U → U ⊆ V → d W < d U

/-- Definition 8.1. Optimality for the defect. -/
abbrev IsOptimal (W V : Set (F.obj X).left) := OptimalFor (defect F) W V

/-- Definition 8.1. Optimality for the weak defect. -/
abbrev IsWeaklyOptimal (W V : Set (F.obj X).left) := OptimalFor (weakDefect F) W V

variable {F} {V W : Set (F.obj X).left}

/-- Proposition 8.2. The defect condition implies that optimal subvarieties
are weakly optimal. -/
theorem IsOptimal.weaklyOptimal (h : IsOptimal F W V) : IsWeaklyOptimal F W V := by
  refine ⟨h.subvariety, h.ambient, h.subset, fun U hu hw hv => ?_⟩
  have := defect_condition F h.subvariety hu hw.1
  have := h.lt U hu hw hv
  omega

omit [IsAlgClosed K] [CharZero K] in
/-- A finite-fiber map preserves the dimension of an irreducible closed subset
upon taking the Zariski closure of the image. -/
lemma HasFiniteFibers.dim_imageClosure {A B : Scheme.{u}} {f : A ⟶ B} [LocallyOfFiniteType f]
    (hf : HasFiniteFibers f) (p : B ⟶ Spec ↧K) [LocallyOfFiniteType p]
    {S : Set A} (hs : IsSubvariety S) : dim (closure (f '' S)) = dim S := by
  have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  rw [← ptDim_generic (hg.image f.continuous), ← ptDim_generic hg, hf.ptDim_eq p]

/-- Lemma 8.3(2). No optimality hypothesis is needed. -/
theorem defect_image_of_finiteFibers (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left)
    (h : IsSubvariety W) : defect F (closure ((F.map f).left '' W)) = defect F W := by
  have hc := ((h.specialClosure F).image f).isSubvariety.isClosed
  unfold defect
  rw [specialClosure_image F f h, hf.dim_imageClosure (F.obj Y).hom h,
    ← hc.closure_eq, hf.dim_imageClosure (F.obj Y).hom (h.specialClosure F).isSubvariety]

/-- A smooth restriction of `f` between relatively open parts of `V` and the
closure of its image, with the source meeting `W`. The two immersions give
the scheme structures needed to state smoothness. -/
def HasSmoothRestriction {A B : Scheme.{u}} (f : A ⟶ B) (V W : Set A) : Prop :=
  ∃ (P Q : Scheme.{u}) (i : P ⟶ A) (j : Q ⟶ B) (a : P ⟶ Q),
    IsImmersion i ∧ IsImmersion j ∧ Smooth a ∧ a ≫ j = i ≫ f ∧
    (∃ U, IsOpen U ∧ Set.range i = V ∩ U) ∧
    (∃ U, IsOpen U ∧ Set.range j = closure (f '' V) ∩ U) ∧
    (W ∩ Set.range i).Nonempty

omit [IsAlgClosed K] [CharZero K] in
/-- Lift an intermediate subvariety by lifting its generic point. -/
lemma HasSmoothRestriction.lift {A B : Scheme.{u}} {f : A ⟶ B} [LocallyOfFiniteType f]
    {V W : Set A} (h : HasSmoothRestriction f V W) (p : B ⟶ Spec ↧K)
    [LocallyOfFiniteType p] (hw : IsSubvariety W) (hv : IsSubvariety V) (hwv : W ⊆ V)
    {T : Set B} (ht : IsSubvariety T) (hlt : closure (f '' W) ⊂ T)
    (hle : T ⊆ closure (f '' V)) :
    ∃ U, IsSubvariety U ∧ W ⊂ U ∧ U ⊆ V ∧ closure (f '' U) = T ∧
      dim W - dim (closure (f '' W)) ≤ dim U - dim T := by
  obtain ⟨P, Q, i, j, a, hi, hj, ha, comm, ⟨O, ho, ei⟩, ⟨D, hd, ej⟩, x, hx, hxi⟩ := h
  have hg := hw.isIrreducible.isGenericPoint_genericPoint hw.isClosed
  have hk := ht.isIrreducible.isGenericPoint_genericPoint ht.isClosed
  have hgi : hw.isIrreducible.genericPoint ∈ Set.range i := by
    rw [ei] at hxi ⊢
    exact ⟨hwv hg.mem, (hg.specializes hx).mem_open ho hxi.2⟩
  have hfy : f hw.isIrreducible.genericPoint ∈ Set.range j := by
    obtain ⟨z, hz⟩ := hgi
    exact ⟨a z, by rw [← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply, hz]⟩
  have he := hk.specializes (hlt.1 (hg.image f.continuous).mem)
  have hy : ht.isIrreducible.genericPoint ∈ Set.range j := by
    rw [ej] at hfy ⊢
    exact ⟨hle hk.mem, he.mem_open hd hfy.2⟩
  obtain ⟨t, hti, htg, hft, hdim⟩ := dimensionLift_of_chart p f i j a comm
    (smooth_dimensionLifts (j ≫ p) a) hgi hy he
  rw [ei] at hti
  have him : closure (f '' closure {t}) = T := by
    rw [closure_image_closure f.continuous, Set.image_singleton, hft, hk.def]
  refine ⟨_, isSubvariety_closure_point t, ⟨hg.def ▸ htg.closure_subset, fun hle' =>
    hlt.2 (him ▸ closure_mono (Set.image_mono hle'))⟩,
    closure_minimal (Set.singleton_subset_iff.mpr hti.1) hv.isClosed, him, ?_⟩
  rwa [ptDim_generic hg, ptDim_generic (hg.image f.continuous), ptDim_generic hk] at hdim

/-- Lemma 8.3(1). The closure of the image of an optimal subvariety is optimal
and its defect does not increase under the smoothness and fiber hypotheses. -/
theorem IsOptimal.imageClosure (h : IsOptimal F W V) (f : X ⟶ Y)
    (hs : HasSmoothRestriction (F.map f).left V W)
    {B : Set (F.obj X).left} {y : (F.obj Y).left}
    (hb : IsComponent B ((F.map f).left ⁻¹' {y})) (hbs : B ⊆ specialClosure F W) :
    defect F (closure ((F.map f).left '' W)) ≤ defect F W ∧
    IsOptimal F (closure ((F.map f).left '' W)) (closure ((F.map f).left '' V)) := by
  have hw := h.subvariety
  have hcl := hw.specialClosure F
  have hu := (isSpecial_univ F X).uniform f
  have hr := (hcl.uniform f).eq_of_component hu (Set.subset_univ _) isClosed_univ
    (B := B) (y := y) (by rwa [Set.univ_inter]) hbs
  have hg := hw.isIrreducible.isGenericPoint_genericPoint hw.isClosed
  have hd := hu.bound _ (Set.mem_univ hw.isIrreducible.genericPoint)
  rw [ptDim_generic hg, ptDim_generic (hg.image (F.map f).left.continuous)] at hd
  refine ⟨?_, hw.imageClosure _, h.ambient.imageClosure _,
    closure_mono (Set.image_mono h.subset), fun T ht hlt hle => ?_⟩
  · unfold defect
    rw [specialClosure_image F f hw]
    omega
  · obtain ⟨U, hU, hwu, huv, rfl, hdim⟩ := hs.lift (F.obj Y).hom hw h.ambient h.subset ht hlt hle
    have le := ((hU.specialClosure F).uniform f).mono hu
      (hU.specialClosure F).isSubvariety.isIrreducible.nonempty (Set.subset_univ _)
    have lt := h.lt U hU hwu huv
    unfold defect at lt ⊢
    rw [specialClosure_image F f hw, specialClosure_image F f hU]
    omega

end DistinguishedCategories
