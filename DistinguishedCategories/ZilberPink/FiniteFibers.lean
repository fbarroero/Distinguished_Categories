/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.ZilberPink.ZilberPink

/-!
# Zilber–Pink under morphisms with finite fibers (Lemmas 10.5 and 10.6)

Pull Zilber–Pink finiteness back along distinguished maps with finite fibers. Prove the
converse for surjective maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

variable {F} {V W : Set (F.obj X).left} {m d : ℕ}

omit [IsAlgClosed K] [CharZero K] in
lemma HasFiniteFibers.singleton_component {A B : Scheme.{u}} {f : A ⟶ B}
    [LocallyOfFiniteType f] (hf : HasFiniteFibers f) (p : B ⟶ Spec ↧K)
    [LocallyOfFiniteType p] (x : A) : IsComponent {x} (f ⁻¹' {f x}) := by
  refine ⟨⟨isIrreducible_singleton, Set.singleton_subset_iff.mpr rfl⟩, fun T ht he => ?_⟩
  have hg := ht.1.isGenericPoint_genericPoint_closure
  have eq : f ht.1.genericPoint = f x := by
    have hi := hg.image f.continuous
    have hr : f '' T = {f x} := Set.Subset.antisymm (Set.image_subset_iff.mpr ht.2)
      (Set.singleton_subset_iff.mpr ⟨x, he rfl, rfl⟩)
    rw [closure_image_closure f.continuous, hr] at hi
    exact hi.eq isGenericPoint_closure
  have aux (t : A) (ht' : t ∈ T) : ht.1.genericPoint = t := by
    by_contra hn
    have lt := ptDim_strict (f ≫ p) (hg.specializes (subset_closure ht')) hn
    rw [hf.ptDim_eq p, hf.ptDim_eq p, eq, show f t = f x from ht.2 ht'] at lt
    exact lt_irrefl _ lt
  exact fun t ht' => (aux t ht').symm.trans (aux x (he rfl))

/-- For a fixed image closure only finitely many subvarieties are possible. -/
lemma finite_of_imageClosure (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left)
    {T : Set (F.obj Y).left} (ht : IsSubvariety T) :
    {W : Set (F.obj X).left | IsSubvariety W ∧ closure ((F.map f).left '' W) = T}.Finite := by
  let g := (F.map f).left
  obtain ⟨S, hs, hS, he⟩ := finite_subvariety_cover (ht.isClosed.preimage g.continuous)
  refine hs.subset fun W ⟨hw, hwe⟩ => ?_
  have hwt : W ⊆ g ⁻¹' T := Set.image_subset_iff.mp (Set.Subset.trans subset_closure hwe.le)
  obtain ⟨U, hu, hwu⟩ := he W hw hwt
  obtain ⟨hU, hut⟩ := hS U hu
  have eq : closure (g '' U) = T := Set.Subset.antisymm
    (closure_minimal (Set.image_subset_iff.mpr hut) ht.isClosed)
    (hwe.ge.trans (closure_mono (Set.image_mono hwu)))
  have hd : dim W = dim U := by
    rw [← hf.dim_imageClosure (F.obj Y).hom hw, ← hf.dim_imageClosure (F.obj Y).hom hU, hwe, eq]
  have hle : U ⊆ W := by
    by_contra hn
    exact (dim_strict (F.obj X).hom hw hU ⟨hwu, hn⟩).ne hd
  rwa [Set.Subset.antisymm hwu hle]

lemma IsOptimal.map_finiteFibers (h : IsOptimal F W V) (f : X ⟶ Y)
    (hf : HasFiniteFibers (F.map f).left) (hs : HasSmoothRestriction (F.map f).left V W) :
    IsOptimal F (closure ((F.map f).left '' W)) (closure ((F.map f).left '' V)) := by
  obtain ⟨x, hx⟩ := h.subvariety.isIrreducible.nonempty
  exact (h.imageClosure f hs (hf.singleton_component (F.obj Y).hom x)
    (Set.singleton_subset_iff.mpr (subset_specialClosure F W hx))).2

/-- Lemma 10.5. Zilber–Pink pulls back along distinguished morphisms with finite fibers. -/
theorem ZP.of_finiteFibers (h : ZP F Y m d) (f : X ⟶ Y)
    (hf : HasFiniteFibers (F.map f).left) : ZP F X m d := by
  intro V hv hm
  let g := (F.map f).left
  suffices aux : ∀ S : TopologicalSpace.Closeds (F.obj X).left,
      IsSubvariety (S : Set (F.obj X).left) →
      dim (S : Set (F.obj X).left) ≤ m → (boundedOptimal F (X := X) S d).Finite from
    aux ⟨V, hv.isClosed⟩ hv hm
  intro S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    intro hS hd
    obtain ⟨U, hu, hx, hr⟩ := hS.exists_smooth_restriction (F.obj Y).hom g
    have hi := h _ (hS.imageClosure g) ((hf.dim_imageClosure (F.obj Y).hom hS).le.trans hd)
    have hgood := hi.biUnion fun T ht => finite_of_imageClosure f hf ht.1.subvariety
    obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover (S.isClosed.inter hu.isClosed_compl)
    have hbad : (⋃ T ∈ C, boundedOptimal F (X := X) T d).Finite := by
      refine hc.biUnion fun T ht => ?_
      obtain ⟨hT, hle⟩ := hcl T ht
      have hts := hle.trans Set.inter_subset_left
      refine ih ⟨T, hT.isClosed⟩ ⟨hts, fun hn => ?_⟩ hT
        ((dim_mono (F.obj X).hom hT hS hts).trans hd)
      exact (hle (hn (hS.isIrreducible.isGenericPoint_genericPoint hS.isClosed).mem)).2 hx
    refine (hgood.union hbad).subset fun W hw => ?_
    by_cases hwU : (W ∩ U).Nonempty
    · have hopt := hw.1.map_finiteFibers f hf (hr W hw.1.subset hwU)
      have hd' := (defect_image_of_finiteFibers f hf hw.1.subvariety).le.trans hw.2
      exact Or.inl (Set.mem_biUnion (show closure (g '' W) ∈
        boundedOptimal F (closure (g '' (S : Set (F.obj X).left))) d from
        ⟨hopt, hd'⟩) ⟨hw.1.subvariety, rfl⟩)
    · obtain ⟨T, ht, hwt⟩ := he W hw.1.subvariety
        (Set.subset_inter hw.1.subset (fun w hw' hu' => hwU ⟨w, hw', hu'⟩))
      obtain ⟨hT, hle⟩ := hcl T ht
      exact Or.inr (Set.mem_biUnion ht
        ⟨hw.1.restrict hT hwt (hle.trans Set.inter_subset_left), hw.2⟩)

/-- If the closure of the image is optimal, so is any lift to a subvariety
lying over the ambient variety. Finite fibers preserve strict inclusions of
subvarieties upon taking image closures. -/
lemma IsOptimal.of_imageClosure (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left)
    {T : Set (F.obj Y).left} (hv : IsSubvariety V) (hw : IsSubvariety W) (hwv : W ⊆ V)
    (ht : V ⊆ (F.map f).left ⁻¹' T) (h : IsOptimal F (closure ((F.map f).left '' W)) T) :
    IsOptimal F W V := by
  refine ⟨hw, hv, hwv, fun U hu hwu huv => ?_⟩
  have hlt : closure ((F.map f).left '' W) ⊂ closure ((F.map f).left '' U) := by
    refine ⟨closure_mono (Set.image_mono hwu.1), fun hn => ?_⟩
    have le := dim_mono (F.obj Y).hom (hu.imageClosure _) (hw.imageClosure _) hn
    rw [hf.dim_imageClosure (F.obj Y).hom hu, hf.dim_imageClosure (F.obj Y).hom hw] at le
    exact (dim_strict (F.obj X).hom hw hu hwu).not_ge le
  have lt := h.lt _ (hu.imageClosure _) hlt
    (closure_minimal (Set.image_subset_iff.mpr (huv.trans ht)) h.ambient.isClosed)
  rwa [defect_image_of_finiteFibers f hf hw, defect_image_of_finiteFibers f hf hu] at lt

/-- Zilber–Pink descends along surjective distinguished morphisms with finite fibers. -/
theorem ZP.of_surjective (h : ZP F X m d) (f : X ⟶ Y)
    (hf : HasFiniteFibers (F.map f).left) [Surjective (F.map f).left] : ZP F Y m d := by
  intro T ht hd
  let g := (F.map f).left
  obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover (ht.isClosed.preimage g.continuous)
  have hall : (⋃ V ∈ C, boundedOptimal F (X := X) V d).Finite := by
    refine hc.biUnion fun V hv => ?_
    obtain ⟨hV, hvt⟩ := hcl V hv
    have le := dim_mono (F.obj Y).hom (hV.imageClosure g) ht
      (closure_minimal (Set.image_subset_iff.mpr hvt) ht.isClosed)
    exact h V hV ((hf.dim_imageClosure (F.obj Y).hom hV).ge.trans (le.trans hd))
  refine (hall.image (fun W => closure (g '' W))).subset fun S hs => ?_
  have hg := hs.1.subvariety.isIrreducible.isGenericPoint_genericPoint hs.1.subvariety.isClosed
  obtain ⟨x, hx⟩ := g.surjective hs.1.subvariety.isIrreducible.genericPoint
  have hw := isSubvariety_closure_point x
  have eq : closure (g '' closure {x}) = S := by
    rw [closure_image_closure g.continuous, Set.image_singleton, hx, hg.def]
  have hwt : closure {x} ⊆ g ⁻¹' T :=
    Set.image_subset_iff.mp (Set.Subset.trans subset_closure (eq.le.trans hs.1.subset))
  obtain ⟨V, hv, hwv⟩ := he _ hw hwt
  obtain ⟨hV, hvt⟩ := hcl V hv
  refine ⟨closure {x}, Set.mem_biUnion hv ⟨IsOptimal.of_imageClosure f hf hV hw hwv hvt ?_,
    ?_⟩, eq⟩
  · rw [eq]
    exact hs.1
  · rw [← defect_image_of_finiteFibers f hf hw, eq]
    exact hs.2

/-- Lemma 10.6. A surjective distinguished morphism with finite fibers
preserves and reflects Zilber–Pink with the same two bounds. -/
theorem zp_iff_of_surjective (f : X ⟶ Y) (hf : HasFiniteFibers (F.map f).left)
    [Surjective (F.map f).left] : ZP F X m d ↔ ZP F Y m d :=
  ⟨fun h => h.of_surjective f hf, fun h => h.of_finiteFibers f hf⟩

end DistinguishedCategories
