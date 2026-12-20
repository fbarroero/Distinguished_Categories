/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.ZilberPink.OptimalFiber

/-!
# Finiteness of positive-dimensional optimal subvarieties (Theorem 10.7)

Combine the finitely many families supplied by weak finiteness to control positive-dimensional
optimal subvarieties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- The extra condition on a class of objects in Theorem 10.7, over one field.
The source and parameter of each family in (A5) must both belong to the class. -/
def WeakFinitenessOn (S : Set C) : Prop :=
  ∀ X ∈ S, ∀ V : Set (F.obj X).left, IsSubvariety V →
    ∃ (n : ℕ) (A : Fin n → FiberFamily X),
      (∀ i, (A i).source ∈ S ∧ (A i).parameter ∈ S ∧
        HasFiniteFibers (F.map (A i).projection).left) ∧
      ∀ W, IsWeaklyOptimal F W V → ∃ i, ∃ z : Point F (A i).parameter,
        IsComponent (weaklySpecialClosure F W) ((A i).member F z)

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F] in
lemma weakFinitenessOn_univ [WeakFiniteness F] : WeakFinitenessOn F Set.univ := by
  intro X _ V hv
  obtain ⟨n, A, ha, he⟩ := WeakFiniteness.families (F := F) hv
  exact ⟨n, A, fun i => ⟨trivial, trivial, ha i⟩, he⟩

variable {F} {V : Set (F.obj X).left} {m d : ℕ}

lemma FiberFamily.finite_positive (A : FiberFamily X)
    (hf : HasFiniteFibers (F.map A.projection).left)
    (hY : ZP F A.source m d) (hZ : ZP F A.parameter m d)
    (hv : IsSubvariety V) (hm : dim V ≤ (m : ℤ) + 1) :
    {W ∈ boundedOptimal F V d | 0 < dim W ∧ ∃ z : Point F A.parameter,
      IsComponent (weaklySpecialClosure F W) (A.member F z)}.Finite := by
  let f := (F.map A.projection).left
  let g := (F.map A.index).left
  obtain ⟨C, hc, hcl, he⟩ := finite_subvariety_cover (hv.isClosed.preimage f.continuous)
  have hall : (⋃ U ∈ C, {T ∈ boundedOptimal F (X := A.source) U d | 0 < dim T ∧
      ∃ z : Point F A.parameter,
        IsComponent (weaklySpecialClosure F T) (g ⁻¹' {z.val})}).Finite := by
    refine hc.biUnion fun U hu => ?_
    obtain ⟨hU, huv⟩ := hcl U hu
    have le := dim_mono (F.obj X).hom (hU.imageClosure f) hv
      (closure_minimal (Set.image_subset_iff.mpr huv) hv.isClosed)
    exact finite_optimal_fiber hY hZ hU
      ((hf.dim_imageClosure (F.obj X).hom hU).ge.trans (le.trans hm)) A.index
  refine (hall.image (fun T => closure (f '' T))).subset ?_
  rintro W ⟨⟨hw, hd⟩, hp, z, hz⟩
  obtain ⟨T, ht, eq, ht'⟩ := A.lift_component hf z hw.subvariety hz
  have htv : T ⊆ f ⁻¹' V :=
    Set.image_subset_iff.mp (Set.Subset.trans subset_closure (eq.le.trans hw.subset))
  obtain ⟨U, hu, htu⟩ := he T ht htv
  obtain ⟨hU, huv⟩ := hcl U hu
  have ho := IsOptimal.of_imageClosure A.projection hf hU ht htu huv (by rwa [eq])
  have hd' := defect_image_of_finiteFibers A.projection hf ht
  have he' := hf.dim_imageClosure (F.obj X).hom ht
  rw [eq] at hd' he'
  exact ⟨T, Set.mem_biUnion hu ⟨⟨ho, hd'.ge.trans hd⟩, hp.trans_eq he', z, ht'⟩, eq⟩

/-- The finiteness step in Theorem 10.7. Under weak finiteness, Zilber–Pink
in dimension at most `m` already controls the positive-dimensional optimal
subvarieties of varieties of dimension `m + 1`. -/
theorem finite_positive_optimal {S : Set C} (ha : WeakFinitenessOn F S)
    (hzp : ∀ Y ∈ S, ZP F Y m d) (hx : X ∈ S) (hv : IsSubvariety V)
    (hm : dim V ≤ (m : ℤ) + 1) :
    {W ∈ boundedOptimal F V d | 0 < dim W}.Finite := by
  obtain ⟨n, A, hA, he⟩ := ha X hx V hv
  have hall := Set.finite_iUnion fun i => (A i).finite_positive (hA i).2.2
    (hzp _ (hA i).1) (hzp _ (hA i).2.1) hv hm
  refine hall.subset fun W hw => ?_
  obtain ⟨i, z, hz⟩ := he W hw.1.1.weaklyOptimal
  exact Set.mem_iUnion.mpr ⟨i, hw.1, hw.2, z, hz⟩

end DistinguishedCategories
