/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Sigma.SigmaFunctoriality

/-!
# Weak and strong Mordell–Lang (Section 7 of the second paper)

Define both assertions for a fixed orbit and dimension bound. Show that strong Mordell–Lang
implies weak Mordell–Lang and prove the converse under the density assumption of Lemma 7.3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- Points of the orbit lying on the given set, viewed as scheme points. -/
def orbitLocus (x : Point F X) (V : Set (F.obj Z).left) : Set (F.obj Z).left :=
  V ∩ Subtype.val '' sigmaOrbit F x Z

/-- Definition 7.1. Weak Mordell–Lang. -/
def WML (x : Point F X) (Z : C) (m : ℕ) : Prop :=
  ∀ V : Set (F.obj Z).left, IsSubvariety V → dim V ≤ m →
    V ⊆ closure (orbitLocus F x V) → IsWeaklySpecial F V

/-- Maximal Σ-special subvarieties contained in `V`. -/
def maximalSigmaSpecial (x : Point F X) (V : Set (F.obj Z).left) : Set (Set (F.obj Z).left) :=
  {S | Maximal (fun T => IsSigmaSpecial F (sigmaOrbit F x) T ∧ T ⊆ V) S}

/-- Definition 7.2. Strong Mordell–Lang. -/
def SML (x : Point F X) (Z : C) (m : ℕ) : Prop :=
  ∀ V : Set (F.obj Z).left, IsSubvariety V → dim V ≤ m → (maximalSigmaSpecial F x V).Finite

variable {F} {x : Point F X} {V W : Set (F.obj Z).left} {m : ℕ}

lemma exists_maximal_sigmaSpecial {W : Set (F.obj Z).left} (hv : IsSubvariety V)
    (hw : IsSigmaSpecial F (sigmaOrbit F x) W) (hwv : W ⊆ V) :
    ∃ S ∈ maximalSigmaSpecial F x V, W ⊆ S := by
  by_cases h : W ∈ maximalSigmaSpecial F x V
  · exact ⟨W, h, Set.Subset.rfl⟩
  have hn : ¬ ∀ T, IsSigmaSpecial F (sigmaOrbit F x) T → T ⊆ V → W ⊆ T → T ⊆ W :=
    fun ht => h ⟨⟨hw, hwv⟩, fun T hT => ht T hT.1 hT.2⟩
  push Not at hn
  obtain ⟨T, ht, htv, hwt, hne⟩ := hn
  have lt := dim_strict (F.obj Z).hom hw.isWeaklySpecial.1 ht.isWeaklySpecial.1 ⟨hwt, hne⟩
  have le := dim_mono (F.obj Z).hom ht.isWeaklySpecial.1 hv htv
  obtain ⟨S, hs, hts⟩ := exists_maximal_sigmaSpecial hv ht htv
  exact ⟨S, hs, hwt.trans hts⟩
termination_by (dim V - dim W).toNat
decreasing_by omega

theorem SML.wml (h : SML F x Z m) : WML F x Z m := by
  intro V hv hd hdense
  have hc := (h V hv hd).isClosed_sUnion fun S hs => hs.1.1.isWeaklySpecial.1.isClosed
  have hsub : orbitLocus F x V ⊆ ⋃₀ maximalSigmaSpecial F x V := by
    rintro _ ⟨hz, z, hzx, rfl⟩
    obtain ⟨S, hs, hzs⟩ := exists_maximal_sigmaSpecial hv
      ((isSigmaSpecialPoint_iff x z).mpr hzx) (Set.singleton_subset_iff.mpr hz)
    exact Set.mem_sUnion.mpr ⟨S, hs, hzs rfl⟩
  have hg := hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed
  obtain ⟨S, hs, hm⟩ := Set.mem_sUnion.mp (closure_minimal hsub hc (hdense hg.mem))
  have hi := hs.1.1.isWeaklySpecial
  rwa [Set.Subset.antisymm ((hg.mem_closed_set_iff hi.1.isClosed).mp hm) hs.1.2]

lemma WML.sigmaSpecial_of_dense [WeakFiniteness F] (h : WML F x Z m)
    (hv : IsSubvariety V) (hd : dim V ≤ m) (hdense : V ⊆ closure (orbitLocus F x V)) :
    IsSigmaSpecial F (sigmaOrbit F x) V := by
  obtain ⟨_, hz, z, hx, rfl⟩ := (hv.isIrreducible.nonempty.mono hdense).of_closure
  exact IsSigmaPointSpecial.isSigmaSpecial ⟨h V hv hd hdense, z, hx, hz⟩

/-- A proper closed subset suffices for induction because maximality
persists on passing to a smaller ambient subvariety. -/
lemma finite_maximal_in_closed (hv : IsSubvariety V)
    (ih : ∀ U, IsSubvariety U → U ⊂ V → (maximalSigmaSpecial F x U).Finite)
    {D} (hc : IsClosed D) (hne : ¬ V ⊆ D) :
    {S ∈ maximalSigmaSpecial F x V | S ⊆ D}.Finite := by
  obtain ⟨C, hC, hcl, he⟩ := finite_subvariety_cover (hv.isClosed.inter hc)
  have hall := hC.biUnion fun U hu => ih U (hcl U hu).1
    ⟨(hcl U hu).2.trans Set.inter_subset_left,
      fun h => hne (h.trans ((hcl U hu).2.trans Set.inter_subset_right))⟩
  refine hall.subset fun S ⟨hs, hsd⟩ => ?_
  obtain ⟨U, hu, hsu⟩ := he S hs.1.1.isWeaklySpecial.1 (Set.subset_inter hs.1.2 hsd)
  exact Set.mem_biUnion hu ⟨⟨hs.1.1, hsu⟩, fun T ht =>
    hs.2 ⟨ht.1, ht.2.trans ((hcl U hu).2.trans Set.inter_subset_left)⟩⟩

/-- Lemma 7.3. Density is required only on Σ-special subvarieties. -/
theorem wml_iff_sml [WeakFiniteness F]
    (hd : ∀ S : Set (F.obj Z).left, IsSigmaSpecial F (sigmaOrbit F x) S →
      S ⊆ closure (orbitLocus F x S)) : WML F x Z m ↔ SML F x Z m := by
  refine ⟨fun h V hv hm => ?_, SML.wml⟩
  suffices aux : ∀ T : TopologicalSpace.Closeds (F.obj Z).left,
      IsSubvariety (T : Set (F.obj Z).left) → dim (T : Set (F.obj Z).left) ≤ m →
      (maximalSigmaSpecial F x (T : Set (F.obj Z).left)).Finite from aux ⟨V, hv.isClosed⟩ hv hm
  intro T
  induction T using WellFoundedLT.induction with
  | ind T ih =>
    intro ht hle
    by_cases he : (T : Set (F.obj Z).left) ⊆ closure (orbitLocus F x (T : Set (F.obj Z).left))
    · have hs := h.sigmaSpecial_of_dense ht hle he
      exact (Set.finite_singleton (T : Set (F.obj Z).left)).subset fun S hS =>
        Set.Subset.antisymm hS.1.2 (hS.2 ⟨hs, Set.Subset.rfl⟩ hS.1.2)
    refine (finite_maximal_in_closed (x := x) ht ?_ isClosed_closure he).subset fun S hs =>
      ⟨hs, (hd S hs.1.1).trans (closure_mono (Set.inter_subset_inter hs.1.2 Set.Subset.rfl))⟩
    intro U hu hU
    exact ih ⟨U, hu.isClosed⟩ hU hu ((dim_mono (F.obj Z).hom hu ht hU.1).trans hle)

/-- The point-special version of finiteness following Definition 7.2. -/
theorem SML.finite_pointSpecial [WeakFiniteness F] (h : SML F x Z m)
    (hv : IsSubvariety V) (hd : dim V ≤ m) :
    {S | Maximal (fun T => IsSigmaPointSpecial F (sigmaOrbit F x Z) T ∧ T ⊆ V) S}.Finite := by
  refine (h V hv hd).subset fun S hs => ⟨⟨hs.1.1.isSigmaSpecial, hs.1.2⟩, ?_⟩
  intro T ht hst
  obtain ⟨z, hz, hzs⟩ := hs.1.1.2
  exact hs.2 ⟨⟨ht.1.isWeaklySpecial, z, hz, hst hzs⟩, ht.2⟩ hst

end DistinguishedCategories
