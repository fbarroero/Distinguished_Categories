/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Uniform.Power

/-!
# Uniform recovery of optimal subvarieties in a family

Gabriel Dill's adaptation of OpenAI, Lemma 3.2, to distinguished categories.
A single prefix works for every optimal subvariety of a given fiber.

For a prefix x of length n, the induction invariant `Bound` says that passing
from the ground-field locus of x to any larger subvariety in the fiber power
can save at most m − n units of defect. This bound is nonnegative because the
locus itself is a candidate. If an optimal subvariety is missed, adjoining
a generic point of it improves the bound by one (`improve_bound`).

Thus some prefix of length i ≤ m works at the next coordinate. The proof of
`uniform_recovery` then lifts the witnesses to the full power using `lift_to`.
The length i counts the fixed X-coordinates, so the projection retains i + 1
coordinates in addition to the parameter.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

namespace Uniform

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- Fiber of a family in Y × X over a rational parameter y. -/
def familyFiber (V : Set (F.obj (Y ⨯ X)).left) (y : Point F Y) : Set (F.obj X).left :=
  (F.map prod.snd).left '' (V ∩ (F.map prod.fst).left ⁻¹' {y.val})

private lemma unique_first (y : Point F Y) {a b : (F.obj (Y ⨯ X)).left}
    (ha : (F.map prod.fst).left a = y.val) (hb : (F.map prod.fst).left b = y.val)
    (he : (F.map prod.snd).left a = (F.map prod.snd).left b) : a = b := by
  let i := prod.braiding Y X
  obtain ⟨j, _, _, _, hj⟩ := exists_slice F X y
  have e (z) : (F.map prod.snd).left ((F.map i.hom).left z) = (F.map prod.fst).left z := by
    rw [← map_comp_apply]
    simp [i]
  apply (F.map i.hom).left.homeomorph.injective
  change (F.map i.hom).left a = (F.map i.hom).left b
  rw [← hj _ ((e a).trans ha), ← hj _ ((e b).trans hb), ← map_comp_apply,
    ← map_comp_apply F i.hom prod.fst]
  simpa [i] using congrArg j he

variable (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] [CharZero L]

variable {F L} {V : Set (F.obj (Y ⨯ X)).left}

omit [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]
  [IsAlgClosed L] [CharZero L] in
lemma project_map (f : X ⟶ Y) (t : ((baseChange F L).obj X).left) :
    (F.map f).left (projection F L X t) =
      projection F L Y (((baseChange F L).map f).left t) :=
  congrArg (fun g => g t) (map_cartesian F L f).w

set_option backward.isDefEq.respectTransparency false in
lemma next_fiber {n : ℕ} (x : Point (baseChange F L) (Tuple X Y n))
    (hx : projection F L _ x.val ∈ power F V n)
    {y : Point (baseChange F L) Y} (hy : mapPoint (baseChange F L) (parameter X Y n) x = y) :
    fiber (baseChange F L) (projection F L _ ⁻¹' power F V (n + 1)) x =
      familyFiber (baseChange F L) (projection F L _ ⁻¹' V) y := by
  let G := baseChange F L
  let f := lastPair X Y n
  have e (t : (G.obj (X ⨯ Tuple X Y n)).left) (ht : (G.map prod.snd).left t = x.val) :
      (G.map prod.fst).left ((G.map f).left t) = y.val := by
    rw [← map_comp_apply, show f ≫ prod.fst = _ from prod.lift_fst .., map_comp_apply, ht]
    exact congrArg Subtype.val hy
  have e' (t : (G.obj (X ⨯ Tuple X Y n)).left) :
      (G.map prod.snd).left ((G.map f).left t) = (G.map prod.fst).left t := by
    rw [← map_comp_apply, show f ≫ prod.snd = _ from prod.lift_snd ..]
  ext z
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    refine ⟨_, ⟨?_, e t ht'⟩, e' t⟩
    rw [Set.mem_preimage, ← project_map]
    exact ht.2
  · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
    obtain ⟨i, _, hi, hj, _⟩ := exists_slice G X x
    let t := i ((G.map prod.snd).left a)
    have ht := hj ((G.map prod.snd).left a)
    have he := unique_first G y (e t ht) ha' ((e' t).trans (hi _))
    refine ⟨t, ⟨⟨?_, ?_⟩, ht⟩, hi _⟩
    · rw [Set.mem_preimage, project_map, ht]
      exact hx
    · rw [Set.mem_preimage, project_map, he]
      exact ha

lemma initial_bound (hv : IsSubvariety V) (y : Point (baseChange F L) Y)
    {m : ℕ} (hm : dim V ≤ m) :
    Bound F L (power F V 0) y m := by
  intro T ht hyt htv
  have hb := hv.imageClosure (F.map prod.fst).left
  have hd := dim_mono ((baseChange F L).obj Y).hom ht (hb.extend F L) htv
  have hg := hv.isIrreducible.isGenericPoint_genericPoint hv.isClosed
  have hi := ptDim_image_le (F.obj Y).hom (F.map prod.fst).left hv.isIrreducible.genericPoint
  rw [ptDim_generic (hg.image (F.map prod.fst).left.continuous), ptDim_generic hg] at hi
  rw [dim_extend F L hb] at hd
  have hsc := dim_mono ((baseChange F L).obj Y).hom
    ((isWeaklySpecial_singleton y).1.specialClosure (baseChange F L)).isSubvariety
    (ht.specialClosure (baseChange F L)).isSubvariety
    (specialClosure_mono _ (Set.singleton_subset_iff.mpr hyt))
  have hnn : 0 ≤ ptDim (projection F L (Tuple X Y 0) y.val) := Int.natCast_nonneg _
  unfold locusDefect defect
  omega

/-- At most m failed choices are possible if the initial bound is m. -/
lemma find_prefix (hL : Cardinal.aleph0 ≤ Algebra.trdeg K L) (hv : IsClosed V)
    (y : Point (baseChange F L) Y) (m : ℕ) (n : ℕ)
    (x : Point (baseChange F L) (Tuple X Y n))
    (hx : projection F L _ x.val ∈ power F V n)
    (hy : mapPoint (baseChange F L) (parameter X Y n) x = y)
    (h : Bound F L (power F V n) x ((m : ℤ) - n)) :
    ∃ i ≤ m, ∃ t : Point (baseChange F L) (Tuple X Y i),
      mapPoint (baseChange F L) (parameter X Y i) t = y ∧
      ∀ A, OptimalIn (baseChange F L) A
        (familyFiber (baseChange F L) (projection F L _ ⁻¹' V) y) →
        Recovers F L (power F V (i + 1)) t A := by
  have hn := Bound.nonneg F L (power_closed hv n) hx h
  by_cases hall : ∀ A, OptimalIn (baseChange F L) A
      (familyFiber (baseChange F L) (projection F L _ ⁻¹' V) y) →
      Recovers F L (power F V (n + 1)) x A
  · exact ⟨n, by omega, x, hy, hall⟩
  push Not at hall
  obtain ⟨A, ha, hmiss⟩ := hall
  rw [← next_fiber x hx hy] at ha
  obtain ⟨z, hz, hz', h'⟩ := improve_bound F L hL (power_closed hv n)
    (power_closed hv (n + 1)) (by rw [power]; exact Set.inter_subset_left) h ha hmiss
  have hn' := Bound.nonneg F L (power_closed hv (n + 1)) hz' h'
  refine find_prefix hL hv y m (n + 1) z hz' ?_ ?_
  · rw [parameter, mapPoint_comp, show mapPoint (baseChange F L) prod.snd z = x from
      Subtype.ext hz, hy]
  · rwa [show (m : ℤ) - ↑(n + 1) = m - (n : ℤ) - 1 by omega]
termination_by m - n
decreasing_by omega

/-- Retain the first i coordinates of a tuple of length N. -/
def takeCoords (X Y : C) (i N : ℕ) (h : i ≤ N) : Tuple X Y N ⟶ Tuple X Y i :=
  eqToHom (congrArg (Tuple X Y) (Nat.add_sub_of_le h).symm) ≫ truncate X Y i (N - i)

lemma lift_to (hv : IsClosed V) (n N : ℕ) (h : n + 1 ≤ N)
    {W : Set (F.obj (Tuple X Y (n + 1))).left} (hw : OptimalIn F W (power F V (n + 1))) :
    ∃ U, OptimalIn F U (power F V N) ∧ (F.map (takeCoords X Y (n + 1) N h)).left '' U = W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨U, hu, he⟩ := lift_power hv n k hw
  refine ⟨U, hu, ?_⟩
  have eq : takeCoords X Y (n + 1) (n + 1 + k) h = truncate X Y (n + 1) k := by
    unfold takeCoords
    generalize_proofs hp
    generalize hj : n + 1 + k - (n + 1) = j at hp ⊢
    obtain rfl : k = j := by omega
    simp
  rwa [eq]

variable (F L V)

/-- A family of ground-field subvarieties recovers all optimal subvarieties of
every fiber. For each y the length i and the preceding i coordinates are common
to all A. The additional coordinate is recovered from the actual projected image. -/
def UniformRecovery (m : ℕ) (D : Set (Set (F.obj (Tuple X Y (m + 1))).left)) : Prop :=
  ∀ y : Point (baseChange F L) Y, ∃ i : ℕ, ∃ h : i + 1 ≤ m + 1,
    ∃ x : Point (baseChange F L) (Tuple X Y i),
      mapPoint (baseChange F L) (parameter X Y i) x = y ∧
      ∀ A, OptimalIn (baseChange F L) A
        (familyFiber (baseChange F L) (projection F L _ ⁻¹' V) y) →
        ∃ W ∈ D, OptimalIn F W (power F V (m + 1)) ∧
          OptimalIn (baseChange F L) (projection F L _ ⁻¹' W)
            (projection F L _ ⁻¹' power F V (m + 1)) ∧
          IsComponent A (fiber (baseChange F L)
            (((baseChange F L).map (takeCoords X Y (i + 1) (m + 1) h)).left ''
              (projection F L _ ⁻¹' W)) x)

variable {F L V}

/-- Uniform recovery from the (m+1)-fold fiber power for dim V ≤ m.
The conclusion includes descent of the optimal subvariety of the fiber power. -/
theorem uniform_recovery (hL : Cardinal.aleph0 ≤ Algebra.trdeg K L)
    (hv : IsSubvariety V) {m : ℕ} (hm : dim V ≤ m) :
    UniformRecovery F L V m {W | OptimalIn F W (power F V (m + 1))} := by
  intro y
  by_cases hy : projection F L Y y.val ∈ power F V 0
  · obtain ⟨i, hi, x, hx, hall⟩ := find_prefix hL hv.isClosed y m 0 y hy
      (by rw [parameter]; exact mapPoint_id _ _) (by simpa using initial_bound hv y hm)
    have h := Nat.succ_le_succ hi
    refine ⟨i, h, x, hx, fun A ha => ?_⟩
    obtain ⟨S, hs, hc⟩ := hall A ha
    obtain ⟨W, hw, he⟩ := lift_to hv.isClosed i (m + 1) h hs
    refine ⟨W, hw, hw, (optimalIn_extension_iff F L (power_closed hv.isClosed _)).mpr
      ⟨W, hw, rfl⟩, ?_⟩
    let f := takeCoords X Y (i + 1) (m + 1) h
    have eq : ((baseChange F L).map f).left '' (projection F L _ ⁻¹' W) =
        projection F L _ ⁻¹' S := by
      rw [← he]
      exact Scheme.image_preimage_eq_of_isPullback (map_cartesian F L f) W
    rw [eq]
    exact hc
  · refine ⟨0, by omega, y, by rw [parameter]; exact mapPoint_id _ _, fun A ha => ?_⟩
    obtain ⟨a, ha'⟩ := ha.subvariety.isIrreducible.nonempty
    obtain ⟨t, ⟨ht, ht'⟩, _⟩ := ha.subset ha'
    exfalso
    apply hy
    rw [power]
    refine subset_closure ⟨_, ht, ?_⟩
    exact (project_map (F := F) (L := L) prod.fst t).trans (congrArg (projection F L Y) ht')

end Uniform
end DistinguishedCategories
