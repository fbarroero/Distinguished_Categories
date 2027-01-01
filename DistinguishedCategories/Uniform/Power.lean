/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Uniform.Step

/-!
# Fiber powers and lifting optimal subvarieties

Store the newest coordinate on the left. A diagonal section lets us lift an
optimal subvariety of a positive fiber power to any longer power with exactly
the prescribed image, even for projections which are not proper.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

namespace Uniform

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

lemma defect_image_le (f : X ⟶ Y) {S : Set (F.obj X).left} (hs : IsSubvariety S) :
    defect F (closure ((F.map f).left '' S)) ≤ defect F S := by
  have hg := hs.isIrreducible.isGenericPoint_genericPoint hs.isClosed
  have h := ((hs.specialClosure F).uniform f).bound _ (subset_specialClosure F S hg.mem)
  rw [ptDim_generic hg, ptDim_generic (hg.image (F.map f).left.continuous)] at h
  unfold defect
  rw [specialClosure_image F f hs]
  omega

lemma lift_along_section (p : X ⟶ Y) (i : Y ⟶ X) (hi : i ≫ p = 𝟙 Y)
    {S : Set (F.obj X).left} {V W : Set (F.obj Y).left}
    (hs : IsClosed S) (hv : IsClosed V) (hp : S ⊆ (F.map p).left ⁻¹' V)
    (hiV : V ⊆ (F.map i).left ⁻¹' S) (hw : OptimalIn F W V) :
    ∃ U, OptimalIn F U S ∧ (F.map p).left '' U = W := by
  have he (z) : (F.map p).left ((F.map i).left z) = z := by
    rw [← map_comp_apply, hi, F.map_id, Over.id_left]
    rfl
  have hf : HasFiniteFibers (F.map i).left := fun y =>
    (Set.finite_singleton y).preimage (Function.LeftInverse.injective he).injOn
  obtain ⟨U, hu, hwu, hd⟩ := exists_optimalIn (F := F) (hw.subvariety.imageClosure (F.map i).left)
    (closure_minimal (Set.image_subset_iff.mpr (hw.subset.trans hiV)) hs)
  rw [defect_image_of_finiteFibers i hf hw.subvariety] at hd
  have hsub : W ⊆ (F.map p).left '' U :=
    fun z hz => ⟨_, hwu (subset_closure ⟨z, hz, rfl⟩), he z⟩
  refine ⟨U, hu, Set.Subset.antisymm ?_ hsub⟩
  by_contra hn
  have lt := hw.lt _ (hu.subvariety.imageClosure (F.map p).left)
    ⟨hsub.trans subset_closure, fun h => hn (subset_closure.trans h)⟩
    (closure_minimal (Set.image_subset_iff.mpr (hu.subset.trans hp)) hv)
  exact lt.not_ge ((defect_image_le F p hu.subvariety).trans hd)

variable (X Y)

/-- The object Y × Xⁿ, written with the most recent X on the left. -/
abbrev Tuple (X Y : C) (n : ℕ) : C := Nat.rec Y (fun _ A => X ⨯ A) n

/-- Projection to the parameter. -/
def parameter : (n : ℕ) → Tuple X Y n ⟶ Y
  | 0 => 𝟙 Y
  | n + 1 => prod.snd ≫ parameter n

/-- Projection retaining n coordinates and forgetting the last k. -/
def truncate (n : ℕ) : (k : ℕ) → Tuple X Y (n + k) ⟶ Tuple X Y n
  | 0 => 𝟙 _
  | k + 1 => prod.snd ≫ truncate n k

/-- Read the parameter and the last coordinate. -/
def lastPair (n : ℕ) : Tuple X Y (n + 1) ⟶ Y ⨯ X :=
  prod.lift (prod.snd ≫ parameter X Y n) prod.fst

variable {X Y} (V : Set (F.obj (Y ⨯ X)).left)

/-- The n-fold fiber power of V over Y. At zero take the closure of its parameter image. -/
def power : (n : ℕ) → Set (F.obj (Tuple X Y n)).left
  | 0 => closure ((F.map prod.fst).left '' V)
  | n + 1 => (F.map prod.snd).left ⁻¹' power n ∩ (F.map (lastPair X Y n)).left ⁻¹' V

variable {F V}

omit [IsAlgClosed K] [CharZero K] [HasTerminal C] [IsDistinguished F] in
lemma power_closed (hv : IsClosed V) (n : ℕ) : IsClosed (power F V n) := by
  induction n with
  | zero => exact isClosed_closure
  | succ n ih =>
    rw [power]
    exact (ih.preimage (F.map prod.snd).left.continuous).inter
      (hv.preimage (F.map (lastPair X Y n)).left.continuous)

lemma lift_one (hv : IsClosed V) (n : ℕ) {W : Set (F.obj (Tuple X Y (n + 1))).left}
    (hw : OptimalIn F W (power F V (n + 1))) :
    ∃ U, OptimalIn F U (power F V (n + 2)) ∧ (F.map prod.snd).left '' U = W := by
  let i : Tuple X Y (n + 1) ⟶ Tuple X Y (n + 2) := prod.lift prod.fst (𝟙 _)
  have he : i ≫ prod.snd = 𝟙 _ := prod.lift_snd ..
  have eq : i ≫ lastPair X Y (n + 1) = lastPair X Y n := by
    unfold lastPair
    ext <;> simp [i, parameter]
  refine lift_along_section F prod.snd i he (power_closed hv _) (power_closed hv _)
    (by rw [power]; exact Set.inter_subset_left) ?_ hw
  intro z hz
  rw [Set.mem_preimage, power, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
    ← map_comp_apply, ← map_comp_apply F i (lastPair X Y (n + 1)), he, eq, F.map_id, Over.id_left]
  exact ⟨hz, hz.2⟩

lemma lift_positive (hv : IsClosed V) (m : ℕ) (hm : 0 < m)
    {W : Set (F.obj (Tuple X Y m)).left} (hw : OptimalIn F W (power F V m)) :
    ∃ U, OptimalIn F U (power F V (m + 1)) ∧ (F.map prod.snd).left '' U = W := by
  cases m with
  | zero => omega
  | succ n => exact lift_one hv n hw

theorem lift_power (hv : IsClosed V) (n k : ℕ) {W : Set (F.obj (Tuple X Y (n + 1))).left}
    (hw : OptimalIn F W (power F V (n + 1))) :
    ∃ U, OptimalIn F U (power F V (n + 1 + k)) ∧
      (F.map (truncate X Y (n + 1) k)).left '' U = W := by
  induction k with
  | zero =>
    refine ⟨W, hw, ?_⟩
    rw [truncate, F.map_id, Over.id_left]
    exact Set.image_id _
  | succ k ih =>
    obtain ⟨T, ht, he⟩ := ih
    obtain ⟨U, hu, hu'⟩ := lift_positive hv (n + 1 + k) (by omega) ht
    refine ⟨U, hu, ?_⟩
    rw [truncate, F.map_comp, Over.comp_left, ← he, ← hu', Set.image_image]
    rfl

end Uniform
end DistinguishedCategories
