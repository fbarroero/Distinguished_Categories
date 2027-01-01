/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Uniform.Finiteness
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Uniform recovery over ℂ from the algebraic numbers

Specialize the general result to the inclusion of the algebraic numbers in ℂ.
The cardinality of a transcendence basis supplies the required generic points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

namespace Uniform

open Cardinal

local notation "K₀" => (algebraicClosure ℚ ℂ : Type)
local instance : IsAlgClosed K₀ := IsAlgClosure.isAlgClosed ℚ

lemma complex_trdeg : ℵ₀ ≤ Algebra.trdeg K₀ ℂ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := by rw [mk_complex]; exact cantor _
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs mk_le_aleph0 hc
  rw [hs.cardinalMk_eq_trdeg, ← trdeg_add_eq ℚ K₀, trdeg_eq_zero (R := ℚ) (A := K₀),
    zero_add] at he
  exact hc.le.trans_eq he

variable {C : Type w} [Category.{v} C] [HasBinaryProducts C] [HasTerminal C]
  {F : C ⥤ Over (Spec ↧K₀)} [IsDistinguished F] {X Y : C}
  {V : Set (F.obj (Y ⨯ X)).left}

/-- The fiber power has exactly dim V + 1 factors. No finiteness conjecture is needed. -/
theorem uniform_recovery_complex (hv : IsSubvariety V) :
    UniformRecovery F ℂ V (dim V).toNat
      {W | OptimalIn F W (power F V ((dim V).toNat + 1))} :=
  uniform_recovery complex_trdeg hv (Int.self_le_toNat _)

/-- Non-uniform Zilber–Pink over the algebraic numbers gives a finite list
from which all optimal subvarieties in all complex fibers can be recovered. -/
theorem finite_uniform_recovery_complex (hv : IsSubvariety V)
    (hzp : ∀ a d, ZP F (Tuple X Y ((dim V).toNat + 1)) a d) :
    ∃ D, D.Finite ∧ UniformRecovery F ℂ V (dim V).toNat D :=
  finite_uniform_recovery complex_trdeg hv (Int.self_le_toNat _) hzp

end Uniform
end DistinguishedCategories
