/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Uniform.Recovery

/-!
# A finite family of optimal subvarieties for all fibers

Non-uniform Zilber–Pink on a single fiber power over the ground field suffices.
The finite set of optimal subvarieties can be fixed before choosing the parameter.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  {F : C ⥤ Over (Spec ↧K)} {X Y Z : C}
  [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C] [IsDistinguished F]

/-- Zilber–Pink also gives finiteness of optimal subvarieties of reducible closed sets. -/
theorem finite_optimalIn (hzp : ∀ a d, ZP F X a d) {S : Set (F.obj X).left}
    (hs : IsClosed S) : {W | OptimalIn F W S}.Finite := by
  let d := (dim (Set.univ : Set (F.obj X).left)).toNat
  have hf := finite_components hs
  have he : (⋃ B ∈ {B | IsComponent B S}, boundedOptimal F B d).Finite :=
    hf.biUnion fun B hb => hzp (dim B).toNat d B (IsComponent.isSubvariety hb hs) (by omega)
  refine he.subset fun W hw => ?_
  have h := (optimalIn_iff_components hs).mp hw
  obtain ⟨B, hb, hwb⟩ := exists_component_over hs h.1 h.2.1
  refine Set.mem_biUnion hb ⟨h.2.2 B hb hwb, ?_⟩
  have le := dim_mono (F.obj X).hom (h.1.specialClosure F).isSubvariety
    (isSpecial_univ F X).isSubvariety (Set.subset_univ _)
  have hnn : 0 ≤ dim W := Int.natCast_nonneg _
  unfold defect d
  omega

namespace Uniform

variable {L : Type u} [Field L] [Algebra K L] [IsAlgClosed L] [CharZero L]
  {V : Set (F.obj (Y ⨯ X)).left}

/-- One finite set of ground-field witnesses works for every L-valued parameter. -/
theorem finite_uniform_recovery (hL : Cardinal.aleph0 ≤ Algebra.trdeg K L)
    (hv : IsSubvariety V) {m : ℕ} (hm : dim V ≤ m)
    (hzp : ∀ a d, ZP F (Tuple X Y (m + 1)) a d) :
    ∃ D, D.Finite ∧ UniformRecovery F L V m D := by
  exact ⟨_, finite_optimalIn hzp (power_closed hv.isClosed _), uniform_recovery hL hv hm⟩

end Uniform
end DistinguishedCategories
