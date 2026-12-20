/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import DistinguishedCategories.Sigma.FiniteSpan

/-!
# Σ-orbits

Define the orbit of a rational point across all distinguished varieties. Describe its behavior
under maps and products and characterize membership by special slices.

Section 3 of Barroero and Dill,
[Hecke orbits and the Mordell-Lang conjecture in distinguished categories](https://arxiv.org/abs/2401.11193).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DistinguishedCategories

universe u v w

variable {K : Type u} [Field K] {C : Type w} [Category.{v} C]
  (F : C ⥤ Over (Spec ↧K)) {X Y Z : C}

variable [IsAlgClosed K] [CharZero K] [HasBinaryProducts C] [HasTerminal C]
  [IsDistinguished F]

/-- The Σ-orbit of `x` in `Z`. The finite-fiber condition is on the arrow to the
source of the orbit. Varying `Z` gives the full family of sets associated to `x`. -/
def sigmaOrbit (x : Point F X) (Z : C) : Set (Point F Z) :=
  {z | ∃ (Y : C) (f : Y ⟶ Z) (g : Y ⟶ X) (y : Point F Y),
    HasFiniteFibers (F.map g).left ∧ mapPoint F g y = x ∧ mapPoint F f y = z}

variable {F}

@[simp]
lemma mem_sigmaOrbit_self (x : Point F X) : x ∈ sigmaOrbit F x X := by
  exact ⟨X, 𝟙 X, 𝟙 X, x, by simp, mapPoint_id F x, mapPoint_id F x⟩

/-- A distinguished morphism carries the orbit into the orbit in the target. -/
lemma mapPoint_mem_sigmaOrbit {x : Point F X} {y : Point F Y}
    (hy : y ∈ sigmaOrbit F x Y) (f : Y ⟶ Z) : mapPoint F f y ∈ sigmaOrbit F x Z := by
  obtain ⟨W, p, q, w, hq, hw, rfl⟩ := hy
  exact ⟨W, p ≫ f, q, w, hq, hw, mapPoint_comp F p f w⟩

/-- One inclusion in Proposition 3.3, by composition on the finite-fiber side. -/
lemma sigmaOrbit_subset_mapPoint (x : Point F X) (f : X ⟶ Y)
    (hf : HasFiniteFibers (F.map f).left) (Z : C) :
    sigmaOrbit F x Z ⊆ sigmaOrbit F (mapPoint F f x) Z := by
  rintro z ⟨W, p, q, w, hq, rfl, hw⟩
  refine ⟨W, p, q ≫ f, w, ?_, mapPoint_comp F q f w, hw⟩
  rw [F.map_comp, Over.comp_left]
  exact hf.comp hq

/-- Proposition 3.2. Membership can be checked after a distinguished map
with finite fibers. -/
theorem mem_sigmaOrbit_mapPoint_iff (x : Point F X) (f : Y ⟶ Z)
    (hf : HasFiniteFibers (F.map f).left) (y : Point F Y) :
    mapPoint F f y ∈ sigmaOrbit F x Z ↔ y ∈ sigmaOrbit F x Y := by
  refine ⟨?_, fun h => mapPoint_mem_sigmaOrbit h f⟩
  rintro ⟨W, p, q, w, hq, hw, he⟩
  obtain ⟨T, a, b, t, ha, ht, ht'⟩ := exists_finite_span p f hf w y he
  refine ⟨T, b, a ≫ q, t, ?_, ?_, ht'⟩
  · rw [F.map_comp, Over.comp_left]
    exact hq.comp ha
  · rw [mapPoint_comp, ht, hw]

theorem preimage_sigmaOrbit (x : Point F X) (f : Y ⟶ Z)
    (hf : HasFiniteFibers (F.map f).left) :
    mapPoint F f ⁻¹' sigmaOrbit F x Z = sigmaOrbit F x Y :=
  Set.ext (mem_sigmaOrbit_mapPoint_iff x f hf)

/-- Orbit membership is transitive, even for points in different varieties. -/
lemma sigmaOrbit_trans {x : Point F X} {y : Point F Y} {z : Point F Z}
    (hy : y ∈ sigmaOrbit F x Y) (hz : z ∈ sigmaOrbit F y Z) : z ∈ sigmaOrbit F x Z := by
  obtain ⟨W, p, q, w, hq, rfl, rfl⟩ := hz
  exact mapPoint_mem_sigmaOrbit ((mem_sigmaOrbit_mapPoint_iff x q hq w).mp hy) p

/-- Proposition 3.3. Changing the starting point by a map with finite
fibers leaves the full family of orbits unchanged. -/
theorem sigmaOrbit_mapPoint (x : Point F X) (f : X ⟶ Y)
    (hf : HasFiniteFibers (F.map f).left) :
    sigmaOrbit F (mapPoint F f x) = sigmaOrbit F x := by
  funext Z
  exact Set.Subset.antisymm
    (fun _ hz => sigmaOrbit_trans (mapPoint_mem_sigmaOrbit (mem_sigmaOrbit_self x) f) hz)
    (sigmaOrbit_subset_mapPoint x f hf Z)

/-- A pair of rational points as a point of the distinguished product. -/
noncomputable def pairPoint (y : Point F Y) (z : Point F Z) : Point F (Y ⨯ Z) :=
  (exists_pair_point F y z).choose

lemma eq_pairPoint_iff (t : Point F (Y ⨯ Z)) (y : Point F Y) (z : Point F Z) :
    t = pairPoint y z ↔ mapPoint F prod.fst t = y ∧ mapPoint F prod.snd t = z := by
  simp only [Subtype.ext_iff]
  exact (exists_pair_point F y z).choose_spec t.val

/-- Proposition 3.4. A point of a product belongs to the orbit exactly when
both of its coordinates do. -/
theorem mem_sigmaOrbit_prod_iff (x : Point F X) (t : Point F (Y ⨯ Z)) :
    t ∈ sigmaOrbit F x (Y ⨯ Z) ↔
      mapPoint F prod.fst t ∈ sigmaOrbit F x Y ∧ mapPoint F prod.snd t ∈ sigmaOrbit F x Z := by
  refine ⟨fun h => ⟨mapPoint_mem_sigmaOrbit h _, mapPoint_mem_sigmaOrbit h _⟩, ?_⟩
  rintro ⟨⟨U, p, q, u, hq, hu, hp⟩, ⟨V, r, s, v, hs, hv, hr⟩⟩
  obtain ⟨W, a, b, w, ha, hw, hw'⟩ := exists_finite_span q s hs u v (hu.trans hv.symm)
  refine ⟨W, prod.lift (a ≫ p) (b ≫ r), a ≫ q, w, ?_, ?_, ?_⟩
  · rw [F.map_comp, Over.comp_left]
    exact hq.comp ha
  · rw [mapPoint_comp, hw, hu]
  · apply Eq.trans _ ((eq_pairPoint_iff t _ _).mpr ⟨rfl, rfl⟩).symm
    rw [eq_pairPoint_iff, ← mapPoint_comp, ← mapPoint_comp F _ prod.snd,
      prod.lift_fst, prod.lift_snd, mapPoint_comp, mapPoint_comp, hw, hw']
    exact ⟨hp, hr⟩

/-- Proposition 3.5. Every orbit contains all special points. -/
theorem IsSpecialPoint.mem_sigmaOrbit {z : Point F Z} (hz : IsSpecialPoint F z)
    (x : Point F X) : z ∈ sigmaOrbit F x Z := by
  obtain ⟨Y, f, hi, he⟩ := hz.exists_point_source
  have : Subsingleton (F.obj Y).left := (F.obj Y).hom.homeomorph.injective.subsingleton
  obtain ⟨y, hy⟩ := he.ge (Set.mem_singleton z.val)
  let t : Point F Y := ⟨y, isClosed_singleton⟩
  have h : HasFiniteFibers (F.map (terminal.from Y)).left := fun _ => Set.toFinite _
  have ht := mapPoint_mem_sigmaOrbit (mem_sigmaOrbit_self x) (terminal.from X)
  have heq : mapPoint F (terminal.from X) x = mapPoint F (terminal.from Y) t :=
    Subtype.ext (Subsingleton.elim _ _)
  rw [heq, mem_sigmaOrbit_mapPoint_iff x _ h] at ht
  exact (show mapPoint F f t = z from Subtype.ext hy) ▸ mapPoint_mem_sigmaOrbit ht f

/-- Remark 3.6. The orbit of a special point consists precisely of special points. -/
theorem IsSpecialPoint.sigmaOrbit_eq {x : Point F X} (hx : IsSpecialPoint F x) (Z : C) :
    sigmaOrbit F x Z = {z | IsSpecialPoint F z} := by
  refine Set.Subset.antisymm ?_ fun _ hz => IsSpecialPoint.mem_sigmaOrbit hz x
  rintro z ⟨Y, f, g, y, hg, rfl, rfl⟩
  have hy : IsSpecial F {y.val} := IsSpecial.preimage_component hx g
    (hg.singleton_component (F.obj X).hom y.val)
  have hi := hy.image f
  rw [Set.image_singleton] at hi
  exact hi

/-- Lemma 3.7. The orbit is detected by singleton components of special
subvarieties sliced at the starting point. -/
theorem mem_sigmaOrbit_iff_component (x : Point F X) (z : Point F Z) :
    z ∈ sigmaOrbit F x Z ↔ ∃ S : Set (F.obj (Z ⨯ X)).left, IsSpecial F S ∧
      IsComponent {(pairPoint z x).val} (S ∩ (F.map prod.snd).left ⁻¹' {x.val}) := by
  let t := pairPoint z x
  have ht := (exists_pair_point F z x).choose_spec
  have hfst : (F.map prod.fst).left t.val = z.val := ((ht t.val).mp rfl).1
  have hsnd : (F.map prod.snd).left t.val = x.val := ((ht t.val).mp rfl).2
  constructor
  · rintro ⟨Y, f, g, y, hg, hy, hz⟩
    let k := prod.lift f g
    have hk : (F.map k).left y.val = t.val := by
      apply (ht _).mpr
      unfold k
      rw [← map_comp_apply, ← map_comp_apply F _ prod.snd, prod.lift_fst, prod.lift_snd]
      exact ⟨congrArg Subtype.val hz, congrArg Subtype.val hy⟩
    have hS := isSpecial_range F k
    refine ⟨_, hS, ⟨isIrreducible_singleton, Set.singleton_subset_iff.mpr
      ⟨⟨y.val, hk⟩, hsnd⟩⟩, fun T hT hsub => ?_⟩
    have hc := hS.isSubvariety.isClosed.inter ((show IsClosed {x.val} from x.property).preimage
      (F.map (prod.snd : Z ⨯ X ⟶ X)).left.continuous)
    have hu := hT.1.isGenericPoint_genericPoint_closure
    obtain ⟨⟨a, ha⟩, hb⟩ := closure_minimal hT.2 hc hu.mem
    have he : (F.map g).left a = x.val := by
      rw [← show k ≫ prod.snd = g from prod.lift_snd .., map_comp_apply, ha]
      exact hb
    have hcl : IsClosed {hT.1.genericPoint} := by
      rw [← ha]
      exact (F.map k).left.closedPoints_subset_preimage_closedPoints
        (hg.isClosed_of_apply a (by rw [he]; exact x.property))
    have hle : T ⊆ {hT.1.genericPoint} :=
      subset_closure.trans (hu.def.ge.trans hcl.closure_eq.le)
    exact hle.trans (Set.singleton_subset_iff.mpr (hle (hsub rfl)).symm)
  · rintro ⟨S, hS, hc⟩
    obtain ⟨Y, k, hk, rfl⟩ := hS.exists_finiteFibers
    obtain ⟨a, ha⟩ := (hc.1.2 (Set.mem_singleton t.val)).1
    let y : Point F Y := ⟨a, hk.isClosed_of_apply _ (by rw [ha]; exact t.property)⟩
    have hq : (F.map (k ≫ prod.snd)).left a = x.val := by rw [map_comp_apply, ha, hsnd]
    refine ⟨Y, k ≫ prod.fst, k ≫ prod.snd, y, finiteFibers_of_generalizations _ y ?_,
      Subtype.ext hq, Subtype.ext (show (F.map (k ≫ prod.fst)).left a = z.val by
        rw [map_comp_apply, ha, hfst])⟩
    intro b hb he
    apply hk.eq_of_specializes k hb
    change _ = (F.map k).left a
    rw [ha]
    have hm : (F.map k).left b ∈ Set.range (F.map k).left ∩ (F.map prod.snd).left ⁻¹' {x.val} :=
      ⟨Set.mem_range_self _, by
        rw [Set.mem_preimage, ← map_comp_apply, he]; exact hq⟩
    have hcl := hS.isSubvariety.isClosed.inter ((show IsClosed {x.val} from x.property).preimage
      (F.map (prod.snd : Z ⨯ X ⟶ X)).left.continuous)
    have hbt : t.val ∈ closure {(F.map k).left b} := by
      rw [← ha]
      exact (hb.map (F.map k).left.continuous).mem_closure
    exact hc.2 ⟨isIrreducible_singleton.closure,
      closure_minimal (Set.singleton_subset_iff.mpr hm) hcl⟩
      (Set.singleton_subset_iff.mpr hbt) (subset_closure rfl)

end DistinguishedCategories
