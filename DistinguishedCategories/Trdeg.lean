/-
Copyright (c) 2026 Distinguished Categories contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Distinguished Categories contributors
-/
module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Dimension and transcendence degree for affine domains

Noether normalization reduces the comparison to a polynomial ring. Going up
and incomparability give the dimension equality for the integral extension.
-/

@[expose] public section

open Order Cardinal

namespace DistinguishedCategories

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

lemma integral_dimension [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  let f := PrimeSpectrum.comap (algebraMap R S)
  have hf : StrictMono f := fun a b h => Ideal.IsIntegral.under_lt_under (R := R)
    (show a.asIdeal < b.asIdeal from h)
  have he (x) : coheight x = coheight (f x) := by
    apply coheight_eq_of_strictMono f hf
    intro a b h
    obtain ⟨Q, hQ, hprime, heq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
      b.asIdeal a.asIdeal h.le
    have e : f ⟨Q, hprime⟩ = b := PrimeSpectrum.ext heq
    exact ⟨_, lt_of_le_of_ne hQ (fun h' => h.ne ((congrArg f h').trans e)), e⟩
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨Q, _, hQ, heq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal (⊥ : Ideal S)
      (by simp [← RingHom.ker_eq_comap_bot])
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext heq⟩
  rw [ringKrullDim, ringKrullDim, krullDim_eq_iSup_coheight, krullDim_eq_iSup_coheight]
  simp_rw [he]
  exact hs.iSup_comp (fun a => (coheight a : WithBot ℕ∞))

/-- Dimension of an affine domain of finite type over a field. -/
lemma dimension_trdeg (K : Type u) [Field K] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ n : ℕ, ringKrullDim A = n ∧ Algebra.trdeg K A = n := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin n) K
  let : Algebra P A := f.toRingHom.toAlgebra
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hf
  have : Algebra.IsIntegral P A := ⟨hi⟩
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  refine ⟨n, ?_, ?_⟩
  · rw [integral_dimension (R := P)]
    simp [P, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
  · rw [← trdeg_add_eq K P, trdeg_eq_zero (R := P)]
    simp [P, MvPolynomial.trdeg_of_isDomain]

/-- Transcendence degree attached to a ring map, for use with residue field maps. -/
noncomputable def mapTrdeg (f : R →+* S) : Cardinal.{u} :=
  letI := f.toAlgebra
  Algebra.trdeg R S

lemma mapTrdeg_comp [Nontrivial R] [IsDomain T] (f : R →+* S) (g : S →+* T)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    mapTrdeg (g.comp f) = mapTrdeg f + mapTrdeg g := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hf
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).mpr hg
  exact (trdeg_add_eq R S (A := T)).symm

lemma mapTrdeg_of_surjective [Nontrivial R] [IsDomain S] (f : R →+* S)
    (hf : Function.Surjective f) : mapTrdeg f = 0 := by
  let _ := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨f.isIntegral_of_surjective hf⟩
  exact trdeg_eq_zero

/-- The residue field at a prime is the fraction field of the quotient domain. -/
lemma quotient_dimension_trdeg (K : Type u) [Field K] (A : Type u) [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (p : Ideal A) [p.IsPrime] :
    ∃ n : ℕ, ringKrullDim (A ⧸ p) = n ∧ mapTrdeg (algebraMap K p.ResidueField) = n := by
  obtain ⟨n, hd, he⟩ := dimension_trdeg K (A ⧸ p)
  refine ⟨n, hd, ?_⟩
  change Algebra.trdeg K p.ResidueField = _
  rw [← trdeg_add_eq K (A ⧸ p), trdeg_eq_zero (R := A ⧸ p), add_zero, he]

end DistinguishedCategories
