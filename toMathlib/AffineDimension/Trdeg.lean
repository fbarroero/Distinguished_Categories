/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Dimension and transcendence degree for affine domains

Noether normalization reduces the comparison to a polynomial ring. Going up
and incomparability give the dimension equality for the integral extension.
-/

@[expose] public section

open Order Cardinal

namespace Algebra

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- An injective integral extension preserves Krull dimension. -/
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

end Algebra
