/-
Copyright (c) 2026 Distinguished Categories contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Distinguished Categories contributors
-/
module

public import DistinguishedCategories.Trdeg
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The dimension formula for finite type domains

Intersect with one hypersurface in a Noether normalization and use going down.
Iterating the resulting dimension estimate gives the altitude formula.
-/

public section

open Order

namespace DistinguishedCategories

universe u

variable (K : Type u) [Field K]

private lemma maximal_height_transfer {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : ∀ M : Ideal S, M.IsMaximal → ringKrullDim S = M.height)
    (M : Ideal R) (hm : M.IsMaximal) : ringKrullDim R = M.height := by
  rw [ringKrullDim_eq_of_ringEquiv e, h (M.map e) (Ideal.map_isMaximal_of_equiv e),
    e.height_map]

lemma polynomial_maximal_height (ι : Type*) [Finite ι] :
    ∀ M : Ideal (MvPolynomial ι K), M.IsMaximal → ringKrullDim (MvPolynomial ι K) = M.height := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    exact maximal_height_transfer (MvPolynomial.renameEquiv K e).symm.toRingEquiv ih
  | h_empty =>
    apply maximal_height_transfer (MvPolynomial.isEmptyAlgEquiv K _).toRingEquiv
    intro M hM
    rw [ringKrullDim_eq_zero_of_field]
    simpa using (Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top).antisymm'
      (by rw [ringKrullDim_eq_zero_of_field]; simp)
  | h_option ih =>
    apply maximal_height_transfer (MvPolynomial.optionEquivLeft _ _).toRingEquiv
    intro M hM
    have hm := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ih _ hm,
      Polynomial.height_eq_height_add_one (M.under _) M, WithBot.coe_add, WithBot.coe_one]
    rfl

variable {R : Type u} [CommRing R]

lemma quotient_dim_eq_coheight (p : PrimeSpectrum R) :
    ringKrullDim (R ⧸ p.asIdeal) = coheight p := by
  rw [ringKrullDim, coheight_eq_krullDim_Ici]
  exact krullDim_eq_of_orderIso p.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus

include K in
lemma exists_prime_cut [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (P : Ideal R) [P.IsPrime] (hp : P ≠ ⊥) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q ≤ P ∧ ringKrullDim R ≤ ringKrullDim (R ⧸ Q) + 1 := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg K R
  let A := MvPolynomial (Fin n) K
  let : Algebra A R := f.toRingHom.toAlgebra
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hf
  have : Algebra.IsIntegral A R := ⟨hi⟩
  have hne : P.under A ≠ ⊥ := ne_bot_of_gt
    (lt_of_le_of_lt bot_le (Ideal.IsIntegral.under_lt_under (R := A) (bot_lt_iff_ne_bot.mpr hp)))
  obtain ⟨a, ha, hap⟩ := (inferInstance : (P.under A).IsPrime).exists_mem_prime_of_ne_bot hne
  let I := Ideal.span {a}
  have : I.IsPrime := (Ideal.span_singleton_prime hap.ne_zero).mpr hap
  have hle : I ≤ P.under A := (Ideal.span_singleton_le_iff_mem _).mpr ha
  obtain ⟨Q, hq, hprime, hqo⟩ := Ideal.exists_ideal_le_liesOver_of_le P hle
  obtain ⟨M, hm, hM⟩ := Ideal.exists_le_maximal I Ideal.IsPrime.ne_top'
  refine ⟨Q, hprime, ?_, hq, ?_⟩
  · intro h
    have : a ∈ Q.under A := (Q.over_def I) ▸ (show a ∈ I from Ideal.subset_span rfl)
    exact hap.ne_zero (by simpa [h, Ideal.under, Ideal.mem_comap] using this)
  · have eq := integral_dimension (R := A ⧸ Q.under A) (S := R ⧸ Q)
    rw [← Q.over_def I] at eq
    rw [integral_dimension (R := A), eq, polynomial_maximal_height K _ M hm]
    exact Ideal.height_le_ringKrullDim_quotient_add_one (hM (Ideal.subset_span rfl))

include K in
lemma exists_step [Algebra K R] [Algebra.FiniteType K R] (p q : PrimeSpectrum R) (h : p < q) :
    ∃ r : PrimeSpectrum R, p < r ∧ r ≤ q ∧ coheight p ≤ coheight r + 1 := by
  let e := p.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus
  let q' := e.symm ⟨q, h.le⟩
  have he : PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal) q' = q :=
    congrArg Subtype.val (e.apply_symm_apply ⟨q, h.le⟩)
  have hn : q'.asIdeal ≠ ⊥ := by
    intro eq
    exact h.ne (PrimeSpectrum.ext (by
      conv_rhs => rw [← he, PrimeSpectrum.comap_asIdeal, eq, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker]))
  obtain ⟨Q, hQ, hnQ, hle, hd⟩ := exists_prime_cut K q'.asIdeal hn
  let r := (e ⟨Q, hQ⟩).val
  have hqr : Q = r.asIdeal.map (Ideal.Quotient.mk p.asIdeal) :=
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q).symm
  have hpr : p ≤ r := (e ⟨Q, hQ⟩).property
  refine ⟨r, lt_of_le_of_ne hpr ?_, ?_, ?_⟩
  · intro eq
    apply hnQ
    rw [hqr, ← eq, Ideal.map_quotient_self]
  · rw [← he]
    exact Ideal.comap_mono hle
  · rw [hqr, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hpr),
      quotient_dim_eq_coheight, quotient_dim_eq_coheight] at hd
    exact WithBot.coe_le_coe.mp hd

include K in
/-- The altitude formula for a prime of a finite type domain over a field. -/
theorem altitude [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] (q : PrimeSpectrum R) :
    ringKrullDim R = ↑(height q + coheight q) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have hw : WellFounded ((· > ·) : PrimeSpectrum R → PrimeSpectrum R → Prop) :=
    InvImage.wf PrimeSpectrum.asIdeal (show WellFoundedGT (Ideal R) from
      IsNoetherian.wf (inferInstance : IsNoetherian R R))
  have le (p : PrimeSpectrum R) (h : p ≤ q) :
      height p + coheight p ≤ height q + coheight q := by
    induction p using hw.induction with
    | h p ih =>
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      obtain ⟨r, hpr, hrq, hd⟩ := exists_step K p q h
      calc
        _ ≤ height p + (coheight r + 1) := by gcongr
        _ = height p + 1 + coheight r := by rw [← add_assoc, add_right_comm]
        _ ≤ height r + coheight r := add_le_add_left (height_add_one_le hpr) _
        _ ≤ _ := ih r hpr hrq
  apply le_antisymm
  · rw [ringKrullDim, ← coheight_bot_eq_krullDim, WithBot.coe_le_coe]
    simpa using le ⊥ bot_le
  · rw [ringKrullDim, krullDim_eq_iSup_height_add_coheight_of_nonempty, WithBot.coe_le_coe]
    exact le_iSup (fun x => height x + coheight x) q

/-- At the generic point of a fiber component the additional height in the
fiber vanishes in the local dimension inequality. -/
lemma height_le_of_fiber_minimal [IsNoetherianRing R] {S : Type u} [CommRing S] [IsNoetherianRing S]
    (φ : R →+* S) (x : PrimeSpectrum S)
    (hx : ∀ t : PrimeSpectrum S, t ≤ x → PrimeSpectrum.comap φ t = PrimeSpectrum.comap φ x →
      t = x) : x.asIdeal.height ≤ (PrimeSpectrum.comap φ x).asIdeal.height := by
  let _ := φ.toAlgebra
  let P := x.asIdeal
  let p := P.under R
  let I := p.map φ
  have hI : I ≤ P := Ideal.map_comap_le
  let g := Ideal.Quotient.mk I
  have hs : Function.Surjective g := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker g = I := Ideal.mk_ker
  have hp : (P.map g).IsPrime := Ideal.map_isPrime_of_surjective hs (hk.trans_le hI)
  have he : (P.map g).height = 0 := by
    rw [Ideal.height_eq_zero_iff, minimalPrimes_eq_minimals]
    refine ⟨hp, fun J hJ hj => ?_⟩
    have le : J.comap g ≤ P := (Ideal.comap_mono (f := g) hj).trans (by
      rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, hk]
      exact sup_le le_rfl hI)
    have hJ' : (J.comap g).IsPrime := Ideal.comap_isPrime _ _
    have eq := hx ⟨J.comap g, hJ'⟩ le (PrimeSpectrum.ext (le_antisymm
      (Ideal.comap_mono le) (Ideal.map_le_iff_le_comap.mp
        (show I ≤ J.comap g from hk.symm.trans_le (Ideal.ker_le_comap g)))))
    exact Ideal.map_le_iff_le_comap.mpr (congrArg PrimeSpectrum.asIdeal eq).symm.le
  have h := Ideal.height_le_height_add_of_liesOver p P
  change P.height ≤ p.height + (P.map g).height at h
  rwa [he, add_zero] at h

end DistinguishedCategories
