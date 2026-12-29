/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallBackward
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.Coercivity
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapLocalization
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPathProfile
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelSetFreeEnergy
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPath

/-!
# The replica symmetric region of the SK model with a field that depends on the site

Let `η i` be deterministic external fields at the `N` sites of the SK model, and let
`q = N⁻¹ ∑ i, 𝔼 tanh² (β √q Z + η i)`. If the de Almeida–Thouless condition
`β² N⁻¹ ∑ i, 𝔼 (1 - tanh² (β √q Z + η i))² ≤ 1 - δ` holds, then the free energy is close to its
replica symmetric value and the overlap of two replicas is close to `q`. The same is true at every
point of the smart path between the SK model and independent spins.

The constants depend only on lower bounds of `δ`, of `q` and of the mean square of the magnetization
`N⁻¹ ∑ i, (𝔼 tanh (β √q Z + η i))²`, and on an upper bound of `β²`. So they are the same for almost
all samples of a random field.

The proof compares the SK model with independent spins on the smart path. It uses the two-replica
bound at the parameter `1 / 2`, its coercivity for the empirical law of the fields, and Grönwall's
inequality.

## Main declarations

* `SpinGlasses.sk_smart_path_energy_covariance`: the energy on the smart path.
* `SpinGlasses.exists_forall_site_field_smart_path_gap_le`: the bounds for the free energy, and for
  the free energy of two replicas with a reward for the distance of the overlap to `q`.
* `SpinGlasses.exists_pos_eventually_site_field_smart_path_gap_le`: the same bounds with an
  arbitrarily small error for all large `N`.
* `SpinGlasses.exists_forall_site_field_overlap_tail_le`: the exponential concentration of the
  overlap.

## References

* P. Lopatto, arXiv:2604.11921.
* S. Kusuoka and S. Nakajima, arXiv:2608.23413.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open TauCeti.Probability (empiricalFiniteMeasure integrable_empiricalFiniteMeasure
  integral_empiricalFiniteMeasure_of_measurableSingletonClass)
open scoped Matrix

namespace SpinGlasses

/-- The law of the couplings and of the Gaussian fields of the independent spins. -/
local notation "P[" N "]" => Measure.prod (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
  (Measure.pi fun _ : Fin N => gaussianReal 0 1)

/-- **The energy on the smart path** between the SK model and independent spins, at the angle `t`.
It is a centered Gaussian field with the covariance
`β² q sin² t σ⬝τ + β² cos² t (σ⬝τ)² / (2 N) - β² cos² t / 2`. -/
theorem sk_smart_path_energy_covariance {N : ℕ} (hN : 0 < N) (β q : ℝ) (hq : 0 ≤ q) (t : ℝ)
    {P : Measure ((FinPairs N → ℝ) × (Fin N → ℝ))}
    (hP : P = (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :
    ∃ H : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ,
      (∀ σ ω, H σ ω = Real.cos t * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ))) ∧
      HasGaussianLaw (fun ω σ => H σ ω) P ∧ (∀ σ, ∫ ω, H σ ω ∂P = 0) ∧
      ∀ σ τ, ∫ ω, H σ ω * H τ ω ∂P =
        β ^ 2 * q * Real.sin t ^ 2 * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) +
          β ^ 2 * Real.cos t ^ 2 / (2 * N) *
            ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 +
              -(β ^ 2 * Real.cos t ^ 2 / 2) := by
  obtain ⟨F, G, hF, hG, -, -, hFG, hF0, hG0, h0, -⟩ := exists_sk_smart_path_fields hN β q hq hP
  have hNR : (N : ℝ) ≠ 0 := by positivity
  let X : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ := fun σ ω => F ω.1 σ
  let Y : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ := fun σ ω => G ω.2 σ
  refine ⟨fun σ ω => Real.cos t * F ω.1 σ + Real.sin t * G ω.2 σ, fun σ ω => by simp only [hF, hG],
    HasGaussianLaw.cos_sin_combination (X := X) (Y := Y) hFG t,
    fun σ => ?_, fun σ τ => ?_⟩
  · have h := integral_add ((hFG.eval (.inl σ)).integrable.const_mul (Real.cos t))
      ((hFG.eval (.inr σ)).integrable.const_mul (Real.sin t))
    simp only [Sum.elim_inl, Sum.elim_inr, integral_const_mul, hF0, hG0, mul_zero, add_zero] at h
    exact h
  · have h := integral_lincomb_mul_lincomb (X := X) (Y := Y) (fun i => (hFG.eval i).memLp_two) h0
      (Real.cos t) (Real.sin t) (Real.cos t) (Real.sin t) σ τ
    have hFF : ∫ ω, F ω.1 σ * F ω.1 τ ∂P = N * β ^ 2 / 2 * (((N : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) ^ 2 - (N : ℝ)⁻¹) := by
      rw [hP, integral_fun_fst (fun g => F g σ * F g τ), probReal_univ, one_smul]
      simp only [hF]
      exact integral_sk_pair_field_mul_eq_overlap hN β σ τ
    have hGG : ∫ ω, G ω.2 σ * G ω.2 τ ∂P =
        β ^ 2 * q * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) := by
      rw [hP, integral_fun_snd (fun z => G z σ * G z τ), probReal_univ, one_smul]
      simp only [hG]
      exact integral_decoupled_gaussian_field_mul β q hq _ _
    simp only [X, Y, hFF, hGG] at h
    refine h.trans ?_
    field_simp
    ring

variable {N : ℕ} {β q : ℝ} {η : Fin N → ℝ}

/-- The energy on the smart path satisfies the hypotheses of the localization of the overlap below
the de Almeida–Thouless line, with constants that do not depend on the size `N`, the fields `η` or
the angle `t`. -/
private theorem exists_forall_sk_smart_path_coercive {K δ q₀ μ₀ : ℝ} (hδ : 0 < δ) (hq₀ : 0 < q₀)
    (hμ₀ : 0 < μ₀) :
    ∃ κ > 0, ∀ {N : ℕ} {β q : ℝ} {η : Fin N → ℝ}, 0 < N → β ^ 2 ≤ K → q₀ ≤ q →
      (N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (β * √q * z + η i) ^ 2 ∂gaussianReal 0 1 = q →
      β ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (β * √q * z + η i) ^ 2) ^ 2
        ∂gaussianReal 0 1) ≤ 1 - δ →
      μ₀ ≤ (N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (β * √q * z + η i) ∂gaussianReal 0 1) ^ 2 →
      ∀ (t : ℝ) (H : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ), (∀ σ ω, H σ ω =
        Real.cos t * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ))) →
      HasGaussianLaw (fun ω σ => H σ ω) P[N] ∧ (∀ σ, ∫ ω, H σ ω ∂P[N] = 0) ∧
      (∀ σ τ, ∫ ω, H σ ω * H τ ω ∂P[N] =
        β ^ 2 * q * Real.sin t ^ 2 * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) +
          β ^ 2 * Real.cos t ^ 2 / (2 * Fintype.card (Fin N)) *
            ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 +
              -(β ^ 2 * Real.cos t ^ 2 / 2)) ∧
      (∀ σ, ∫ ω, H σ ω ^ 2 ∂P[N] ≤ Fintype.card (Fin N) * (2 * K)) ∧
      ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∃ u e d s₁ s₂ lam, 0 ≤ d ∧ e ^ 2 = 1 ∧ 0 ≤ q + e * u + d ∧
        s₁ ^ 2 + s₂ ^ 2 = β ^ 2 * q * Real.sin t ^ 2 + β ^ 2 * Real.cos t ^ 2 * q ∧
        s₁ ^ 2 - s₂ ^ 2 = β ^ 2 * q * Real.sin t ^ 2 + β ^ 2 * Real.cos t ^ 2 * u ∧
          ∑ i, pairGuerraBound (β ^ 2 * Real.cos t ^ 2) (η i) q u e d s₁ s₂ lam (1 / 2) v ≤
            Fintype.card (Fin N) * (2 * ((N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
              ∫ z, Real.log (Real.cosh (β * √q * z + η i)) ∂gaussianReal 0 1) +
                β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2) - κ * (v - q) ^ 2) := by
  obtain ⟨κ, hκ, hcoer⟩ := exists_pos_forall_integral_pairGuerraBound_le (K := K) hδ hq₀ hμ₀
  refine ⟨κ, hκ, fun {N β q η} hN hK hq hfix hAT hμ t H hH => ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hNR : (0 : ℝ) < N := by positivity
  have hq0 : 0 ≤ q := hq₀.le.trans hq
  have hw2 : (β * √q) ^ 2 = β ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq0]
  have hsc := Real.sin_sq_add_cos_sq t
  have hemp (f : ℝ → ℝ) : ∫ h, f h ∂(empiricalFiniteMeasure η : Measure ℝ) =
      (N : ℝ)⁻¹ * ∑ i, f (η i) := by
    rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin, smul_eq_mul]
  have key := hcoer (ν := empiricalFiniteMeasure η) (integrable_empiricalFiniteMeasure _) hK hq hw2
  simp only [hemp, add_comm _ (β * √q * _)] at key
  have key := key hfix hAT hμ
  obtain ⟨H', hH', hHG, hH0, hHc⟩ := sk_smart_path_energy_covariance hN β q hq0 t rfl
  obtain rfl : H = H' := by ext σ ω; rw [hH, hH']
  refine ⟨hHG, hH0, by simpa only [Fintype.card_fin] using hHc, fun σ => ?_, fun v hv => ?_⟩
  · have hq1 : q ≤ 1 := by
      have := integral_integral_tanh_sq_le_one (ν := empiricalFiniteMeasure η) (β * √q)
      simpa only [hemp, add_comm _ (β * √q * _), hfix] using this
    simp only [sq (H σ _), hHc, dotProduct_units_cast_self, Fintype.card_fin]
    have e : β ^ 2 * q * Real.sin t ^ 2 * N + β ^ 2 * Real.cos t ^ 2 / (2 * N) * (N : ℝ) ^ 2 =
        N * (β ^ 2 * (Real.cos t ^ 2 / 2 + q * Real.sin t ^ 2)) := by field_simp; ring
    have h1 : Real.cos t ^ 2 / 2 + q * Real.sin t ^ 2 ≤ 2 := by
      have := mul_le_mul hq1 (Real.sin_sq_le_one t) (sq_nonneg _) zero_le_one
      linarith [Real.cos_sq_le_one t]
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 (sq_nonneg β)).trans
      (mul_le_mul_of_nonneg_right hK zero_le_two)) hNR.le
    have h3 : 0 ≤ β ^ 2 * Real.cos t ^ 2 / 2 := by positivity
    linarith
  · obtain ⟨u, e, d, s₁, s₂, lam, h1, h2, h3, h4, h5, h6⟩ := key (β ^ 2 * q * Real.sin t ^ 2)
      (β ^ 2 * Real.cos t ^ 2) (by positivity) (by positivity)
      (by rw [hw2]; linear_combination β ^ 2 * q * hsc) v hv
    refine ⟨u, e, d, s₁, s₂, lam, h1, h2, h3, h4, h5, ?_⟩
    rw [Fintype.card_fin, ← inv_mul_le_iff₀ hNR]
    refine h6.trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring

/-- **Grönwall's inequality on the smart path.** If the localization of the overlap holds at every
angle with the constant `κ` and the error `ε`, then the free energy is close to its replica
symmetric value. -/
private theorem site_field_gap_le_of_coercive {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε)
    {φ A : ℝ → ℝ} {R : ℝ} (hpi : φ (Real.pi / 2) = R)
    (hd : ∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t)
    (hA0 : ∀ t, 0 ≤ A t)
    (hloc : ∀ t, κ * A t ≤ 2 * (R + β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2 - φ t) + ε) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    R + β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2 - φ t ≤
      Real.exp (β ^ 2 / κ * (Real.pi / 2)) * (ε / 2) := by
  set M := β ^ 2 / κ with hM
  let D : ℝ → ℝ := fun t => R + β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2 - φ t
  have hD (t : ℝ) : HasDerivAt (fun t => D t + ε / 2)
      (-(β ^ 2 / 2 * (Real.sin t * Real.cos t) * A t)) t := by
    have h1 := ((((Real.hasDerivAt_cos t).pow 2).const_mul (β ^ 2 / 4 * (1 - q) ^ 2)).const_add
      R).sub (hd t)
    refine (h1.add_const (ε / 2)).congr_deriv ?_
    push_cast
    ring
  have hend := le_exp_mul_endpoint_of_neg_mul_le_deriv (K := M) (a := 0) (b := Real.pi / 2)
    (fun t _ => (hD t).continuousAt.continuousWithinAt) (fun t _ => hD t) (fun t _ => by
      have h1 := mul_le_mul_of_nonneg_left (hloc t) (by positivity : 0 ≤ M / 2)
      have h2 : M / 2 * (κ * A t) = β ^ 2 / 2 * A t := by rw [hM]; field_simp
      have h3 : Real.sin t * Real.cos t ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t - Real.cos t)]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity : 0 ≤ β ^ 2 / 2) (hA0 t))
      simp only [D]
      linarith) ht
  have hDpi : D (Real.pi / 2) = 0 := by simp only [D, hpi, Real.cos_pi_div_two]; ring
  simp only [hDpi, zero_add] at hend
  have h7 : Real.exp (M * (Real.pi / 2 - t)) ≤ Real.exp (M * (Real.pi / 2)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))
  have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ ε / 2)
  simp only [D] at hend
  linarith

/-- **The free energy on the smart path below the de Almeida–Thouless line,** for deterministic
fields `η i` at the sites. Let `q = N⁻¹ ∑ i, 𝔼 tanh² (β √q Z + η i)`. The hypotheses are
`β² ≤ K`, `q ≥ q₀`, the strict de Almeida–Thouless condition with the margin `δ`, and the lower
bound `μ₀` for the mean square of the magnetization. There are constants `κ > 0` and `L` that
depend only on `K, δ, q₀, μ₀` such that, with `E = log (N + 1) / (N θ) + θ` and for every
angle `t` and every `0 < θ ≤ 1`:

* the free energy is at least its replica symmetric value minus `L E`;
* the additional energy `N κ (R - q)²` of two replicas with the overlap `R` increases their free
  energy by at most `N L E`. -/
theorem exists_forall_site_field_smart_path_gap_le {K δ q₀ μ₀ : ℝ} (hδ : 0 < δ) (hq₀ : 0 < q₀)
    (hμ₀ : 0 < μ₀) :
    ∃ κ > 0, ∃ L ≥ 0, ∀ {N : ℕ} {β q : ℝ} {η : Fin N → ℝ}, 0 < N → β ^ 2 ≤ K → q₀ ≤ q →
      (N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (β * √q * z + η i) ^ 2 ∂gaussianReal 0 1 = q →
      β ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (β * √q * z + η i) ^ 2) ^ 2
        ∂gaussianReal 0 1) ≤ 1 - δ →
      μ₀ ≤ (N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (β * √q * z + η i) ∂gaussianReal 0 1) ^ 2 →
      ∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ H : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ,
      (∀ σ ω, H σ ω = Real.cos t * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ))) → ∀ θ, 0 < θ → θ ≤ 1 →
      (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
            ∫ z, Real.log (Real.cosh (β * √q * z + η i)) ∂gaussianReal 0 1) +
          β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2 - (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : Fin N → ℤˣ,
            Real.exp (H σ ω + ∑ i, η i * ((σ i : ℤ) : ℝ))) ∂P[N] ≤
        L * (Real.log (N + 1) / (N * θ) + θ) ∧
      ∫ ω, Real.log (∑ p : (Fin N → ℤˣ) × (Fin N → ℤˣ), Real.exp (H p.1 ω + H p.2 ω +
          (∑ i, η i * ((p.1 i : ℤ) : ℝ) + ∑ i, η i * ((p.2 i : ℤ) : ℝ)) +
            N * (κ * ((N : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
              fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2))) ∂P[N] -
        2 * ∫ ω, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (H σ ω + ∑ i, η i * ((σ i : ℤ) : ℝ))) ∂P[N] ≤
          N * (L * (Real.log (N + 1) / (N * θ) + θ)) := by
  obtain ⟨κ, hκ, hcoer⟩ := exists_forall_sk_smart_path_coercive (K := K) hδ hq₀ hμ₀
  set C := 8 * |K| with hC
  set L₀ := Real.exp (|K| / κ * (Real.pi / 2)) * ((1 + C) / 2) with hL₀
  refine ⟨κ, hκ, 2 * L₀ + (1 + C), by positivity,
    fun {N β q η} hN hK hq hfix hAT hμ t ht H hH θ hθ hθ1 => ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hNR : (0 : ℝ) < N := by positivity
  have hq0 : 0 ≤ q := hq₀.le.trans hq
  have hKK : K ≤ |K| := le_abs_self K
  set ε := Real.log (N + 1) / (N * θ) + 4 * (2 * K) * θ with hε
  set e := Real.log (N + 1) / (N * θ) + θ with he
  have hlog : 0 ≤ Real.log ((N : ℝ) + 1) / (N * θ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hε0 : 0 ≤ ε := add_nonneg hlog (by nlinarith [sq_nonneg β])
  have he0 : 0 ≤ e := by positivity
  have hεe : ε ≤ (1 + C) * e := by
    have h1 := mul_nonneg (by positivity : 0 ≤ C) hlog
    have h2 := mul_le_mul_of_nonneg_right hKK hθ.le
    rw [hε, he, hC] at *
    linarith
  obtain ⟨φ, A, -, hpi, hd, hA0, hA, hφ⟩ := exists_sk_smart_path_profile_site_field hN β q hq0 η
  have hgap := site_field_gap_le_of_coercive hκ hε0 hpi hd hA0 (fun s => by
    obtain ⟨hHG, hH0, hHc, hHC, hv⟩ := hcoer hN hK hq hfix hAT hμ s _ fun σ ω => rfl
    have h1 := mul_integral_overlap_sub_sq_le (by positivity) hHG hH0 hHc hHC η hv hθ hθ1
    simp only [Fintype.card_fin] at h1
    rw [← hA s, ← hφ s] at h1
    linarith) ht
  have h1 : Real.exp (β ^ 2 / κ * (Real.pi / 2)) * (ε / 2) ≤ L₀ * e := by
    have h2 : Real.exp (β ^ 2 / κ * (Real.pi / 2)) ≤ Real.exp (|K| / κ * (Real.pi / 2)) := by
      have := hK.trans hKK
      gcongr
    have := mul_le_mul h2 (div_le_div_of_nonneg_right hεe zero_le_two) (by positivity)
      (Real.exp_pos _).le
    exact this.trans_eq (by rw [hL₀]; ring)
  have h2 := hgap.trans h1
  have h3 : 0 ≤ L₀ * e ∧ 0 ≤ (1 + C) * e := by constructor <;> positivity
  rw [hφ t] at h2
  simp only [← hH] at h2
  refine ⟨by linarith, ?_⟩
  obtain ⟨hHG, hH0, hHc, hHC, hv⟩ := hcoer hN hK hq hfix hAT hμ t H hH
  have h5 := integral_log_sum_exp_pair_add_overlap_sub_sq_le (by positivity) hHG hH0 hHc hHC η hv
    hθ hθ1
  simp only [Fintype.card_fin] at h5
  refine (sub_le_sub_right h5 _).trans ?_
  have h6 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two) hεe)
    hNR.le
  refine le_trans (le_of_eq ?_) (h6.trans_eq (by ring))
  rw [hε]
  field_simp
  ring

/-- For every `L ≥ 0` and `D > 0` there is `0 < θ ≤ 1` with `L (log (N + 1) / (N θ) + θ) ≤ D` for
all large `N`. -/
private theorem exists_eventually_mul_log_div_add_le {L D : ℝ} (hL : 0 ≤ L) (hD : 0 < D) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ᶠ N : ℕ in atTop, L * (Real.log (N + 1) / (N * θ) + θ) ≤ D := by
  obtain ⟨θ, hθ, hθ1, hθD⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (L + 1) * θ < D :=
    ⟨min 1 (D / 2 / (L + 1)), by positivity, min_le_left _ _,
      ((le_div_iff₀' (by positivity)).1 (min_le_right _ _)).trans_lt (half_lt_self hD)⟩
  refine ⟨θ, hθ, hθ1, ?_⟩
  have h1 := (((Real.tendsto_pow_log_div_mul_add_atTop θ (-θ) 1 hθ.ne').comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))).add_const
      θ).const_mul L
  rw [zero_add] at h1
  filter_upwards [h1.eventually_le_const (by linarith : L * θ < D)] with N hN
  refine le_of_eq_of_le ?_ hN
  simp only [Function.comp_apply, pow_one]
  ring_nf

/-- **The replica symmetric formula and the free energy of two replicas,** uniformly in the fields.
The hypotheses and the constant `κ` are as in `exists_forall_site_field_smart_path_gap_le`. For
every `D > 0`, all large `N` and every angle of the smart path, the free energy per spin is at least
its replica symmetric value minus `D`, and the additional energy `N κ (R - q)²` increases the free
energy of two replicas by at most `N D`. -/
theorem exists_pos_eventually_site_field_smart_path_gap_le {K δ q₀ μ₀ : ℝ} (hδ : 0 < δ)
    (hq₀ : 0 < q₀) (hμ₀ : 0 < μ₀) :
    ∃ κ > 0, ∀ D > 0, ∀ᶠ N : ℕ in atTop, ∀ {β q : ℝ} {η : Fin N → ℝ}, β ^ 2 ≤ K → q₀ ≤ q →
      (N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (β * √q * z + η i) ^ 2 ∂gaussianReal 0 1 = q →
      β ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (β * √q * z + η i) ^ 2) ^ 2
        ∂gaussianReal 0 1) ≤ 1 - δ →
      μ₀ ≤ (N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (β * √q * z + η i) ∂gaussianReal 0 1) ^ 2 →
      ∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ H : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ,
      (∀ σ ω, H σ ω = Real.cos t * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ))) →
      (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
            ∫ z, Real.log (Real.cosh (β * √q * z + η i)) ∂gaussianReal 0 1) +
          β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2 - (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : Fin N → ℤˣ,
            Real.exp (H σ ω + ∑ i, η i * ((σ i : ℤ) : ℝ))) ∂P[N] ≤ D ∧
      ∫ ω, Real.log (∑ p : (Fin N → ℤˣ) × (Fin N → ℤˣ), Real.exp (H p.1 ω + H p.2 ω +
          (∑ i, η i * ((p.1 i : ℤ) : ℝ) + ∑ i, η i * ((p.2 i : ℤ) : ℝ)) +
            N * (κ * ((N : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
              fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2))) ∂P[N] -
        2 * ∫ ω, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (H σ ω + ∑ i, η i * ((σ i : ℤ) : ℝ))) ∂P[N] ≤
          N * D := by
  obtain ⟨κ, hκ, L, hL, hgap⟩ :=
    exists_forall_site_field_smart_path_gap_le (K := K) hδ hq₀ hμ₀
  refine ⟨κ, hκ, fun D hD => ?_⟩
  obtain ⟨θ, hθ, hθ1, hlim⟩ := exists_eventually_mul_log_div_add_le hL hD
  filter_upwards [hlim, eventually_gt_atTop 0] with N hNL hN β q η hK hq hfix hAT hμ t ht H hH
  obtain ⟨h1, h2⟩ := hgap hN hK hq hfix hAT hμ t ht H hH θ hθ hθ1
  exact ⟨h1.trans hNL, h2.trans (mul_le_mul_of_nonneg_left hNL (Nat.cast_nonneg N))⟩

/-- **Exponential concentration of the overlap on the smart path** (Kusuoka–Nakajima, Corollary
3.3), for deterministic fields `η i` at the sites and uniformly in the fields. The hypotheses are as
in `exists_forall_site_field_smart_path_gap_le`. For every `ε > 0` there are constants `c > 0` and
`C`, which depend only on `K, δ, q₀, μ₀, ε`, such that `𝔼 ⟨1{|R - q| ≥ ε}⟩_t ≤ C exp (- c N)` for
all `N ≥ 1` and `0 ≤ t ≤ π / 2`. -/
theorem exists_forall_site_field_overlap_tail_le {K δ q₀ μ₀ ε : ℝ} (hδ : 0 < δ) (hq₀ : 0 < q₀)
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) :
    ∃ c > 0, ∃ C ≥ 0, ∀ {N : ℕ} {β q : ℝ} {η : Fin N → ℝ}, 0 < N → β ^ 2 ≤ K → q₀ ≤ q →
      (N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (β * √q * z + η i) ^ 2 ∂gaussianReal 0 1 = q →
      β ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (β * √q * z + η i) ^ 2) ^ 2
        ∂gaussianReal 0 1) ≤ 1 - δ →
      μ₀ ≤ (N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (β * √q * z + η i) ∂gaussianReal 0 1) ^ 2 →
      ∀ t ∈ Set.Icc 0 (Real.pi / 2), ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ),
        (Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          Real.cos t * ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, η i * ((σ i : ℤ) : ℝ)).real {σ | ε ≤ |(N : ℝ)⁻¹ *
              ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q|} ∂P[N] ≤
        C * Real.exp (-(c * N)) := by
  obtain ⟨_, -, hcoer⟩ := exists_forall_sk_smart_path_coercive (K := K) hδ hq₀ hμ₀
  obtain ⟨κ, hκ, hgap⟩ :=
    exists_pos_eventually_site_field_smart_path_gap_le (K := K) hδ hq₀ hμ₀
  obtain ⟨c, hc, htail⟩ := exists_pos_forall_integral_real_overlap_sub_abs_ge_le hκ hε (2 * K)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hgap (κ * ε ^ 2 / 2) (by positivity))
  refine ⟨c, hc, Real.exp (c * N₀), (Real.exp_pos _).le,
    fun {N β q η} hN hK hq hfix hAT hμ t ht => ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [← Real.exp_add]
  rcases le_total N₀ N with hNN | hNN
  · obtain ⟨hHG, -, -, hHC, -⟩ := hcoer hN hK hq hfix hAT hμ t _ fun σ ω => rfl
    have h1 := htail hHG hHC (fun σ => ∑ i, η i * ((σ i : ℤ) : ℝ)) q
      (by simpa only [Fintype.card_fin] using
        (hN₀ N hNN hK hq hfix hAT hμ t ht _ fun σ ω => rfl).2)
    simp only [Fintype.card_fin] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) N₀)]
  · have h1 : c * N ≤ c * N₀ := by gcongr
    exact (integral_real_pi_count_tilted_le_one _).trans (Real.one_le_exp (by linarith))

end SpinGlasses
