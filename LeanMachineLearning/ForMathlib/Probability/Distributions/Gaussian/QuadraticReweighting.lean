/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Reweighting a Gaussian by a Gaussian likelihood

Weighting `𝒩(m, v)` by `exp (-(x - T)² / (2 S))`, the likelihood of an observation `T` of `x` in
Gaussian noise of variance `S`, gives a multiple of the Gaussian with mean `(m S + T v) / (S + v)`
and variance `S v / (S + v)`. As a consequence we get the posterior mean for a Gauss–Bernoulli
(spike and slab) prior, the input function of approximate message passing for sparse signals
(Krzakala–Zdeborová, (16.14) and (16.25)).

## Main results

* `ProbabilityTheory.integral_mul_exp_neg_sq_gaussianReal`: the reweighting identity.
* `ProbabilityTheory.gaussBernoulli_posteriorMean`: the Gauss–Bernoulli denoiser.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The product of a Gaussian density and a Gaussian likelihood. -/
theorem gaussianPDFReal_mul_exp_neg_sq (m T x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {S : ℝ} (hS : 0 < S) :
    gaussianPDFReal m v x * exp (-(x - T) ^ 2 / (2 * S)) =
      √(S / (S + v)) * exp (-(T - m) ^ 2 / (2 * (S + v))) *
        gaussianPDFReal ((m * S + T * v) / (S + v)) (S * v / (S + v)).toNNReal x := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hsum : (0 : ℝ) < S + v := add_pos hS hv0
  have hconst : (√(2 * π * v))⁻¹ =
      √(S / (S + v)) * (√(2 * π * (S * v / (S + v))))⁻¹ := by
    rw [show 2 * π * (S * v / (S + v)) = S / (S + v) * (2 * π * v) by ring,
      sqrt_mul (div_nonneg hS.le hsum.le), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (sqrt_pos.2 (div_pos hS hsum)).ne', one_mul]
  have hexp : exp (-(x - m) ^ 2 / (2 * v)) * exp (-(x - T) ^ 2 / (2 * S)) =
      exp (-(T - m) ^ 2 / (2 * (S + v))) *
        exp (-(x - (m * S + T * v) / (S + v)) ^ 2 / (2 * (S * v / (S + v)))) := by
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  simp only [gaussianPDFReal, Real.coe_toNNReal _ (div_nonneg (mul_nonneg hS.le hv0.le) hsum.le)]
  rw [mul_assoc, hexp, hconst]
  ring

/-- **Reweighting a Gaussian by a Gaussian likelihood**, for any integrand. -/
theorem integral_mul_exp_neg_sq_gaussianReal (m T : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {S : ℝ}
    (hS : 0 < S) (f : ℝ → ℝ) :
    ∫ x, f x * exp (-(x - T) ^ 2 / (2 * S)) ∂gaussianReal m v =
      √(S / (S + v)) * exp (-(T - m) ^ 2 / (2 * (S + v))) *
        ∫ x, f x ∂gaussianReal ((m * S + T * v) / (S + v)) (S * v / (S + v)).toNNReal := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hv' : (S * v / (S + v)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (div_pos (mul_pos hS hv0) (add_pos hS hv0))).ne'
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv',
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  linear_combination f x * gaussianPDFReal_mul_exp_neg_sq m T x hv hS

/-- **The Gauss–Bernoulli denoiser** (16.25): the posterior mean of `x` under the prior
`(1 - ρ) δ₀ + ρ 𝒩(m, v)` given an observation `T` of `x` in Gaussian noise of variance `S`. -/
theorem gaussBernoulli_posteriorMean (m T : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {S ρ : ℝ} (hS : 0 < S)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {μ : Measure ℝ}
    (hμ : μ = ENNReal.ofReal (1 - ρ) • Measure.dirac 0 + ENNReal.ofReal ρ • gaussianReal m v) :
    (∫ x, x * exp (-(x - T) ^ 2 / (2 * S)) ∂μ) / (∫ x, exp (-(x - T) ^ 2 / (2 * S)) ∂μ) =
      ρ * (√(S / (S + v)) * exp (-(T - m) ^ 2 / (2 * (S + v)))) * ((m * S + T * v) / (S + v)) /
        ((1 - ρ) * exp (-T ^ 2 / (2 * S)) +
          ρ * (√(S / (S + v)) * exp (-(T - m) ^ 2 / (2 * (S + v))))) := by
  have hbdd (x : ℝ) : ‖exp (-(x - T) ^ 2 / (2 * S))‖ ≤ 1 := by
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  have hmeas : AEStronglyMeasurable (fun x => exp (-(x - T) ^ 2 / (2 * S)))
      (gaussianReal m v) := by fun_prop
  have hint0 : Integrable (fun x => exp (-(x - T) ^ 2 / (2 * S))) (gaussianReal m v) :=
    Integrable.of_bound hmeas 1 (ae_of_all _ hbdd)
  have hint1 : Integrable (fun x => x * exp (-(x - T) ^ 2 / (2 * S))) (gaussianReal m v) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).mul_bdd hmeas (ae_of_all _ hbdd)
  have hsplit (f : ℝ → ℝ) (hf : Integrable f (gaussianReal m v)) :
      ∫ x, f x ∂μ = (1 - ρ) * f 0 + ρ * ∫ x, f x ∂gaussianReal m v := by
    have hd : Integrable f (Measure.dirac 0) := integrable_dirac eNorm_lt_top
    rw [hμ, integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top)
      (hf.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.2 hρ1), ENNReal.toReal_ofReal hρ,
      smul_eq_mul, smul_eq_mul]
  have h1 := integral_mul_exp_neg_sq_gaussianReal m T hv hS id
  have h0 := integral_mul_exp_neg_sq_gaussianReal m T hv hS fun _ => 1
  simp only [id_eq, integral_id_gaussianReal] at h1
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h0
  rw [hsplit _ hint1, hsplit _ hint0, h1, h0, zero_mul, mul_zero, zero_add, zero_sub, neg_sq,
    ← mul_assoc]

end ProbabilityTheory
