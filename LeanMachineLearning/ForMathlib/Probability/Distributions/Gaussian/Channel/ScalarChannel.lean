/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DerivUnderIntegralCompact
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExpGrowth
public import TauCeti.Probability.Distributions.Tilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# The scalar Gaussian channel in the observation coordinate

This file formalizes the setup of Section 7.2.5 of Krzakala--Zdeborová, *Statistical physics of
inference*, for a scalar signal `x₀ ∼ μ` observed through `Y = √lam * x₀ + z` with `z ∼ N(0, 1)`.
In the observation coordinate `y` the likelihood ratio against `N(0, 1)` is
`Z(lam, y) = ∫ exp (√lam * x * y - lam * x² / 2) ∂μ`, the posterior is the Gibbs measure
`μ.tilted (√lam * x * y - lam * x² / 2)`, and the output law is `N(0, 1)` with density `Z`.
Working in `y` turns every expectation over `(x₀, z)` into a one-variable Gaussian integral
(`integral_prod_comp_add_eq_integral`), which is what the I-MMSE theorem in
`LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE` uses.

The prior has bounded support, `∀ᵐ x ∂μ, |x| ≤ R`. Compactness of the support makes every
differentiation under the integral sign elementary
(`MeasureTheory.hasDerivAt_integral_of_continuousOn_of_ae_mem`).

## Main definitions

* `ProbabilityTheory.scalarChannelEnergy`, `scalarChannelZ`, `scalarChannelMoment`
* `ProbabilityTheory.scalarChannelPosteriorMean`

## Main results

* `ProbabilityTheory.integral_prod_comp_add_eq_integral`: law transfer from `(x₀, z)` to `y`.
* `ProbabilityTheory.map_prod_gaussianReal_eq_withDensity`: the output law has density `Z` with
  respect to the noise law, for every prior.
* `ProbabilityTheory.hasDerivAt_scalarChannelMoment_y`,
  `ProbabilityTheory.hasDerivAt_scalarChannelMoment_lam`: derivatives of the posterior moments.
* `ProbabilityTheory.isExpBdd_Z`, `isExpBdd_Z_inv`, `isExpBdd_log_Z`, `isExpBdd_moment_pow`:
  exponential growth in `|y|` uniformly in the SNR.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.2.5.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory


/-- `Z[μ, lam, y] = ∫ exp (√lam * x * y - lam * x² / 2) ∂μ`: the likelihood ratio of the scalar
Gaussian channel `Y = √lam * x₀ + z` at the observation `y`. -/
scoped notation "Z[" μ ", " lam ", " y "]" =>
  ∫ x, Real.exp (√lam * x * y - lam * x ^ 2 / 2) ∂μ

/-- `Mom[k, μ, lam, y] = ∫ x ^ k * exp (√lam * x * y - lam * x² / 2) ∂μ`: the unnormalized
posterior moment of order `k`. -/
scoped notation "Mom[" k ", " μ ", " lam ", " y "]" =>
  ∫ x, x ^ k * Real.exp (√lam * x * y - lam * x ^ 2 / 2) ∂μ

/-- `postMean[μ, lam, y]`: the posterior mean, i.e. the mean of the Gibbs measure
`μ.tilted (x ↦ √lam * x * y - lam * x² / 2)`. -/
scoped notation "postMean[" μ ", " lam ", " y "]" =>
  ∫ x, x ∂MeasureTheory.Measure.tilted μ (fun x => √lam * x * y - lam * x ^ 2 / 2)

/-- `postVar[μ, lam, y]`: the posterior variance. -/
scoped notation "postVar[" μ ", " lam ", " y "]" =>
  ProbabilityTheory.variance id
    (MeasureTheory.Measure.tilted μ (fun x => √lam * x * y - lam * x ^ 2 / 2))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} {lam : ℝ}

/-- On `|x| ≤ R` the exponent is bounded by `√lam * R * |y| + lam * R² / 2`. -/
theorem abs_scalarChannelEnergy_le (hlam : 0 ≤ lam) {x : ℝ} (hx : |x| ≤ R) (y : ℝ) :
    |(√lam * x * y - lam * x ^ 2 / 2)| ≤ √lam * R * |y| + lam * R ^ 2 / 2 := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have h1 : |√lam * x * y| ≤ √lam * R * |y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg lam)]
    gcongr
  have h2 : |lam * x ^ 2 / 2| ≤ lam * R ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hlam, abs_pow, abs_two]
    gcongr
  exact (abs_sub _ _).trans (add_le_add h1 h2)

section Prior

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

theorem scalarChannelZ_mem_Icc (hlam : 0 ≤ lam) (y : ℝ) :
    Z[μ, lam, y] ∈ Icc (exp (-(√lam * R * |y| + lam * R ^ 2 / 2)))
      (exp (√lam * R * |y| + lam * R ^ 2 / 2)) :=
  integral_exp_mem_Icc_of_ae_abs_le (by fun_prop)
    (hμ.mono fun _ hx => abs_scalarChannelEnergy_le hlam hx y)

theorem scalarChannelZ_pos (hlam : 0 ≤ lam) (y : ℝ) : 0 < Z[μ, lam, y] :=
  (exp_pos _).trans_le (scalarChannelZ_mem_Icc hμ hlam y).1


/-! ### Transfer from the noise coordinate `z` to the observation coordinate `y` -/

omit hμ in
/-- **Law transfer for the scalar channel (Cameron--Martin in each `x₀`):**
`𝔼 [h(x₀, √lam x₀ + z)] = 𝔼 [h(x₀, y) exp (energy lam y x₀)]` for `x₀ ∼ μ` and `z, y ∼ N(0, 1)`
independent, i.e. the observation `Y = √lam x₀ + z` has density `exp (energy lam y x₀)` against
`N(0, 1)` given `x₀`. -/
theorem integral_prod_comp_add_eq (hlam : 0 ≤ lam) {h : ℝ → ℝ → ℝ}
    (h₁ : Integrable (fun p : ℝ × ℝ => h p.1 (√lam * p.1 + p.2)) (μ.prod (gaussianReal 0 1)))
    (h₂ : Integrable (fun p : ℝ × ℝ => h p.1 p.2 * exp (√lam * p.1 * p.2 - lam * p.1 ^ 2 / 2))
      (μ.prod (gaussianReal 0 1))) :
    ∫ p : ℝ × ℝ, h p.1 (√lam * p.1 + p.2) ∂μ.prod (gaussianReal 0 1) =
      ∫ p : ℝ × ℝ, h p.1 p.2 * exp (√lam * p.1 * p.2 - lam * p.1 ^ 2 / 2)
        ∂μ.prod (gaussianReal 0 1) := by
  rw [integral_prod _ h₁, integral_prod _ h₂]
  refine integral_congr_ae (.of_forall fun x₀ => ?_)
  have := integral_gaussianReal_add_const_eq (h x₀) (√lam * x₀)
  simp only [add_comm _ (√lam * x₀)] at this
  refine this.trans (integral_congr_ae (.of_forall fun u => ?_))
  simp only [mul_pow, sq_sqrt hlam]


/-- Integrability on the product space of the two sides of `integral_prod_comp_add_eq` when
`h x₀ y = φ x₀ * g y` with `φ` continuous and `g` continuous with exponential growth. -/
theorem integrable_prod_scalarChannel (hlam : 0 ≤ lam) {φ g : ℝ → ℝ} (hφ : Continuous φ)
    (hg : Continuous g) {C c : ℝ} (hc : 0 ≤ c) (hb : ∀ y, |g y| ≤ C * exp (c * |y|)) :
    Integrable (fun p : ℝ × ℝ => φ p.1 * g (√lam * p.1 + p.2)) (μ.prod (gaussianReal 0 1)) ∧
      Integrable (fun p : ℝ × ℝ => φ p.1 * g p.2 * exp (√lam * p.1 * p.2 - lam * p.1 ^ 2 / 2))
        (μ.prod (gaussianReal 0 1)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hp : ∀ᵐ p ∂μ.prod (gaussianReal 0 1), |p.1| ≤ R :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  have hM' : ∀ᵐ p ∂μ.prod (gaussianReal 0 1), |φ p.1| ≤ M := hp.mono fun p hp =>
    by simpa using hM p.1 (abs_le.1 hp |> fun h => ⟨h.1, h.2⟩)
  have hR := TauCeti.nonneg_of_ae_abs_le hμ
  have hC : 0 ≤ C := (abs_nonneg _).trans (by simpa using hb 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, hR⟩)
  constructor
  · refine ((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) c).comp_snd μ
      |>.const_mul (M * C * exp (c * (√lam * R)))).mono' (by fun_prop) ?_
    filter_upwards [hp, hM'] with p hp hM'
    have hy : |√lam * p.1 + p.2| ≤ √lam * R + |p.2| :=
      (abs_add_le _ _).trans (add_le_add (by
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg lam)]; gcongr) le_rfl)
    calc ‖φ p.1 * g (√lam * p.1 + p.2)‖ = |φ p.1| * |g (√lam * p.1 + p.2)| := by
          rw [Real.norm_eq_abs, abs_mul]
      _ ≤ M * (C * exp (c * (√lam * R + |p.2|))) := by
          exact mul_le_mul hM' ((hb _).trans (by gcongr)) (abs_nonneg _) hM0
      _ = M * C * exp (c * (√lam * R)) * exp (c * |p.2|) := by
          rw [mul_add, exp_add]; ring
  · refine ((integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) (c + √lam * R)).comp_snd μ
      |>.const_mul (M * C * exp (lam * R ^ 2 / 2))).mono' (by
        fun_prop) ?_
    filter_upwards [hp, hM'] with p hp hM'
    have hE := abs_scalarChannelEnergy_le hlam hp p.2
    calc ‖φ p.1 * g p.2 * exp (√lam * p.1 * p.2 - lam * p.1 ^ 2 / 2)‖
        = |φ p.1| * |g p.2| * exp (√lam * p.1 * p.2 - lam * p.1 ^ 2 / 2) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      _ ≤ M * (C * exp (c * |p.2|)) * exp (√lam * R * |p.2| + lam * R ^ 2 / 2) := by
          exact mul_le_mul (mul_le_mul hM' (hb _) (abs_nonneg _) hM0)
            (exp_le_exp.2 ((le_abs_self _).trans hE)) (exp_pos _).le (by positivity)
      _ = M * C * exp (lam * R ^ 2 / 2) * exp ((c + √lam * R) * |p.2|) := by
          rw [add_mul, exp_add, exp_add]; ring


/-- A continuous function times the likelihood weight is integrable for a compactly supported
prior. -/
theorem integrable_mul_exp_scalarChannelEnergy (hlam : 0 ≤ lam) {f : ℝ → ℝ} (hf : Continuous f)
    (y : ℝ) : Integrable (fun x => f x * exp (√lam * x * y - lam * x ^ 2 / 2)) μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const (M * exp (√lam * R * |y| + lam * R ^ 2 / 2))).mono'
    (by fun_prop) (hμ.mono fun x hx => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (hM x (abs_le.1 hx |> fun h => ⟨h.1, h.2⟩))
    (exp_le_exp.2 ((le_abs_self _).trans (abs_scalarChannelEnergy_le hlam hx y)))
    (exp_pos _).le ((norm_nonneg _).trans (hM x (abs_le.1 hx |> fun h => ⟨h.1, h.2⟩)))

/-! ### Derivatives of the unnormalized moments -/

omit [IsProbabilityMeasure μ] hμ in
theorem hasDerivAt_exp_scalarChannelEnergy_y (lam x t : ℝ) :
    HasDerivAt (fun s => exp (√lam * x * s - lam * x ^ 2 / 2))
      (√lam * x * exp (√lam * x * t - lam * x ^ 2 / 2)) t := by
  have h : HasDerivAt (fun s : ℝ => √lam * x * s - lam * x ^ 2 / 2) (√lam * x) t := by
    simpa using ((hasDerivAt_id t).const_mul (√lam * x)).sub_const (lam * x ^ 2 / 2)
  exact (h.exp).congr_deriv (by ring)

omit [IsProbabilityMeasure μ] hμ in
theorem hasDerivAt_exp_scalarChannelEnergy_lam {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => exp (√s * x * y - s * x ^ 2 / 2))
      ((y / (2 * √t) * x - x ^ 2 / 2) * exp (√t * x * y - t * x ^ 2 / 2)) t := by
  have h : HasDerivAt (fun s : ℝ => √s * x * y - s * x ^ 2 / 2)
      (1 / (2 * √t) * x * y - x ^ 2 / 2) t :=
    ((((Real.hasDerivAt_sqrt ht.ne').mul_const x).mul_const y).sub
      (((hasDerivAt_id t).mul_const (x ^ 2)).div_const 2)).congr_deriv (by ring)
  exact h.exp.congr_deriv (by field_simp)

theorem hasDerivAt_scalarChannelMoment_y {f : ℝ → ℝ} (hf : Continuous f) (lam y : ℝ) :
    HasDerivAt (fun t => (∫ x, f x * exp (√lam * x * t - lam * x ^ 2 / 2) ∂μ))
      (√lam * (∫ x₁, (x₁ * f x₁) * exp (√lam * x₁ * y - lam * x₁ ^ 2 / 2) ∂μ)) y := by
  have hc : ∀ g : ℝ × ℝ → ℝ, Continuous g → ContinuousOn g (univ ×ˢ Icc (-R) R) :=
    fun g hg => hg.continuousOn
  have h := hasDerivAt_integral_of_continuousOn_of_ae_mem (μ := μ)
    (isCompact_Icc (a := -R) (b := R)) (hμ.mono fun x hx => abs_le.1 hx)
    (f := fun t x => f x * exp (√lam * x * t - lam * x ^ 2 / 2))
    (f' := fun t x => √lam * (x * f x * exp (√lam * x * t - lam * x ^ 2 / 2))) (t₀ := y)
    (u := univ) Filter.univ_mem
    (hc _ (by fun_prop))
    (hc _ (by fun_prop))
    (fun x _ t _ => ((hasDerivAt_exp_scalarChannelEnergy_y lam x t).const_mul (f x)).congr_deriv
      (by ring))
  simpa [integral_const_mul] using h

theorem hasDerivAt_scalarChannelMoment_lam {f : ℝ → ℝ} (hf : Continuous f) (hlam : 0 < lam)
    (y : ℝ) :
    HasDerivAt (fun t => (∫ x, f x * exp (√t * x * y - t * x ^ 2 / 2) ∂μ))
      (y / (2 * √lam) * (∫ x₁, (x₁ * f x₁) * exp (√lam * x₁ * y - lam * x₁ ^ 2 / 2) ∂μ) -
        (∫ x₁, (x₁ ^ 2 * f x₁) * exp (√lam * x₁ * y - lam * x₁ ^ 2 / 2) ∂μ) / 2) lam := by
  have hs : ContinuousOn (fun p : ℝ × ℝ => y / (2 * √p.1)) (Ioi 0 ×ˢ Icc (-R) R) :=
    continuousOn_const.div (continuous_const.mul (continuous_sqrt.comp continuous_fst)).continuousOn
      fun p hp => (mul_pos two_pos (sqrt_pos.2 (mem_Ioi.1 hp.1))).ne'
  have hf₁ : ContinuousOn (fun p : ℝ × ℝ => f p.2 * exp (√p.1 * p.2 * y - p.1 * p.2 ^ 2 / 2))
      (Ioi 0 ×ˢ Icc (-R) R) := by
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      f p.2 * exp (√p.1 * p.2 * y - p.1 * p.2 ^ 2 / 2)).continuousOn
  have hf₂ : ContinuousOn (fun p : ℝ × ℝ => y / (2 * √p.1) * (p.2 * f p.2 *
      exp (√p.1 * p.2 * y - p.1 * p.2 ^ 2 / 2)) - p.2 ^ 2 * f p.2 *
        exp (√p.1 * p.2 * y - p.1 * p.2 ^ 2 / 2) / 2) (Ioi 0 ×ˢ Icc (-R) R) := by
    exact (hs.mul (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (p.2 * f p.2) * exp (√p.1 * p.2 * y - p.1 * p.2 ^ 2 / 2)).continuousOn).sub
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.2 ^ 2 * f p.2) * exp (√p.1 * p.2 * y - p.1 * p.2 ^ 2 / 2) / 2).continuousOn
  have h := hasDerivAt_integral_of_continuousOn_of_ae_mem (μ := μ)
    (isCompact_Icc (a := -R) (b := R)) (hμ.mono fun x hx => abs_le.1 hx)
    (f := fun t x => f x * exp (√t * x * y - t * x ^ 2 / 2))
    (f' := fun t x => y / (2 * √t) * (x * f x * exp (√t * x * y - t * x ^ 2 / 2)) -
      x ^ 2 * f x * exp (√t * x * y - t * x ^ 2 / 2) / 2) (t₀ := lam)
    (u := Ioi 0) (Ioi_mem_nhds hlam) hf₁ hf₂
    (fun x _ t ht => ((hasDerivAt_exp_scalarChannelEnergy_lam ht x y).const_mul (f x)).congr_deriv
      (by ring))
  have hA : Integrable (fun x => y / (2 * √lam) * (x * f x * exp (√lam * x * y - lam * x ^ 2 / 2)))
      μ :=
    (integrable_mul_exp_scalarChannelEnergy hμ hlam.le (f := fun x => x * f x) (by fun_prop)
      y).const_mul _
  have hB : Integrable (fun x => x ^ 2 * f x * exp (√lam * x * y - lam * x ^ 2 / 2) / 2) μ :=
    (integrable_mul_exp_scalarChannelEnergy hμ hlam.le (f := fun x => x ^ 2 * f x) (by fun_prop)
      y).div_const 2
  rw [integral_sub hA hB, integral_const_mul, integral_div] at h
  exact h

/-- Uniform bound on the exponent for `0 ≤ t ≤ u`. -/
theorem exp_scalarChannelBound_le {t u : ℝ} (ht : t ∈ Icc 0 u) (y : ℝ) :
    exp (√t * R * |y| + t * R ^ 2 / 2) ≤ exp (u * R ^ 2 / 2) * exp (√u * R * |y|) := by
  have hR := TauCeti.nonneg_of_ae_abs_le hμ
  rw [← exp_add, add_comm]
  refine exp_le_exp.2 (add_le_add ?_ ?_)
  · gcongr
    exact ht.2
  · gcongr
    exact ht.2

theorem abs_scalarChannelMoment_pow_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (y : ℝ) :
    |Mom[k, μ, t, y]| ≤ R ^ k * exp (√t * R * |y| + t * R ^ 2 / 2) := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => x ^ k * exp (√t * x * y - t * x ^ 2 / 2))
    (C := R ^ k * exp (√t * R * |y| + t * R ^ 2 / 2)) (hμ.mono fun x hx => by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx k)
        (exp_le_exp.2 ((le_abs_self _).trans (abs_scalarChannelEnergy_le ht hx y)))
        (exp_pos _).le ((pow_nonneg (abs_nonneg x) k).trans (pow_le_pow_left₀ (abs_nonneg x) hx k)))
  simpa [] using h

end Prior

/-! ### Exponential growth of the channel quantities -/

theorem scalarChannelZ_eq_moment (μ : Measure ℝ) (lam y : ℝ) :
    Z[μ, lam, y] = Mom[0, μ, lam, y] := by
  simp []

section Growth

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {u : ℝ}
include hμ

theorem isExpBdd_moment_pow (k : ℕ) :
    IsExpBdd (Icc 0 u) (fun t y => Mom[k, μ, t, y]) := by
  have hR := TauCeti.nonneg_of_ae_abs_le hμ
  refine ⟨R ^ k * exp (u * R ^ 2 / 2), √u * R, by positivity, by positivity, fun t ht y => ?_⟩
  calc |Mom[k, μ, t, y]| ≤ R ^ k * exp (√t * R * |y| + t * R ^ 2 / 2) :=
        abs_scalarChannelMoment_pow_le hμ ht.1 k y
    _ ≤ R ^ k * (exp (u * R ^ 2 / 2) * exp (√u * R * |y|)) := by
        gcongr; exact exp_scalarChannelBound_le hμ ht y
    _ = R ^ k * exp (u * R ^ 2 / 2) * exp (√u * R * |y|) := by ring

theorem isExpBdd_Z : IsExpBdd (Icc 0 u) (fun t y => Z[μ, t, y]) := by
  simpa [scalarChannelZ_eq_moment] using isExpBdd_moment_pow hμ 0

theorem isExpBdd_Z_inv :
    IsExpBdd (Icc 0 u) (fun t y => (Z[μ, t, y])⁻¹) := by
  have hR := TauCeti.nonneg_of_ae_abs_le hμ
  refine ⟨exp (u * R ^ 2 / 2), √u * R, by positivity, by positivity, fun t ht y => ?_⟩
  have h1 := (scalarChannelZ_mem_Icc hμ ht.1 y).1
  rw [abs_of_pos (inv_pos.2 (scalarChannelZ_pos hμ ht.1 y))]
  calc (Z[μ, t, y])⁻¹ ≤ (exp (-(√t * R * |y| + t * R ^ 2 / 2)))⁻¹ :=
        inv_anti₀ (exp_pos _) h1
    _ = exp (√t * R * |y| + t * R ^ 2 / 2) := by rw [exp_neg, inv_inv]
    _ ≤ exp (u * R ^ 2 / 2) * exp (√u * R * |y|) := exp_scalarChannelBound_le hμ ht y

theorem isExpBdd_log_Z (hu : 0 ≤ u) :
    IsExpBdd (Icc 0 u) (fun t y => log (Z[μ, t, y])) := by
  have hR := TauCeti.nonneg_of_ae_abs_le hμ
  refine ⟨u * R ^ 2 / 2 + 1, √u * R, by positivity, by positivity, fun t ht y => ?_⟩
  have h := abs_log_integral_exp_le_of_ae_abs_le (μ := μ)
    (f := (fun x => √t * x * y - t * x ^ 2 / 2)) (C := √t * R * |y| + t * R ^ 2 / 2)
    (by fun_prop)
    (hμ.mono fun x hx => abs_scalarChannelEnergy_le ht.1 hx y)
  have h2 : √t * R * |y| + t * R ^ 2 / 2 ≤ √u * R * |y| + u * R ^ 2 / 2 := by
    gcongr <;> exact ht.2
  have hE := add_one_le_exp (√u * R * |y|)
  have hK : 0 ≤ u * R ^ 2 / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ u * R ^ 2 / 2 + 1)
  have hb : 0 ≤ √u * R * |y| := by positivity
  have hexpand : (u * R ^ 2 / 2 + 1) * (√u * R * |y| + 1) =
      u * R ^ 2 / 2 * (√u * R * |y|) + u * R ^ 2 / 2 + √u * R * |y| + 1 := by ring
  exact (h.trans h2).trans (by linarith [mul_nonneg hK hb])

end Growth

theorem isExpBdd_sqrt_inv {l u : ℝ} (hl : 0 < l) : IsExpBdd (Icc l u) (fun t _ => (√t)⁻¹) :=
  ⟨(√l)⁻¹, 0, by positivity, le_rfl, fun t ht y => by
    rw [zero_mul, exp_zero, mul_one, abs_of_pos (inv_pos.2 (sqrt_pos.2 (hl.trans_le ht.1)))]
    exact inv_anti₀ (sqrt_pos.2 hl) (sqrt_le_sqrt ht.1)⟩


/-! ### Power moments: derivatives and continuity -/

section PowerMoments

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

theorem hasDerivAt_scalarChannelMoment_pow_y (k : ℕ) (lam y : ℝ) :
    HasDerivAt (fun t => Mom[k, μ, lam, t])
      (√lam * (∫ x, (· ^ (k + 1)) x * exp (√lam * x * y - lam * x ^ 2 / 2) ∂μ)) y := by
  simpa [pow_succ'] using hasDerivAt_scalarChannelMoment_y hμ (f := (· ^ k)) (by fun_prop) lam y

theorem hasDerivAt_scalarChannelMoment_pow_lam (k : ℕ) (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (fun t => Mom[k, μ, t, y])
      (y / (2 * √lam) * (∫ x, (· ^ (k + 1)) x * exp (√lam * x * y - lam * x ^ 2 / 2) ∂μ) -
        (∫ x, (· ^ (k + 2)) x * exp (√lam * x * y - lam * x ^ 2 / 2) ∂μ) / 2) lam := by
  simpa [pow_succ', mul_assoc] using hasDerivAt_scalarChannelMoment_lam hμ (f := (· ^ k))
    (by fun_prop) hlam y

theorem continuous_scalarChannelMoment_pow (k : ℕ) (lam : ℝ) :
    Continuous fun y => Mom[k, μ, lam, y] :=
  continuous_iff_continuousAt.2 fun y =>
    (hasDerivAt_scalarChannelMoment_pow_y hμ k lam y).continuousAt

theorem continuous_scalarChannelZ (lam : ℝ) : Continuous fun y => Z[μ, lam, y] := by
  simpa [scalarChannelZ_eq_moment] using continuous_scalarChannelMoment_pow hμ 0 lam

theorem continuous_log_scalarChannelZ {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous fun y => log (Z[μ, lam, y]) :=
  (continuous_scalarChannelZ hμ lam).log fun y => (scalarChannelZ_pos hμ hlam y).ne'

end PowerMoments

/-- **The log-partition function of the scalar channel is integrable** when the statistician has the
prior `p` and the hidden value has the law `q`, both with bounded support. -/
theorem integrable_log_scalarChannelZ {p q : Measure ℝ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {R R' s : ℝ} (hp : ∀ᵐ x ∂p, |x| ≤ R) (hq : ∀ᵐ x ∂q, |x| ≤ R')
    (hs : 0 ≤ s) :
    Integrable (fun z : ℝ × ℝ => log (Z[p, s, (√s * z.1 + z.2)])) (q.prod (gaussianReal 0 1)) := by
  obtain ⟨C, c, -, hc, hb⟩ := isExpBdd_log_Z hp hs
  simpa only [one_mul] using (integrable_prod_scalarChannel hq hs (φ := fun _ => 1)
    continuous_const (continuous_log_scalarChannelZ hp hs) hc fun y => hb s ⟨hs, le_rfl⟩ y).1

/-! ### The free entropy in the observation coordinate -/

section Law

variable (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

/-- **Law transfer:** `𝔼 [φ(x₀) g(√lam x₀ + z)] = 𝔼_{y ∼ N(0,1)} [g(y) ∫ φ exp (energy) ∂μ]`. -/
theorem integral_prod_comp_add_eq_integral (hlam : 0 ≤ lam) {φ g : ℝ → ℝ} (hφ : Continuous φ)
    (hg : Continuous g) {C c : ℝ} (hc : 0 ≤ c) (hb : ∀ y, |g y| ≤ C * exp (c * |y|)) :
    ∫ p : ℝ × ℝ, φ p.1 * g (√lam * p.1 + p.2) ∂μ.prod (gaussianReal 0 1) =
      ∫ y, g y * (∫ x, φ x * exp (√lam * x * y - lam * x ^ 2 / 2) ∂μ) ∂gaussianReal 0 1 := by
  obtain ⟨h₁, h₂⟩ := integrable_prod_scalarChannel hμ hlam hφ hg hc hb
  rw [integral_prod_comp_add_eq (h := fun x₀ y => φ x₀ * g y) hlam h₁ h₂, integral_prod_symm _ h₂]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by ring)

end Law

/-- **Output law of the scalar channel.** For a hidden value `x₀ ∼ q`, the law of `√s x₀ + z` has
the density `Z[q, s, y]` with respect to the law `N(0, 1)` of the noise. No bound on the support of
the prior is needed. -/
theorem map_prod_gaussianReal_eq_withDensity (q : Measure ℝ) [IsFiniteMeasure q]
    {s : ℝ} (hs : 0 ≤ s) :
    (q.prod (gaussianReal 0 1)).map (fun z => √s * z.1 + z.2) = (gaussianReal 0 1).withDensity
      fun y => ENNReal.ofReal (Z[q, s, y]) := by
  have hint (y : ℝ) : Integrable (fun x => exp (√s * x * y - s * x ^ 2 / 2)) q := by
    refine .of_bound (by fun_prop) (exp (y ^ 2 / 2)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    nlinarith [sq_nonneg (√s * x - y), sq_sqrt hs]
  have hlaw (x : ℝ) : (gaussianReal 0 1).map (fun z => √s * x + z) =
      (gaussianReal 0 1).withDensity
        fun y => ENNReal.ofReal (exp (√s * x * y - s * x ^ 2 / 2)) := by
    have h := TauCeti.Probability.withDensity_exp_mul_sub_gaussianReal 0 1 (√s * x)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, sq_sqrt hs] at h
    rw [h, gaussianReal_map_const_add, zero_add]
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS, Measure.prod_apply (hS.preimage (by fun_prop)),
    withDensity_apply _ hS]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (hint _) (ae_of_all _ fun _ => (exp_pos _).le)]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← withDensity_apply _ hS, ← hlaw, Measure.map_apply (by fun_prop) hS]
  rfl

end ProbabilityTheory
