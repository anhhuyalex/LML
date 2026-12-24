/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Tilted

/-!
# Derivatives of the logarithm of a Gaussian smoothing

For a bounded nonnegative likelihood `ψ` (not necessarily differentiable), the first two derivatives
in `ω` of `log Z(ω)`, `Z(ω) = ∫ ψ dN(ω, v)`, are expressed by the mean and variance of the posterior
`ψ · N(ω, v) / Z(ω)`. This is the exponential family with base measure `ψ · N(0, v)`.

## Main results

* `ProbabilityTheory.hasDerivAt_log_integral_gaussianReal`: `∂ log Z = (E[z] - ω) / v`.
* `ProbabilityTheory.hasDerivAt_posteriorMean_sub_div`: `∂² log Z = Var[z] / v² - 1 / v`.
-/

public section

open MeasureTheory Set Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {v : ℝ≥0} {ψ : ℝ → ℝ} {C : ℝ}

/-- Shifting the mean of a Gaussian is an exponential tilt. -/
private theorem integral_gaussianReal_eq_exp_mul_integral (hv : v ≠ 0) (g : ℝ → ℝ) (ω : ℝ) :
    ∫ z, g z ∂gaussianReal ω v =
      exp (-(ω ^ 2 / (2 * v))) * ∫ z, exp (ω / v * z) * g z ∂gaussianReal 0 v := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have h : exp (-(z - ω) ^ 2 / (2 * v)) =
      exp (-(ω ^ 2 / (2 * v))) * exp (ω / v * z) * exp (-(z - 0) ^ 2 / (2 * v)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  simp only [gaussianPDFReal, smul_eq_mul, h]
  ring

/-- The smoothing of `ψ` is the moment generating function of the base measure `ψ · N(0, v)`. -/
private theorem integral_gaussianReal_eq_exp_mul_mgf (hv : v ≠ 0) (hψm : Measurable ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (ω : ℝ) :
    ∫ z, ψ z ∂gaussianReal ω v = exp (-(ω ^ 2 / (2 * v))) *
      mgf id ((gaussianReal 0 v).withDensity fun z => ENNReal.ofReal (ψ z)) (ω / v) := by
  rw [integral_gaussianReal_eq_exp_mul_integral hv, mgf,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal (hψ0 z), mul_comm]

/-- Every exponential moment of the base measure is finite. -/
private theorem integrableExpSet_withDensity_gaussianReal (hψm : Measurable ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψC : ∀ z, ψ z ≤ C) :
    integrableExpSet id ((gaussianReal 0 v).withDensity fun z => ENNReal.ofReal (ψ z)) = univ := by
  refine eq_univ_of_forall fun t => ?_
  change Integrable (fun z => exp (t * id z)) _
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hψ0 _), smul_eq_mul, id_eq]
  refine (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t).bdd_mul
    hψm.aestronglyMeasurable (c := C) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (hψ0 z)]
  exact hψC z

/-- **The first derivative of the log-smoothing** (equation (D.14) of the Loureiro notes). -/
theorem hasDerivAt_log_integral_gaussianReal (hv : v ≠ 0) (hψm : Measurable ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψC : ∀ z, ψ z ≤ C) (hpos : 0 < ∫ z, ψ z ∂gaussianReal 0 v) (ω : ℝ) :
    HasDerivAt (fun w => log (∫ z, ψ z ∂gaussianReal w v))
      (((∫ z, z ∂(((gaussianReal 0 v).withDensity fun z => ENNReal.ofReal (ψ z)).tilted
        fun z => ω / v * z)) - ω) / v) ω := by
  set μ := (gaussianReal 0 v).withDensity fun z => ENNReal.ofReal (ψ z) with hμ
  have hint (t : ℝ) : t ∈ interior (integrableExpSet id μ) := by
    rw [hμ, integrableExpSet_withDensity_gaussianReal hψm hψ0 hψC, interior_univ]
    exact mem_univ t
  have hmgf (t : ℝ) : 0 < mgf id μ t := by
    refine mgf_pos' (fun h0 => ?_) (interior_subset (s := integrableExpSet id μ) (hint t))
    have h := integral_gaussianReal_eq_exp_mul_mgf hv hψm hψ0 0
    rw [← hμ, h0, mgf_zero_measure, Pi.zero_apply, mul_zero] at h
    exact hpos.ne' h
  have hlog : (fun w => log (∫ z, ψ z ∂gaussianReal w v)) =
      fun w => -(w ^ 2 / (2 * v)) + cgf id μ (w / v) := by
    funext w
    rw [integral_gaussianReal_eq_exp_mul_mgf hv hψm hψ0, log_mul (exp_ne_zero _) (hmgf _).ne',
      log_exp, cgf]
  have hcgf : HasDerivAt (cgf id μ) (deriv (cgf id μ) (ω / v)) (ω / v) :=
    (analyticAt_cgf (hint _)).differentiableAt.hasDerivAt
  have h := (((hasDerivAt_pow 2 ω).div_const (2 * v)).neg).add
    (hcgf.comp ω ((hasDerivAt_id' ω).div_const (v : ℝ)))
  have hm := integral_tilted_mul_self (hint (ω / v))
  simp only [id_eq] at hm
  rw [hlog, hm]
  refine h.congr_deriv ?_
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  push_cast
  field_simp
  ring

/-- **The second derivative of the log-smoothing** (equation (D.15) of the Loureiro notes). -/
theorem hasDerivAt_posteriorMean_sub_div (hψm : Measurable ψ) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hψC : ∀ z, ψ z ≤ C) (ω : ℝ) :
    HasDerivAt (fun w => ((∫ z, z ∂(((gaussianReal 0 v).withDensity fun z =>
        ENNReal.ofReal (ψ z)).tilted fun z => w / v * z)) - w) / v)
      (Var[id; ((gaussianReal 0 v).withDensity fun z => ENNReal.ofReal (ψ z)).tilted
        fun z => ω / v * z] / v ^ 2 - 1 / v) ω := by
  set μ := (gaussianReal 0 v).withDensity fun z => ENNReal.ofReal (ψ z) with hμ
  have hint (t : ℝ) : t ∈ interior (integrableExpSet id μ) := by
    rw [hμ, integrableExpSet_withDensity_gaussianReal hψm hψ0 hψC, interior_univ]
    exact mem_univ t
  have hmean : (fun w => ((∫ z, z ∂μ.tilted fun z => w / v * z) - w) / v) =
      fun w : ℝ => (deriv (cgf id μ) (w / v) - w) / v := by
    funext w
    have h := integral_tilted_mul_self (hint (w / v))
    simp only [id_eq] at h
    rw [h]
  have h2 : HasDerivAt (deriv (cgf id μ)) (iteratedDeriv 2 (cgf id μ) (ω / v)) (ω / v) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticAt_cgf (hint _)).deriv.differentiableAt.hasDerivAt
  have hvar := variance_tilted_mul (hint (ω / v))
  simp only [id_eq] at hvar
  rw [hmean, hvar]
  refine (((h2.comp ω ((hasDerivAt_id' ω).div_const (v : ℝ))).sub
    (hasDerivAt_id' ω)).div_const (v : ℝ)).congr_deriv ?_
  ring

end ProbabilityTheory
