/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.ChiSquaredMean
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Probability.Moments.MGFAnalytic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# The logarithm and the square root of a normalized chi-square variable

For a real number `k > 0` of degrees of freedom the variable `χ²_k / k` has mean one. Its logarithm
has the negative mean `ψ(k / 2) - log (k / 2)`, where `ψ` is the digamma function, and its square
root has a mean less than one.

## Main results

* `ProbabilityTheory.integral_log_div_chiSquaredMeasure`: the mean of the logarithm.
* `ProbabilityTheory.integral_sqrt_div_chiSquaredMeasure_lt_one`: the mean of the square root is
  less than one.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped Topology

namespace Real

/-- The digamma function is strictly less than the logarithm on the positive half-line. -/
theorem digamma_lt_log {x : ℝ} (hx : 0 < x) : digamma x < log x := by
  have h1 := digamma_apply_add_one (Real.ne_neg_natCast_of_pos hx)
  have h2 := (digamma_le_log_le (by positivity : 0 < x + 1)).1
  have h3 : log (x + 1) = log x + log (1 + 1 / x) := by
    rw [← log_mul hx.ne' (by positivity)]
    congr 1
    field_simp
  have h4 := log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / x) (by simpa using hx.ne')
  linarith

end Real

namespace ProbabilityTheory

variable {k : ℝ}

/-- The exponential moments of `log (χ²_k / k)` are the real moments of `χ²_k / k`. -/
private theorem exp_mul_log_div_ae_eq (hk : 0 < k) (s : ℝ) :
    (fun x => Real.exp (s * Real.log (x / k))) =ᵐ[chiSquaredMeasure k] fun x => (x / k) ^ s := by
  filter_upwards [ae_pos_div_chiSquaredMeasure hk] with x hx
  rw [Real.rpow_def_of_pos hx, mul_comm]

private theorem zero_mem_interior_integrableExpSet_log_div (hk : 0 < k) :
    0 ∈ interior (integrableExpSet (fun x => Real.log (x / k)) (chiSquaredMeasure k)) := by
  refine mem_interior.2 ⟨Set.Ioi (-(k / 2)), fun s hs => ?_, isOpen_Ioi, by simpa using hk⟩
  refine (integrable_congr (exp_mul_log_div_ae_eq hk s)).2 ?_
  refine (((integrable_rpow_chiSquaredMeasure_iff hk s).2 hs).const_mul (k ^ s)⁻¹).congr ?_
  filter_upwards [ae_nonneg_chiSquaredMeasure k] with x hx
  rw [Real.div_rpow hx hk.le, div_eq_inv_mul]

/-- The logarithm of `χ²_k / k` is integrable. -/
theorem integrable_log_div_chiSquaredMeasure (hk : 0 < k) :
    Integrable (fun x => Real.log (x / k)) (chiSquaredMeasure k) :=
  integrable_of_mem_interior_integrableExpSet (zero_mem_interior_integrableExpSet_log_div hk)

/-- **The mean of `log (χ²_k / k)`** is `ψ(k / 2) - log (k / 2)`, where `ψ` is the digamma
function. -/
theorem integral_log_div_chiSquaredMeasure (hk : 0 < k) :
    ∫ x, Real.log (x / k) ∂chiSquaredMeasure k = Real.digamma (k / 2) - Real.log (k / 2) := by
  have hk2 := half_pos hk
  have hG := (Real.Gamma_pos_of_pos hk2).ne'
  have h1 : mgf (fun x => Real.log (x / k)) (chiSquaredMeasure k) =ᶠ[𝓝 0]
      fun s => (2 / k) ^ s * Real.Gamma (k / 2 + s) / Real.Gamma (k / 2) := by
    filter_upwards [lt_mem_nhds (neg_lt_zero.2 hk2)] with s hs
    rw [← integral_div_rpow_chiSquaredMeasure hk hs]
    exact integral_congr_ae (exp_mul_log_div_ae_eq hk s)
  have h2 : HasDerivAt (fun s => Real.Gamma (k / 2 + s)) (deriv Real.Gamma (k / 2)) 0 := by
    have h := (Real.differentiableAt_Gamma (s := k / 2 + 0)
      (Real.ne_neg_natCast_of_pos (by simpa using hk))).hasDerivAt.comp_const_add (k / 2) 0
    simpa using h
  have h3 := (((Real.hasStrictDerivAt_const_rpow (by positivity : 0 < 2 / k) 0).hasDerivAt.mul
    h2).div_const (Real.Gamma (k / 2))).deriv
  have h4 := deriv_mgf_zero (zero_mem_interior_integrableExpSet_log_div hk)
  rw [← h4, h1.deriv_eq]
  refine h3.trans ?_
  have hlog : Real.log (2 / k) = -Real.log (k / 2) := by rw [← inv_div k 2, Real.log_inv]
  simp only [Real.digamma_def, logDeriv_apply, hlog, Real.rpow_zero, add_zero]
  field_simp
  ring

/-- The mean of `log (χ²_k / k)` is negative. -/
theorem integral_log_div_chiSquaredMeasure_neg (hk : 0 < k) :
    ∫ x, Real.log (x / k) ∂chiSquaredMeasure k < 0 := by
  rw [integral_log_div_chiSquaredMeasure hk]
  exact sub_neg.2 (Real.digamma_lt_log (half_pos hk))

/-- The square root of `χ²_k / k` has a mean less than one. -/
theorem integral_sqrt_div_chiSquaredMeasure_lt_one (hk : 0 < k) :
    ∫ x, √(x / k) ∂chiSquaredMeasure k < 1 := by
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  have hi : Integrable (fun x => x / k) (chiSquaredMeasure k) := by
    simpa using integrable_div_pow_chiSquaredMeasure hk.le 1
  have hsq : ∀ᵐ x ∂chiSquaredMeasure k, √(x / k) ^ 2 = x / k := by
    filter_upwards [ae_pos_div_chiSquaredMeasure hk] with x hx
    exact Real.sq_sqrt hx.le
  have hs : MemLp (fun x => √(x / k)) 2 (chiSquaredMeasure k) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 ((integrable_congr hsq).2 hi)
  have hs1 := hs.integrable one_le_two
  have h1 : ∫ x, x / k ∂chiSquaredMeasure k = 1 := by
    simpa using integral_div_pow_chiSquaredMeasure hk 1
  have h2 : ∫ x, (√(x / k) - 1) ^ 2 ∂chiSquaredMeasure k =
      2 - 2 * ∫ x, √(x / k) ∂chiSquaredMeasure k := by
    have h : (fun x => (√(x / k) - 1) ^ 2) =ᵐ[chiSquaredMeasure k]
        fun x => x / k + 1 - 2 * √(x / k) := by
      filter_upwards [hsq] with x hx
      linear_combination hx
    have e1 := integral_sub (hi.add (integrable_const 1)) (hs1.const_mul 2)
    have e2 := integral_add hi (integrable_const (1 : ℝ))
    simp only [Pi.add_apply] at e1
    rw [e2, h1, integral_const_mul] at e1
    rw [integral_congr_ae h, e1]
    norm_num
  have h3 : 0 < ∫ x, (√(x / k) - 1) ^ 2 ∂chiSquaredMeasure k := by
    refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _)
      (hs.sub (memLp_const 1)).integrable_sq).2 ?_
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have hne : ∀ᵐ x ∂chiSquaredMeasure k, x ≠ k :=
      measure_eq_zero_iff_ae_notMem.1 (chiSquaredMeasure_singleton hk k)
    obtain ⟨x, hx, hxk⟩ := ((measure_eq_zero_iff_ae_notMem.1 h0).and hne).exists
    simp only [Function.mem_support, not_not, Pi.sub_apply, sq_eq_zero_iff, sub_eq_zero,
      Real.sqrt_eq_one, div_eq_one_iff_eq hk.ne'] at hx
    exact hxk hx
  linarith

end ProbabilityTheory

end
