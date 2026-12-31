/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Factorial moments and exponential moments

An exponential variable `X` with the rate `a` has the moments `E X ^ q = q! / a ^ q` and the moment
generating function `1 / (1 - t / a)`. The theorems of this file compare the corresponding
bounds for other variables. The bound for the moments implies the bound for the moment generating
function with the same `a`, also for variables with values of both signs. The converse costs the
factor `2 ^ (q + 1)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 2.22 and 2.23.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Nat Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {a t : ℝ}

/-- **An exponential moment from factorial moments**: if `E X ^ q ≤ q! / a ^ q` for all natural
numbers `q`, then `exp |t X|` is integrable for `|t| < a`. -/
theorem integrable_exp_mul_of_integral_pow_le_factorial (ha : 0 < a)
    (hi : ∀ q : ℕ, Integrable (fun ω ↦ X ω ^ q) μ)
    (h : ∀ q : ℕ, ∫ ω, X ω ^ q ∂μ ≤ q ! / a ^ q) (ht : |t| < a) :
    Integrable (fun ω ↦ exp |t * X ω|) μ := by
  have hX : AEMeasurable X μ := by simpa using (hi 1).aemeasurable
  have hr0 : 0 ≤ (t / a) ^ 2 := sq_nonneg _
  have hr1 : (t / a) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos ha]
    exact (div_lt_one ha).2 ht
  have hterm (n : ℕ) : 0 ≤ fun ω ↦ (t * X ω) ^ (2 * n) / (2 * n)! := fun ω ↦
    div_nonneg ((even_two_mul n).pow_nonneg _) (by positivity)
  have hcosh : Integrable (fun ω ↦ cosh (t * X ω)) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ (cosh_pos _).le)]
    have h1 (ω : Ω) : ENNReal.ofReal (cosh (t * X ω)) =
        ∑' n : ℕ, ENNReal.ofReal ((t * X ω) ^ (2 * n) / (2 * n)!) := by
      rw [← (hasSum_cosh (t * X ω)).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm n ω) (hasSum_cosh _).summable]
    simp only [h1]
    rw [lintegral_tsum fun n ↦ by fun_prop]
    refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_)
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hr0 n)
        (summable_geometric_of_lt_one hr0 hr1) ▸ ENNReal.ofReal_lt_top)
    have h2 : Integrable (fun ω ↦ (t * X ω) ^ (2 * n) / (2 * n)!) μ := by
      simpa only [mul_pow] using ((hi (2 * n)).const_mul _).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ (hterm n))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [mul_pow]
    rw [integral_div, integral_const_mul, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h (2 * n)) ((even_two_mul n).pow_nonneg t)).trans_eq ?_
    rw [div_pow, div_pow, pow_mul, pow_mul]
    ring
  refine (hcosh.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
  rw [norm_of_nonneg (exp_pos _).le, cosh_eq]
  linarith [exp_abs_le (t * X ω)]

/-- **The moment generating function from factorial moments**: if `E X ^ q ≤ q! / a ^ q` for all
natural numbers `q`, then `E exp (t X) ≤ 1 / (1 - t / a)` for `0 ≤ t < a`, as for an exponential
variable. -/
theorem mgf_le_inv_one_sub_of_integral_pow_le_factorial [IsProbabilityMeasure μ] (ha : 0 < a)
    (hi : ∀ q : ℕ, Integrable (fun ω ↦ X ω ^ q) μ)
    (h : ∀ q : ℕ, ∫ ω, X ω ^ q ∂μ ≤ q ! / a ^ q) (ht0 : 0 ≤ t) (ht : t < a) :
    mgf X μ t ≤ 1 / (1 - t / a) := by
  have hexp := integrable_exp_mul_of_integral_pow_le_factorial ha hi h
    ((abs_of_nonneg ht0).trans_lt ht)
  have hX : AEMeasurable X μ := by simpa using (hi 1).aemeasurable
  have h1 : Tendsto (fun N : ℕ ↦ ∫ ω, ∑ q ∈ Finset.range N, ((t * X ω) ^ q / q !) ∂μ) atTop
      (𝓝 (mgf X μ t)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun N ↦ by fun_prop) hexp
      (fun N ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_)
        (sum_le_exp_of_nonneg (abs_nonneg (t * X ω)) N))
      simp
    · rw [exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (t * X ω)).tendsto_sum_nat
  have hr0 : 0 ≤ t / a := by positivity
  refine le_of_tendsto' h1 fun N ↦ ?_
  have hq (q : ℕ) : Integrable (fun ω ↦ (t * X ω) ^ q / q !) μ := by
    simpa only [mul_pow] using ((hi q).const_mul _).div_const _
  rw [integral_finsetSum _ fun q _ ↦ hq q, one_div,
    ← tsum_geometric_of_lt_one hr0 ((div_lt_one ha).2 ht)]
  refine (Finset.sum_le_sum fun q _ ↦ ?_).trans ((summable_geometric_of_lt_one hr0
    ((div_lt_one ha).2 ht)).sum_le_tsum _ fun q _ ↦ pow_nonneg hr0 q)
  simp only [mul_pow]
  rw [integral_div, integral_const_mul, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h q) (pow_nonneg ht0 q)).trans_eq ?_
  rw [div_pow]
  ring

/-- **Factorial moments from the moment generating function**: if `X ≥ 0` satisfies
`E exp (t X) ≤ 1 / (1 - t / a)` for `t = a / 2`, then `E X ^ q ≤ 2 ^ (q + 1) q! / a ^ q`. -/
theorem integral_pow_le_of_mgf_le_inv_one_sub (hX0 : 0 ≤ᵐ[μ] X) (ha : 0 < a)
    (hint : Integrable (fun ω ↦ exp (a / 2 * X ω)) μ) (h : mgf X μ (a / 2) ≤ 1 / (1 - a / 2 / a))
    (q : ℕ) : ∫ ω, X ω ^ q ∂μ ≤ 2 ^ (q + 1) * (q ! / a ^ q) := by
  have h2 : 1 / (1 - a / 2 / a) = 2 := by
    field_simp
    norm_num
  refine (integral_pow_le_factorial_div_pow_mul_integral_exp hX0 (half_pos ha) hint q).trans
    ((mul_le_mul_of_nonneg_left (h.trans_eq h2) (by positivity)).trans_eq ?_)
  rw [div_pow]
  field_simp
  ring

end ProbabilityTheory
