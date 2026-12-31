/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionUniversality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# An upper bound of the mean log-partition function by `log cosh`

Let `a k` be functions on a finite measure space with `|a k| ≤ A k`, and let `x k` be independent
random variables with symmetric laws. Then

`𝔼 log ∫ exp (∑ₖ x k * a k) dη ≤ log η(α) + ∑ₖ 𝔼 log cosh (A k * x k)`.

There is no other condition on the functions `a k`. If `a k` has only the values `A k` and `-A k`,
then the difference of the two sides is `-𝔼 log` of the mean of the product of the factors
`1 + tanh (x k * a k)`, and the proof is Jensen's inequality for this product, which has the mean
`1`. For other functions, `exp (x a) ≤ cosh (A x) + (a / A) sinh (A x)` by convexity.

## Main results

* `ProbabilityTheory.integral_log_integral_exp_sum_mul_le`: the bound, for laws such that
  `tanh (A k * x k)` has the mean `0`.
* `ProbabilityTheory.integral_log_integral_exp_sum_mul_le_of_isNegInvariant`: the bound for
  symmetric laws.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], Proposition 6.2, for the energies of the Edwards-Anderson model.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η]
  {a : ι → α → ℝ} {A : ι → ℝ}

/-- If `|s| ≤ A`, then `exp (x s) ≤ cosh (A x) (1 + s / A tanh (A x))`. For `A = 0` the quotient is
`0`. -/
private theorem exp_mul_le_cosh_mul {s A : ℝ} (hs : |s| ≤ A) (x : ℝ) :
    Real.exp (x * s) ≤ Real.cosh (A * x) * (1 + s / A * Real.tanh (A * x)) := by
  have hA := (abs_nonneg s).trans hs
  have h1 : |s / A| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hA]
    exact div_le_one_of_le₀ hs hA
  have h2 : s / A * (A * x) = x * s := by
    rcases hA.eq_or_lt with rfl | hA
    · simp [abs_nonpos_iff.1 hs]
    · field_simp
  calc _ = Real.exp (s / A * (A * x)) := by rw [h2]
    _ ≤ Real.cosh (A * x) + s / A * Real.sinh (A * x) := Real.exp_mul_le_cosh_add_mul_sinh h1 _
    _ = _ := by rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (A * x)).ne']

omit [IsFiniteMeasure η] in
/-- The hyperbolic tangent of a multiple of the variable is integrable for a probability measure. -/
private theorem integrable_tanh_const_mul {ν : Measure ℝ} [IsProbabilityMeasure ν] (c : ℝ) :
    Integrable (fun x => Real.tanh (c * x)) ν :=
  .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun _ => (Real.abs_tanh_lt_one _).le)

/-- The product of the factors `1 + a k / A k * tanh (A k * x k)` is integrable. -/
private theorem integrable_prod_one_add_mul_tanh (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) {μ : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)] :
    Integrable (fun p : (ι → ℝ) × α => ∏ k, (1 + a k p.2 / A k * Real.tanh (A k * p.1 k)))
      ((Measure.pi μ).prod η) := by
  have hm (k : ι) : AEMeasurable (fun p : (ι → ℝ) × α => a k p.2) ((Measure.pi μ).prod η) :=
    (ha k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine .of_bound (Finset.aemeasurable_fun_prod _ fun k _ => (((hm k).div_const _).mul
    (by fun_prop)).const_add 1).aestronglyMeasurable (∏ _k : ι, (2 : ℝ)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 hA)] with p hp
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
  have h1 : |a k p.2 / A k| ≤ 1 := by
    rw [abs_div]
    exact div_le_one_of_le₀ ((hp k).trans (le_abs_self _)) (abs_nonneg _)
  have h2 := mul_le_mul h1 (Real.abs_tanh_lt_one (A k * p.1 k)).le (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at h2
  exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)

/-- The exponential of `∑ₖ x k * a k` is integrable. -/
private theorem integrable_exp_sum_mul_of_ae_abs_le (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) (x : ι → ℝ) :
    Integrable (fun σ => Real.exp (∑ k, x k * a k σ)) η := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm (a _ _)] using
    integrable_exp_sum_inner_of_ae_norm_le (F := fun _ => ℝ)
      (fun k => (ha k).aestronglyMeasurable) hA x

/-- For fixed values of the variables, the log-partition function is at most the sum of the
`log cosh (A k * x k)` plus `log m + J / m - 1`, where `m` is the total mass and `J` is the integral
of the product of the factors `1 + a k / A k * tanh (A k * x k)`. -/
private theorem log_integral_exp_sum_mul_le [NeZero η] (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) {x : ι → ℝ}
    (hx : Integrable (fun σ => ∏ k, (1 + a k σ / A k * Real.tanh (A k * x k))) η) :
    Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) ≤ ∑ k, Real.log (Real.cosh (A k * x k)) +
      (Real.log (η.real Set.univ) +
        ((∫ σ, ∏ k, (1 + a k σ / A k * Real.tanh (A k * x k)) ∂η) / η.real Set.univ - 1)) := by
  have hm0 : 0 < η.real Set.univ := measureReal_univ_pos
  have hI : 0 < ∫ σ, Real.exp (∑ k, x k * a k σ) ∂η :=
    integral_exp_pos (integrable_exp_sum_mul_of_ae_abs_le ha hA x)
  have hC : 0 < ∏ k, Real.cosh (A k * x k) := Finset.prod_pos fun k _ => Real.cosh_pos _
  have hle : ∫ σ, Real.exp (∑ k, x k * a k σ) ∂η ≤
      (∏ k, Real.cosh (A k * x k)) * ∫ σ, ∏ k, (1 + a k σ / A k * Real.tanh (A k * x k)) ∂η := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_exp_sum_mul_of_ae_abs_le ha hA x) (hx.const_mul _) ?_
    filter_upwards [ae_all_iff.2 hA] with σ hσ
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k _ =>
      exp_mul_le_cosh_mul (hσ k) (x k)
  have hJ : 0 < ∫ σ, ∏ k, (1 + a k σ / A k * Real.tanh (A k * x k)) ∂η :=
    pos_of_mul_pos_right (hI.trans_le hle) hC.le
  refine (Real.log_le_log hI hle).trans ?_
  rw [Real.log_mul hC.ne' hJ.ne', Real.log_prod fun k _ => (Real.cosh_pos _).ne']
  have := Real.log_le_sub_one_of_pos (div_pos hJ hm0)
  rw [Real.log_div hJ.ne' hm0.ne'] at this
  linarith

/-- **An upper bound of the mean log-partition function.** Let `|a k| ≤ A k` almost everywhere for a
finite measure `η ≠ 0`, and let the `x k` be independent integrable random variables such that
`tanh (A k * x k)` has the mean `0`. Then
`𝔼 log ∫ exp (∑ₖ x k * a k) dη ≤ log η(α) + ∑ₖ 𝔼 log cosh (A k * x k)`. -/
theorem integral_log_integral_exp_sum_mul_le [NeZero η] (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) {μ : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, Integrable (fun x => x) (μ k)) (h0 : ∀ k, ∫ x, Real.tanh (A k * x) ∂μ k = 0) :
    ∫ x, Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) ∂Measure.pi μ ≤
      Real.log (η.real Set.univ) + ∑ k, ∫ x, Real.log (Real.cosh (A k * x)) ∂μ k := by
  set m := η.real Set.univ with hm
  have hm0 : 0 < m := measureReal_univ_pos
  -- the product of the factors `1 + a k / A k * tanh (A k * x k)` and its mean over `σ`
  let Y : (ι → ℝ) × α → ℝ := fun p => ∏ k, (1 + a k p.2 / A k * Real.tanh (A k * p.1 k))
  have hYi : Integrable Y ((Measure.pi μ).prod η) := integrable_prod_one_add_mul_tanh ha hA
  have hYm : ∫ x, ∫ σ, Y (x, σ) ∂η ∂Measure.pi μ = m := by
    rw [integral_integral_swap hYi]
    have (σ : α) : ∫ x, Y (x, σ) ∂Measure.pi μ = 1 := by
      simp only [Y]
      rw [integral_fintype_prod_eq_prod fun k x => 1 + a k σ / A k * Real.tanh (A k * x)]
      refine Finset.prod_eq_one fun k _ => ?_
      rw [integral_add (integrable_const _) ((integrable_tanh_const_mul _).const_mul _),
        integral_const_mul, h0]
      simp
    simp [this, hm]
  have hlog : ∀ᵐ x ∂Measure.pi μ, Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) ≤
      ∑ k, Real.log (Real.cosh (A k * x k)) + (Real.log m + ((∫ σ, Y (x, σ) ∂η) / m - 1)) := by
    filter_upwards [hYi.prod_right_ae] with x hx
    exact log_integral_exp_sum_mul_le ha hA hx
  have hc (k : ι) : Integrable (fun x => Real.log (Real.cosh (A k * x))) (μ k) :=
    ((hμ k).const_mul (A k)).mono (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.log_cosh_nonneg _)]
        exact Real.log_cosh_le_abs _)
  have hs : Integrable (fun x : ι → ℝ => ∑ k, Real.log (Real.cosh (A k * x k))) (Measure.pi μ) :=
    integrable_finsetSum _ fun k _ => integrable_comp_eval (μ := μ) (hc k)
  have hJi : Integrable (fun x => (∫ σ, Y (x, σ) ∂η) / m - 1) (Measure.pi μ) :=
    (hYi.integral_prod_left.div_const m).sub (integrable_const 1)
  refine (integral_mono_ae ?_ (hs.add ((integrable_const _).add hJi)) hlog).trans_eq ?_
  · simpa only [RCLike.inner_apply, conj_trivial, mul_comm (a _ _)] using
      integrable_log_integral_exp_sum_inner (F := fun _ => ℝ)
        (fun k => (ha k).aestronglyMeasurable) hA fun k => (hμ k).norm
  · have he (k : ι) := integral_comp_eval (μ := μ) (i := k) (hc k).aestronglyMeasurable
    have hJ0 : ∫ x, ((∫ σ, Y (x, σ) ∂η) / m - 1) ∂Measure.pi μ = 0 := by
      rw [integral_sub (hYi.integral_prod_left.div_const m) (integrable_const 1), integral_div, hYm,
        div_self hm0.ne']
      simp
    rw [integral_add' hs ((integrable_const _).add hJi), integral_add' (integrable_const _) hJi,
      hJ0, integral_finsetSum _ fun k _ => integrable_comp_eval (μ := μ) (hc k)]
    simp only [he, integral_const, probReal_univ, one_smul, add_zero]
    exact add_comm _ _

/-- **An upper bound of the mean log-partition function for symmetric laws.** Let `|a k| ≤ A k`
almost everywhere for a finite measure `η ≠ 0`, and let the `x k` be independent integrable random
variables with symmetric laws. Then
`𝔼 log ∫ exp (∑ₖ x k * a k) dη ≤ log η(α) + ∑ₖ 𝔼 log cosh (A k * x k)`. -/
theorem integral_log_integral_exp_sum_mul_le_of_isNegInvariant [NeZero η]
    (ha : ∀ k, AEMeasurable (a k) η) (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) {μ : ι → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, (μ k).IsNegInvariant]
    (hμ : ∀ k, Integrable (fun x => x) (μ k)) :
    ∫ x, Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) ∂Measure.pi μ ≤
      Real.log (η.real Set.univ) + ∑ k, ∫ x, Real.log (Real.cosh (A k * x)) ∂μ k := by
  refine integral_log_integral_exp_sum_mul_le ha hA hμ fun k => ?_
  have h := integral_neg_eq_self (fun x => Real.tanh (A k * x)) (μ k)
  simp only [mul_neg, Real.tanh_neg, integral_neg] at h
  linarith

end ProbabilityTheory
