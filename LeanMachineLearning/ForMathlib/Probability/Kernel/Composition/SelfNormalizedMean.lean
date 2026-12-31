/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Self-normalized deviations of conditional means

Let `D ^ 2 ≤ W * U` with `W, U ≥ 0`, so that `U` bounds the self-normalized square `D ^ 2 / W`. By
the inequality of Cauchy and Schwarz the conditional means satisfy the same inequality. Hence an
exponential moment of `U` bounds the deviations of the conditional mean of `D` on the scale of the
square root of the conditional mean of `W`, and no constant is lost.

The conditional means are integrals against a Markov kernel.

## Main results

* `ProbabilityTheory.sq_integral_le_integral_mul_integral`: the inequality for the means.
* `ProbabilityTheory.measureReal_mul_sqrt_integral_le_abs_integral_le`: the tail bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 12.4, in a corrected form.
* D. Panchenko, *Symmetrization approach to concentration inequalities for empirical processes*,
  Ann. Probab. 31 (2003).
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

/-- If `D ^ 2 ≤ W * U` with integrable `W, U ≥ 0`, then the means satisfy the same inequality. -/
theorem sq_integral_le_integral_mul_integral {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {D W U : β → ℝ} (hW : Integrable W ν) (hU : Integrable U ν) (hW0 : 0 ≤ᵐ[ν] W)
    (hU0 : 0 ≤ᵐ[ν] U) (h : ∀ᵐ y ∂ν, D y ^ 2 ≤ W y * U y) :
    (∫ y, D y ∂ν) ^ 2 ≤ (∫ y, W y ∂ν) * ∫ y, U y ∂ν := by
  have hsq {V : β → ℝ} (hV0 : 0 ≤ᵐ[ν] V) : (fun y ↦ √(V y) ^ 2) =ᵐ[ν] V :=
    hV0.mono fun y hy ↦ sq_sqrt hy
  have hL {V : β → ℝ} (hV : Integrable V ν) (hV0 : 0 ≤ᵐ[ν] V) : MemLp (fun y ↦ √(V y)) 2 ν :=
    (memLp_two_iff_integrable_sq (continuous_sqrt.comp_aestronglyMeasurable hV.1)).2
      (hV.congr (hsq hV0).symm)
  have h1 : |∫ y, D y ∂ν| ≤ ∫ y, √(W y) * √(U y) ∂ν := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun y ↦ abs_nonneg _) ((hL hW hW0).integrable_mul (hL hU hU0)) ?_)
    filter_upwards [h, hW0] with y hy hWy
    exact (abs_le_sqrt hy).trans_eq (sqrt_mul hWy _)
  have h2 := abs_integral_mul_le_of_integral_sq_le (hL hW hW0) (hL hU hU0)
    (sqrt_nonneg (∫ y, W y ∂ν)) (sqrt_nonneg (∫ y, U y ∂ν))
    (by rw [integral_congr_ae (hsq hW0), sq_sqrt (integral_nonneg_of_ae hW0)])
    (by rw [integral_congr_ae (hsq hU0), sq_sqrt (integral_nonneg_of_ae hU0)])
  rw [← sq_abs, ← sq_sqrt (integral_nonneg_of_ae hW0), ← sq_sqrt (integral_nonneg_of_ae hU0),
    ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans ((le_abs_self _).trans h2)) 2

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsFiniteMeasure μ]
  {κ : Kernel α β} [IsMarkovKernel κ] {D W U : α × β → ℝ}

/-- **Self-normalized deviations of conditional means.** Let `D ^ 2 ≤ W * U` with `W, U ≥ 0`. Then
the conditional mean of `D` is nonzero and at least `s` times the square root of the conditional
mean of `W` with probability at most `exp (-c s ^ 2)` times the mean of `exp (c U)`. -/
theorem measureReal_mul_sqrt_integral_le_abs_integral_le (hW : Integrable W (μ ⊗ₘ κ))
    (hW0 : 0 ≤ᵐ[μ ⊗ₘ κ] W) (hUm : AEStronglyMeasurable U (μ ⊗ₘ κ)) (hU0 : 0 ≤ᵐ[μ ⊗ₘ κ] U)
    (h : ∀ᵐ p ∂μ ⊗ₘ κ, D p ^ 2 ≤ W p * U p) {c : ℝ} (hc : 0 < c)
    (hU : Integrable (fun p ↦ exp (c * U p)) (μ ⊗ₘ κ)) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {x | ∫ y, D (x, y) ∂κ x ≠ 0 ∧ s * √(∫ y, W (x, y) ∂κ x) ≤ |∫ y, D (x, y) ∂κ x|} ≤
      exp (-(c * s ^ 2)) * ∫ p, exp (c * U p) ∂μ ⊗ₘ κ := by
  have hUi : Integrable U (μ ⊗ₘ κ) := by
    refine (hU.const_mul c⁻¹).mono' hUm (hU0.mono fun p (hp : 0 ≤ U p) ↦ ?_)
    rw [norm_of_nonneg hp, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    linarith only [add_one_le_exp (c * U p)]
  have hsec {V : α × β → ℝ} (hV : Integrable V (μ ⊗ₘ κ)) :=
    ((Measure.integrable_compProd_iff hV.1).1 hV).1
  -- On the event, the conditional mean of `U` is at least `s ^ 2`.
  have key : ∀ᵐ x ∂μ,
      (∫ y, D (x, y) ∂κ x ≠ 0 ∧ s * √(∫ y, W (x, y) ∂κ x) ≤ |∫ y, D (x, y) ∂κ x|) →
        exp (c * s ^ 2) ≤ ∫ y, exp (c * U (x, y)) ∂κ x := by
    filter_upwards [hsec hW, hsec hUi, hsec hU, Measure.ae_ae_of_ae_compProd hW0,
      Measure.ae_ae_of_ae_compProd hU0, Measure.ae_ae_of_ae_compProd h]
      with x hWx hUx hEx hW0x hU0x hx ⟨hD, hsD⟩
    have h1 := sq_integral_le_integral_mul_integral hWx hUx hW0x hU0x hx
    have hWn : 0 ≤ ∫ y, W (x, y) ∂κ x := integral_nonneg_of_ae hW0x
    have h2 : (∫ y, W (x, y) ∂κ x) * s ^ 2 ≤ (∫ y, W (x, y) ∂κ x) * ∫ y, U (x, y) ∂κ x := by
      have h3 := pow_le_pow_left₀ (by positivity) hsD 2
      rw [mul_pow, sq_sqrt hWn, sq_abs] at h3
      linarith only [h1, h3]
    have hWp : 0 < ∫ y, W (x, y) ∂κ x := by
      refine hWn.lt_of_ne fun h0 ↦ ?_
      rw [← h0, zero_mul] at h1
      exact (sq_pos_of_ne_zero hD).not_ge h1
    have h4 := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun y ↦ mem_univ (c * U (x, y))) (hUx.const_mul c) hEx
    rw [integral_const_mul] at h4
    exact (exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h2 hWp) hc.le)).trans h4
  have hout : Integrable (fun x ↦ ∫ y, exp (c * U (x, y)) ∂κ x) μ := by
    simpa only [norm_eq_abs, abs_exp] using ((Measure.integrable_compProd_iff hU.1).1 hU).2
  have h5 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x ↦ integral_nonneg fun y ↦ (exp_pos (c * U (x, y))).le)
    hout (exp (c * s ^ 2))
  rw [← Measure.integral_compProd hU] at h5
  rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀' (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (key.mono fun _ hx ↦ hx)))
    (exp_pos _).le).trans h5

end ProbabilityTheory
