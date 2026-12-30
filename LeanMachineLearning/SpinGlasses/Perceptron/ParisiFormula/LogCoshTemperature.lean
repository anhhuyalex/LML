/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionHarnack
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The variational value of two layers of signs as a function of the inverse temperature

The activation `log cosh (β x)` of the Ising perceptron describes a machine with two layers of
signs. For it the pattern functional at a path `q` is `β² / 2 + ℓ (β² q)`, where `ℓ` is the field
functional, whose conjugate is the entropy `S`. So the variational value is
`α β² / 2 + inf (α ℓ (β² q) + S(q))`.

If `β` is increased to `b` and the path `q` is scaled by `β² / b²`, then the pattern functional only
increases by the constant `(b² - β²) / 2`, and the entropy decreases at least linearly. So the value
increases by less than the annealed value `α β² / 2`, as soon as the entropy of the almost optimal
paths is bounded below by a positive number. This holds if the value is not annealed, because
`(∫ q)² / 4 ≤ S(q)` and `-ℓ (β² q) ≤ β² ∫ q / 2`.

## Main results

* `SpinGlasses.stepPathRecursion_log_cosh_mul`: the pattern functional is `β² / 2 + ℓ (β² q)`.
* `SpinGlasses.isingEntropy_const_mul_le`: `S (c q) ≤ c S(q)` for `0 ≤ c ≤ 1`.
* `SpinGlasses.perceptronParisiValue_log_cosh_le_add`: the upper bound for the increase.

## References

No source was found for these statements. The Parisi formula of the perceptron is in OpenAI, *The
free energy of the Ising random perceptron*, 2026.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {α β b c : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- **The pattern functional of `log cosh (β x)` is the field functional.** For a step path `q` with
values in `[0, 1]` the value of the recursion is `β² / 2 + ℓ (β² q)`. -/
theorem stepPathRecursion_log_cosh_mul (h : IsStepPath k ζ q) (hq : q k ≤ 1) (β : ℝ) :
    stepPathRecursion (fun x => Real.log (Real.cosh (β * x))) 1 k ζ q =
      β ^ 2 / 2 + isingFieldFunctional k ζ fun p => β ^ 2 * q p := by
  have hs (p : ℕ) : √(β ^ 2 * q (p + 1) - β ^ 2 * q p) = |β| * √(q (p + 1) - q p) := by
    rw [← mul_sub, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
  have hL := lipschitzWith_log_cosh_sub_const (β ^ 2 * q k / 2)
  have e (x : ℝ) : Real.log (∫ y, Real.exp (Real.log (Real.cosh (β * (x + √(1 - q k) * y))))
      ∂gaussianReal 0 1) =
        Real.log (Real.cosh (0 + |β| * x)) - β ^ 2 * q k / 2 + β ^ 2 / 2 := by
    have := log_integral_exp_log_cosh_add_const_gaussianReal (β * x) (β * √(1 - q k)) 0
    simp only [add_zero, mul_pow, Real.sq_sqrt (sub_nonneg.2 hq)] at this
    simp only [mul_add, ← mul_assoc, this, zero_add]
    have h1 : Real.cosh (|β| * x) = Real.cosh (β * x) := by
      rcases abs_choice β with h | h <;> simp [h]
    rw [h1]
    ring
  rw [isingFieldFunctional_eq_stepPathRecursion (h.const_mul (sq_nonneg β)) le_rfl,
    stepPathRecursion_log_cosh_sub (h.const_mul (sq_nonneg β)) le_rfl,
    stepPathRecursion_eq_parisiRecursion _ _ h]
  simp only [e, hs]
  rw [parisiRecursion_add_const (f := fun x => Real.log (Real.cosh (0 + |β| * x)) -
    β ^ 2 * q k / 2) (by fun_prop) ?_, parisiRecursion_comp_add_mul
      (fun x => Real.log (Real.cosh x) - β ^ 2 * q k / 2) 0 |β|]
  · simp [add_comm]
  · exact (hL.comp (LipschitzWith.of_dist_le_mul (K := ‖β‖₊) (f := fun x => 0 + |β| * x)
      fun x y => by simp [Real.dist_eq])).isBigO_one_add_abs

/-- **The entropy decreases at least linearly when the path is scaled down:** `S (c q) ≤ c S(q)` for
`0 ≤ c ≤ 1`, because the field functional is nonpositive. -/
theorem isingEntropy_const_mul_le (q : ℝ → ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    isingEntropy (fun u => c * q u) ≤ (c : EReal) * isingEntropy q := by
  rcases hc.1.eq_or_lt with rfl | h0
  · simp [isingEntropy_zero]
  refine iSup_le fun k => iSup_le fun ζ => iSup_le fun h => iSup_le fun hh => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_isingEntropy q hh) (EReal.coe_nonneg.2 h0.le))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  have e : ∫ u in (0 : ℝ)..1, stepPath k ζ h u * (c * q u) =
      c * ∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [e]
  nlinarith [isingFieldFunctional_nonpos hh, hc.2]

/-- The field functional of a step path is at least minus one half of the mean of the path. -/
theorem neg_integral_div_two_le_isingFieldFunctional (h : IsStepPath k ζ q) :
    -(∫ u in (0 : ℝ)..1, stepPath k ζ q u) / 2 ≤ isingFieldFunctional k ζ q := by
  have hm := h.isMonotonePath le_rfl
  have h1 := abs_monotoneFieldFunctional_sub_le (IsMonotonePath.const
    ⟨le_rfl, h.value_nonneg le_rfl⟩) hm
  have h0 : monotoneFieldFunctional (fun _ => 0) = 0 := by
    rw [← isingFieldFunctional_const_eq le_rfl,
      isingFieldFunctional_of_one_interval (isStepPath_const le_rfl)]
    simp
  have h2 : ∫ u in (0 : ℝ)..1, |stepPath k ζ q u - 0| = ∫ u in (0 : ℝ)..1, stepPath k ζ q u :=
    intervalIntegral.integral_congr fun u _ => by
      simp only [sub_zero, abs_of_nonneg (h.stepPath_nonneg u)]
  rw [h0, h2, sub_zero, monotoneFieldFunctional_stepPath h] at h1
  linarith [(abs_le.1 h1).1]

/-- The variational value of `log cosh (β x)` is at most the annealed value `α β² / 2`. -/
theorem perceptronParisiValue_log_cosh_le (hα : 0 ≤ α) (β : ℝ) :
    perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α ≤ α * β ^ 2 / 2 := by
  have h1 := perceptronParisiValue_le (by fun_prop) (isBigO_one_add_abs_comp_mul
    Real.lipschitzWith_log_cosh.isBigO_one_add_abs β) hα
  have h2 := log_integral_exp_log_cosh_add_const_gaussianReal 0 β 0
  simp only [zero_add, add_zero, Real.cosh_zero, Real.log_one] at h2
  rwa [h2, ← mul_div_assoc] at h1

/-- **Comparison of two inverse temperatures by scaling the path.** Let `0 < b` and `β² ≤ b²`, and
let `q` be a step path with values in `[0, 1]` and the finite entropy `s`. The scaled path `c q`
with `c = β² / b²` shows that the variational value for `b` is at most `α (b² - β²) / 2 + α V_β(q)
+ c s`, where `V_β` is the pattern functional for `β`. -/
theorem perceptronParisiValue_log_cosh_le_of_isStepPath {s : ℝ} (hα : 0 ≤ α) (hb0 : 0 < b)
    (hb : β ^ 2 ≤ b ^ 2) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hs : isingEntropy (stepPath k ζ q) = s) :
    perceptronParisiValue (fun x => Real.log (Real.cosh (b * x))) α ≤ α * (b ^ 2 - β ^ 2) / 2 +
      α * stepPathRecursion (fun x => Real.log (Real.cosh (β * x))) 1 k ζ q +
        β ^ 2 / b ^ 2 * s := by
  have hc1 : β ^ 2 / b ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hb
  have hc0 : 0 ≤ β ^ 2 / b ^ 2 := by positivity
  have hbc : b ^ 2 * (β ^ 2 / b ^ 2) = β ^ 2 := mul_div_cancel₀ _ (by positivity)
  have hcq : β ^ 2 / b ^ 2 * q k ≤ 1 :=
    (mul_le_mul hc1 hq (h.value_nonneg le_rfl) zero_le_one).trans_eq (one_mul 1)
  have hS := isingEntropy_const_mul_le (stepPath k ζ q) ⟨hc0, hc1⟩
  have hQ := perceptronParisiValue_le_stepPathRecursion_add_isingEntropy (by fun_prop)
    (isBigO_one_add_abs_comp_mul Real.lipschitzWith_log_cosh.isBigO_one_add_abs b) hα
    (h.const_mul hc0) hcq
  rw [show stepPath k ζ (fun p => β ^ 2 / b ^ 2 * q p) = _ from
    funext (stepPath_const_mul k ζ q _)] at hQ
  rw [hs] at hS
  have hQ := hQ.trans (add_le_add le_rfl hS)
  rw [stepPathRecursion_log_cosh_mul (h.const_mul hc0) hcq] at hQ
  simp only [← mul_assoc, hbc] at hQ
  rw [stepPathRecursion_log_cosh_mul h hq]
  norm_cast at hQ
  linarith

/-- **The variational value of two layers of signs grows more slowly than the annealed value.** Let
`P β` be the value for the activation `log cosh (β x)` and `d = α β² / 2 - P β ≥ 0` its distance
from the annealed value. For `0 < β ≤ b` the value increases from `β` to `b` by at most
`α (b² - β²) / 2 - (1 - β² / b²) d² / (α² β⁴)`. The increase of the annealed value is
`α (b² - β²) / 2`, so the difference is strictly smaller if `d > 0`. -/
theorem perceptronParisiValue_log_cosh_le_add (hα : 0 < α) (hβ : 0 < β) (hb : β ≤ b) :
    perceptronParisiValue (fun x => Real.log (Real.cosh (b * x))) α ≤
      perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α + α * (b ^ 2 - β ^ 2) / 2 -
        (1 - β ^ 2 / b ^ 2) * ((α * β ^ 2 / 2 -
          perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α) / (α * β ^ 2)) ^ 2 := by
  have hb0 := hβ.trans_le hb
  set P := perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α with hP
  set Q := perceptronParisiValue (fun x => Real.log (Real.cosh (b * x))) α
  set c := β ^ 2 / b ^ 2 with hc
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
  set A := α * β ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set x := (A / 2 - P) / A with hx
  have hx0 : 0 ≤ x := by
    have h1 := perceptronParisiValue_log_cosh_le hα.le β
    exact div_nonneg (by linarith) hA0.le
  have hPx : P = A / 2 - A * x := by rw [hx, mul_div_cancel₀ _ hA0.ne']; ring
  set K := (1 - c) * (2 * x / A) with hK
  have hK0 : 0 ≤ K := mul_nonneg (sub_nonneg.2 hc1) (by positivity)
  suffices h : ((Q - α * (b ^ 2 - β ^ 2) / 2 + (1 - c) * (x - x ^ 2)) / (1 + K) : ℝ) ≤ P by
    rw [div_le_iff₀ (by positivity)] at h
    have h2 : P * K = (1 - c) * (x - 2 * x ^ 2) := by
      rw [hK, hPx]; field_simp
    linarith
  rw [← EReal.coe_le_coe_iff, hP, coe_perceptronParisiValue (by fun_prop)
    (isBigO_one_add_abs_comp_mul Real.lipschitzWith_log_cosh.isBigO_one_add_abs β) hα.le]
  refine le_iInf fun k => le_iInf fun ζ => le_iInf fun q => le_iInf fun h => le_iInf fun hq => ?_
  have hm1 := (h.isMonotonePath hq).sq_integral_div_four_le_isingEntropy rfl
  have hs0 := isingEntropy_nonneg (stepPath k ζ q)
  induction hs : isingEntropy (stepPath k ζ q) with
  | bot => simp [hs] at hs0
  | top => exact (EReal.coe_add_top _).symm ▸ le_top
  | coe s =>
    rw [hs] at hm1
    have hQ := perceptronParisiValue_log_cosh_le_of_isStepPath (β := β) hα.le hb0 (by gcongr)
      h hq hs
    rw [← hc] at hQ
    have h1 := neg_integral_div_two_le_isingFieldFunctional (h.const_mul (sq_nonneg β))
    simp only [stepPath_const_mul, intervalIntegral.integral_const_mul] at h1
    rw [stepPathRecursion_log_cosh_mul h hq] at hQ ⊢
    norm_cast at hm1 ⊢
    generalize (∫ u in (0 : ℝ)..1, stepPath k ζ q u) = m at hm1 h1
    generalize (isingFieldFunctional k ζ fun p => β ^ 2 * q p) = L at hQ h1 ⊢
    set v := α * (β ^ 2 / 2 + L) + s with hv
    have h2 : 1 / 2 - m / 2 ≤ v / A := by
      rw [le_div_iff₀ hA0, hA]
      nlinarith [mul_le_mul_of_nonneg_left h1 hα.le, sq_nonneg m]
    have h3 : x - x ^ 2 ≤ s + 2 * x * (v / A) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hx0, sq_nonneg (x - m / 2)]
    have h4 : K * v = (1 - c) * (2 * x * (v / A)) := by rw [hK]; ring
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hc1)]

end SpinGlasses
