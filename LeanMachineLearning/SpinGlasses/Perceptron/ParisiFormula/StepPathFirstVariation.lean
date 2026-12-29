/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# The first variation of the recursion of a step path

Let `q` and `q'` be step paths with the same partition `ζ`. The value of the recursion along the
segment `q + a (q' - q)`, `0 ≤ a ≤ 1`, has the derivative

`- ½ ∑ p < k, (ζ (p + 1) - ζ p) (q' (p + 1) - q (p + 1)) 𝔼 (U (p + 1)' (Z (p + 1))) ^ 2`,

also at the end points and at paths with repeated values, where some variances are `0`. The
derivative of the function at the last level may be any function with bounded derivatives.

## Main declarations

* `SpinGlasses.stepPathDerivSecondMoment`: the second moment `𝔼 (U p' (Z p)) ^ 2` at a path.
* `SpinGlasses.hasDerivWithinAt_stepPathRecursion_segment`: the first variation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {T D D₂ : ℝ} {k : ℕ} {ζ q q' : ℕ → ℝ}

/-- **The second moment of the derivative at a step path:** the number `𝔼 (U p' (Z p)) ^ 2` for the
recursion of the path with the function `f` and the total variance `T`. -/
noncomputable def stepPathDerivSecondMoment (f : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) (p : ℕ) : ℝ :=
  parisiDerivSecondMoment f (k + 1) ζ
    (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) p 0

theorem stepPathDerivSecondMoment_def (f : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) (p : ℕ) :
    stepPathDerivSecondMoment f T k ζ q p = parisiDerivSecondMoment f (k + 1) ζ
      (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) p 0 := rfl

/-- The points of a segment between two step paths with the same partition are step paths. -/
theorem IsStepPath.segment (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q') {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) : IsStepPath k ζ fun p => q p + a * (q' p - q p) where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := by rw [h.value_zero, h'.value_zero]; ring
  monotoneOn_value := fun p hp p' hp' hpp' => by
    have h1 := mul_le_mul_of_nonneg_left (h.monotoneOn_value hp hp' hpp') (sub_nonneg.2 ha.2)
    have h2 := mul_le_mul_of_nonneg_left (h'.monotoneOn_value hp hp' hpp') ha.1
    dsimp only
    linarith

/-- The variances along a segment are affine functions. -/
private theorem update_segment_sub (T : ℝ) (k : ℕ) (q q' : ℕ → ℝ) (a : ℝ) (p : ℕ) :
    Function.update (fun p => q p + a * (q' p - q p)) (k + 1) T (p + 1) -
        (q p + a * (q' p - q p)) =
      (Function.update q (k + 1) T (p + 1) - q p) +
        a * ((Function.update q' (k + 1) T (p + 1) - q' p) -
          (Function.update q (k + 1) T (p + 1) - q p)) := by
  rcases eq_or_ne p k with rfl | hp
  · simp only [Function.update_self]; ring
  · simp only [Function.update_of_ne (show p + 1 ≠ k + 1 by omega)]; ring

/-- Summation by parts: if `c 0 = 0` and the last increment is `- c k`, then
`∑ p ≤ k, (c (p + 1) - c p) H p = - ∑ p < k, c (p + 1) (H (p + 1) - H p)`. -/
private theorem sum_increment_mul (c H : ℕ → ℝ) (hc : c 0 = 0) : ∀ k : ℕ,
    ∑ p ∈ Finset.range k, (c (p + 1) - c p) * H p - c k * H k =
      -∑ p ∈ Finset.range k, c (p + 1) * (H (p + 1) - H p)
  | 0 => by simp [hc]
  | k + 1 => by
    have := sum_increment_mul c H hc k
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- The standard deviation `√(c + b (c' - c))` with `0 ≤ c, c'` is continuously differentiable in
`b` on `(0, 1)`: either it is `0` for all `b`, or the variance is positive inside the interval. -/
private theorem hasDerivAt_sqrt_segment {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    (∀ b ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun b => √(c + b * (c' - c)))
        ((c' - c) / (2 * √(c + b * (c' - c)))) b) ∧
      ContinuousOn (fun b => (c' - c) / (2 * √(c + b * (c' - c)))) (Ioo 0 1) ∧
      ∀ b ∈ Ioo (0 : ℝ) 1,
        √(c + b * (c' - c)) * ((c' - c) / (2 * √(c + b * (c' - c)))) = (c' - c) / 2 := by
  have hpos : (c = 0 ∧ c' = 0) ∨ ∀ b ∈ Ioo (0 : ℝ) 1, 0 < c + b * (c' - c) := by
    rcases hc.eq_or_lt with h1 | h1
    · rcases hc'.eq_or_lt with h2 | h2
      · exact .inl ⟨h1.symm, h2.symm⟩
      · exact .inr fun b hb => by rw [← h1]; simpa using mul_pos hb.1 h2
    · exact .inr fun b hb => by
        nlinarith [mul_pos (sub_pos.2 hb.2) h1, mul_nonneg hb.1.le hc']
  rcases hpos with ⟨rfl, rfl⟩ | h1
  · exact ⟨fun b _ => by simpa using hasDerivAt_const b (0 : ℝ), by simpa using continuousOn_const,
      fun b _ => by simp⟩
  · refine ⟨fun b hb => ?_, ?_, fun b hb => ?_⟩
    · have h3 : HasDerivAt (fun b => c + b * (c' - c)) (c' - c) b := by
        simpa using ((hasDerivAt_id b).mul_const (c' - c)).const_add c
      exact h3.sqrt (h1 b hb).ne'
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun b hb =>
        (mul_pos two_pos (Real.sqrt_pos.2 (h1 b hb))).ne'
    · have := (Real.sqrt_pos.2 (h1 b hb)).ne'
      field_simp

/-- **The first variation inside the segment.** -/
private theorem hasDerivAt_stepPathRecursion_segment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q')
    (hT : q k ≤ T) (hT' : q' k ≤ T) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun a => stepPathRecursion f T k ζ fun p => q p + a * (q' p - q p))
      (-(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (q' (p + 1) - q (p + 1)) *
        stepPathDerivSecondMoment f T k ζ (fun p => q p + a * (q' p - q p)) (p + 1)) / 2) a := by
  set s : ℕ → ℝ := fun p => Function.update q (k + 1) T (p + 1) - q p with hs
  set s' : ℕ → ℝ := fun p => Function.update q' (k + 1) T (p + 1) - q' p with hs'
  have hδ := fun p (hp : p < k + 1) =>
    hasDerivAt_sqrt_segment (h.increment_nonneg hT hp) (h'.increment_nonneg hT' hp)
  have key := hasDerivAt_parisiRecursion_path hf hD hf' hD₂ isOpen_Ioo ζ
    (fun p hp => (hδ p hp).1) (fun p hp => (hδ p hp).2.1) ha 0
  simp only [stepPathRecursion_def, update_segment_sub]
  refine key.congr_deriv ?_
  rw [Finset.sum_congr rfl fun p hp => by
      rw [(hδ p (Finset.mem_range.1 hp)).2.2 a ha],
    Finset.sum_range_succ]
  set H : ℕ → ℝ := fun p => parisiRecursionMean (parisiRecursion f (k + 1 - p)
    (fun j => ζ (p + j)) fun j => √(s (p + j) + a * (s' (p + j) - s (p + j))))
    (fun z => deriv (deriv (parisiRecursion f (k + 1 - p) (fun j => ζ (p + j))
      fun j => √(s (p + j) + a * (s' (p + j) - s (p + j))))) z +
        ζ p * deriv (parisiRecursion f (k + 1 - p) (fun j => ζ (p + j))
          fun j => √(s (p + j) + a * (s' (p + j) - s (p + j)))) z ^ 2) p ζ
            (fun p => √(s p + a * (s' p - s p))) 0 with hH
  have e1 : ∀ p ∈ Finset.range k, (s' p - s p) / 2 * H p =
      ((q' (p + 1) - q (p + 1)) - (q' p - q p)) * H p / 2 := fun p hp => by
    have : p + 1 ≠ k + 1 := by have := Finset.mem_range.1 hp; omega
    simp only [hs, hs', Function.update_of_ne this]
    ring
  have e2 : (s' k - s k) / 2 * H k = -((q' k - q k) * H k) / 2 := by
    simp only [hs, hs', Function.update_self]
    ring
  have e3 := sum_increment_mul (fun p => q' p - q p) H
    (by rw [h.value_zero, h'.value_zero, sub_zero]) k
  rw [Finset.sum_congr rfl e1, e2, ← Finset.sum_div, ← add_div]
  rw [← sub_eq_add_neg, e3]
  refine congrArg (- · / 2) (Finset.sum_congr rfl fun p hp => ?_)
  have e4 : H (p + 1) - H p = _ := parisiRecursionMean_heat_sub (r := k + 1) hf hD hf' hD₂
    ((Finset.mem_range.1 hp).trans k.lt_succ_self) ζ (fun p => √(s p + a * (s' p - s p))) 0
  rw [e4]
  simp only [stepPathDerivSecondMoment_def, update_segment_sub]
  ring

/-- The standard deviations of the levels depend continuously on the point of the segment. -/
private theorem continuous_segment_sqrt (T : ℝ) (k : ℕ) (q q' : ℕ → ℝ) :
    Continuous fun (a : ℝ) (p : ℕ) => √(Function.update (fun p => q p + a * (q' p - q p)) (k + 1) T
      (p + 1) - (q p + a * (q' p - q p))) := by
  simp only [update_segment_sub]
  fun_prop

/-- The value of the recursion is continuous along a segment, for a Lipschitz function `f`. -/
theorem continuous_stepPathRecursion_segment {K : ℝ≥0} (hf : LipschitzWith K f) (T : ℝ) (k : ℕ)
    (ζ q q' : ℕ → ℝ) :
    Continuous fun a : ℝ => stepPathRecursion f T k ζ fun p => q p + a * (q' p - q p) := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have h := (continuous_parisiRecursion (F := fun _ : ℝ => f) (hf.continuous.comp continuous_snd)
      (fun _ => hf) (k + 1) ζ (continuous_segment_sqrt T k q q')).comp
        (by fun_prop : Continuous fun a : ℝ => (a, (0 : ℝ)))
  exact h

/-- The second moments of the derivative are continuous along a segment. -/
theorem continuous_stepPathDerivSecondMoment_segment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Continuous (deriv f)) (T : ℝ) (k : ℕ) (ζ q q' : ℕ → ℝ)
    (p : ℕ) : Continuous fun a : ℝ =>
      stepPathDerivSecondMoment f T k ζ (fun p => q p + a * (q' p - q p)) p :=
  continuous_parisiDerivSecondMoment hf hD hf' (k + 1) ζ (continuous_segment_sqrt T k q q') p
    continuous_const

/-- **The first variation of the recursion of a step path** (Lemma 3.1 of the perceptron paper).
Let `q` and `q'` be step paths with the same partition and with values at most `T`. The derivative
of the value along the segment `q + a (q' - q)` is
`- ½ ∑ p < k, (ζ (p + 1) - ζ p) (q' (p + 1) - q (p + 1)) 𝔼 (U (p + 1)' (Z (p + 1))) ^ 2`, where the
second moments are taken at the point `a` of the segment. At `a = 0` and `a = 1` the derivative is
one-sided. The variances may be `0`. -/
theorem hasDerivWithinAt_stepPathRecursion_segment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q')
    (hT : q k ≤ T) (hT' : q' k ≤ T) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun a => stepPathRecursion f T k ζ fun p => q p + a * (q' p - q p))
      (-(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (q' (p + 1) - q (p + 1)) *
        stepPathDerivSecondMoment f T k ζ (fun p => q p + a * (q' p - q p)) (p + 1)) / 2)
      (Icc 0 1) a := by
  have hF := continuous_stepPathRecursion_segment (hf.lipschitzWith_of_abs_deriv_le hD) T k ζ q q'
  refine hasDerivWithinAt_Icc_of_continuous_derivative one_pos _ (fun a : ℝ =>
    -(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (q' (p + 1) - q (p + 1)) *
      stepPathDerivSecondMoment f T k ζ (fun p => q p + a * (q' p - q p)) (p + 1)) / 2)
    hF.continuousOn (Continuous.continuousOn ?_) (fun a ha =>
      hasDerivAt_stepPathRecursion_segment hf hD hf' hD₂ h h' hT hT' ha) a ha
  exact ((continuous_finsetSum _ fun p _ => (continuous_stepPathDerivSecondMoment_segment hf hD
    hf'.continuous T k ζ q q' (p + 1)).const_mul _).neg).div_const 2

end SpinGlasses
