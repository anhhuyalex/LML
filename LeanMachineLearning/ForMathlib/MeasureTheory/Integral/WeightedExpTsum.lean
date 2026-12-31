/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogTsum
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted series of finite sums of exponentials

The partition function of a model with a finite spin space `S` and a countable set `A` of weighted
states is `∑ₐ w(a) ∑ₛ exp H(a, s)`. If the exponential moments of the energies `H(a, s)` have a
common bound and the weights are summable, then the terms of this series satisfy the hypotheses of
the limit theorems of `LogTsum.lean`.
-/

@[expose] public section

namespace MeasureTheory

/-- **The terms of a weighted partition function.** Let the variables `exp H(a, s)` be integrable
with means at most `B`, let `w` be nonnegative and summable, and let `H(a₀, s)` be integrable for
one index with `w a₀ > 0`. Then the terms `w(a) ∑ₛ exp H(a, s)` are integrable, their means are
summable, and the logarithm of the term with the index `a₀` is integrable. -/
theorem integrable_and_summable_integral_mul_sum_exp {A S Ω : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {H : A → S → Ω → ℝ}
    (hi : ∀ a s, Integrable (fun ω => Real.exp (H a s ω)) P) {B : ℝ}
    (hB : ∀ a s, ∫ ω, Real.exp (H a s ω) ∂P ≤ B) {w : A → ℝ} (hw0 : ∀ a, 0 ≤ w a)
    (hw : Summable w) {a₀ : A} (ha₀ : 0 < w a₀) (hH : ∀ s, Integrable (H a₀ s) P) :
    (∀ a, Integrable (fun ω => w a * ∑ s, Real.exp (H a s ω)) P) ∧
      Summable (fun a => ∫ ω, w a * ∑ s, Real.exp (H a s ω) ∂P) ∧
      Integrable (fun ω => Real.log (w a₀ * ∑ s, Real.exp (H a₀ s ω))) P := by
  have hpos : ∀ a ω, 0 < ∑ s, Real.exp (H a s ω) := fun a ω => by positivity
  refine ⟨fun a => (integrable_finsetSum _ fun s _ => hi a s).const_mul _, ?_, ?_⟩
  · have hS := fun a => (integral_finsetSum Finset.univ fun s _ => hi a s).trans_le
      (Finset.sum_le_sum fun s _ => hB a s)
    simp_rw [integral_const_mul]
    exact .of_nonneg_of_le (fun a => mul_nonneg (hw0 a) (integral_nonneg fun ω => (hpos a ω).le))
      (fun a => mul_le_mul_of_nonneg_left (hS a) (hw0 a)) (hw.mul_right _)
  · simp_rw [Real.log_mul ha₀.ne' (hpos a₀ _).ne']
    exact (integrable_const _).add (integrable_log_sum_exp hH)

end MeasureTheory
