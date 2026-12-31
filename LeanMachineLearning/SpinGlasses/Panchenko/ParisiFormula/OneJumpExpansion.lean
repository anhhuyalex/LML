/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpTangent
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpSecondMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathSecondVariation

/-!
# The second moment along a constant path near the value of the path

Let `g(s) = oneJumpSecondMoment f T c s` be the second moment of the derivative along the recursion
of the constant path `c`. Its integral over `[c, v]` is the first variation of the recursion if mass
is moved from `c` to `v`. This file computes the right derivative of `g` at `c`. It is
`M = 𝔼 F''(√c z)²` for `F x = log 𝔼 exp f(x + √(T - c) ξ)`. So the integral of `g` over `[c, v]` is
`g(c) (v - c) + M (v - c)² / 2 + o((v - c)²)`. The number `M` is the factor in the condition of de
Almeida and Thouless that depends on the terminal function.

## Main results

* `SpinGlasses.hasDerivWithinAt_oneJumpSecondMoment`: the right derivative at `c`.
* `SpinGlasses.isLittleO_integral_oneJumpSecondMoment_sub`: the expansion of the integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ T c : ℝ}

/-- The two second moments of a path with the values `c ≤ s` and the weights `0, 1, 1`. -/
private theorem stepPathDerivSecondMoment_two_values_weight_one (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hc : 0 ≤ c) {s : ℝ} (hs : s ∈ Icc c T) :
    stepPathDerivSecondMoment f T 2 (twoValues 1 1) (twoValues c s) 1 =
        oneJumpSecondMoment f T c c ∧
      stepPathDerivSecondMoment f T 2 (twoValues 1 1) (twoValues c s) 2 =
        oneJumpSecondMoment f T c s := by
  set τ : ℕ → ℝ := Function.update (twoValues c s) (2 + 1) T with hτ
  have h1 (P : ℕ) (hP : P ≤ 3) (hP1 : 1 ≤ P) (h : τ 1 ≤ τ P) :=
    parisiDerivSecondMoment_eq_oneJumpSecondMoment hf hD (N := 3) (j := 1) (P := P) (τ := τ)
      (fun p hp => by interval_cases p <;> simp [hτ, hc, hs.1, hs.2]) (by simp [hτ])
      (by norm_num) hP (.inr ⟨hP1, h⟩)
  have h2 (P : ℕ) (hP : P ≤ 3) : stepPathDerivSecondMoment f T 2 (twoValues 1 1) (twoValues c s) P =
      parisiDerivSecondMoment f 3 (fun p => if p < 1 then 0 else 1)
        (fun p => √(τ (p + 1) - τ p)) P 0 := by
    rw [stepPathDerivSecondMoment_def]
    refine congrFun (parisiDerivSecondMoment_congr f hP (fun p hp => ?_) fun p hp => ?_) 0 <;>
      interval_cases p <;> simp [hτ]
  rw [h2 1 (by norm_num), h2 2 (by norm_num), h1 1 (by norm_num) le_rfl le_rfl,
    h1 2 (by norm_num) (by norm_num) (by simpa [hτ] using hs.1)]
  simp [hτ]

/-- **The right derivative of the second moment at the value of the constant path.** -/
theorem hasDerivWithinAt_oneJumpSecondMoment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) (hc : 0 ≤ c)
    (T : ℝ) :
    HasDerivWithinAt (oneJumpSecondMoment f T c) (∫ z, deriv (deriv fun x => Real.log (∫ y,
      Real.exp (f (x + √(T - c) * y)) ∂gaussianReal 0 1)) (√c * z) ^ 2 ∂gaussianReal 0 1)
        (Icc c T) c := by
  have hq : Continuous fun s => twoValues c s := continuous_pi fun
    | 0 => continuous_const
    | 1 => continuous_const
    | _ + 2 => continuous_id
  have h := (stepPathDerivSecondMoment_succ_sub_isLittleO hf hD hf' hD₂ hf'' T (k := 2) (p := 1)
    one_lt_two (twoValues 1 1) (q₀ := twoValues c c) rfl).comp_tendsto
      (k := fun s => twoValues c s) (l' := 𝓝[Icc c T] c) (tendsto_nhdsWithin_iff.2
        ⟨hq.continuousWithinAt, eventually_nhdsWithin_of_forall fun s hs => hs.1⟩)
  rw [stepPathSecondDerivSecondMoment_of_two_intervals f T rfl rfl rfl rfl] at h
  refine hasDerivWithinAt_iff_isLittleO.2 (h.congr' ?_ (.of_forall fun s => rfl))
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨h1, h2⟩ := stepPathDerivSecondMoment_two_values_weight_one hf hD hc hs
  simp only [Function.comp_apply, Nat.reduceAdd, h1, h2, twoValues_one, twoValues_two, smul_eq_mul]

/-- **The expansion of the first variation at the value of the constant path:** for `v → c` from
above, `∫ g over [c, v] = g(c) (v - c) + M (v - c)² / 2 + o((v - c)²)`. -/
theorem isLittleO_integral_oneJumpSecondMoment_sub (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) (hc : 0 ≤ c)
    (hcT : c ≤ T) :
    (fun v => (∫ s in c..v, oneJumpSecondMoment f T c s) - (v - c) * oneJumpSecondMoment f T c c -
      (v - c) ^ 2 / 2 * ∫ z, deriv (deriv fun x => Real.log (∫ y,
        Real.exp (f (x + √(T - c) * y)) ∂gaussianReal 0 1)) (√c * z) ^ 2 ∂gaussianReal 0 1)
          =o[𝓝[Icc c T] c] fun v => (v - c) ^ 2 := by
  have hg : ContinuousOn (oneJumpSecondMoment f T c) (Icc c T) :=
    (continuousOn_oneJumpSecondMoment hf hD hf' hD₂
      (abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂) ⟨hc, hcT⟩).mono
        (Icc_subset_Icc_left hc)
  have h := isLittleO_sub_taylor_two_of_hasDerivWithinAt (convex_Icc c T) (left_mem_Icc.2 hcT)
    (f := fun v => ∫ s in c..v, oneJumpSecondMoment f T c s) (fun v hv => ?_)
    (hasDerivWithinAt_oneJumpSecondMoment hf hD hf' hD₂ hf'' hc T)
  · simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] using h
  · have : Fact (v ∈ Icc c T) := ⟨hv⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc hv.1)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v) (hg v hv)

end SpinGlasses
