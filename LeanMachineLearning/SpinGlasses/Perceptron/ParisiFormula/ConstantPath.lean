/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpSecondMoment
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathFirstVariation

/-!
# Constant paths

The constant path `c` has one interval. Its data are `1`, `fun p => p` and the values `κ[c]`, which
are `0` at `0` and `c` after it. This file contains the notation `κ[c]` and the second moment of the
derivative at a constant path. It is the value at the time `c` of the curve `oneJumpSecondMoment`.

## Main results

* `SpinGlasses.oneJumpSecondMoment_self`: the value of the curve at the jump, as an integral.
* `SpinGlasses.stepPathDerivSecondMoment_const`: the second moment at a constant path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The values of the constant path `c`, with one interval. -/
scoped macro (priority := low) "κ[" c:term "]" : term =>
  `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- One level with the weight `1` is a Gaussian smoothing of the exponential. -/
theorem parisiRecursion_one_weight_one (f : ℝ → ℝ) (s : ℝ) :
    parisiRecursion f 1 (fun _ => 1) (fun _ => s) =
      fun x => Real.log (∫ y, Real.exp (f (x + s * y)) ∂gaussianReal 0 1) := funext fun x => by
  simp [parisiRecursion_succ, parisiRecursion_zero, logMeanExp_one]

/-- **The second moment at the jump:** `𝔼 F'(√c z)²` for `F x = log 𝔼 exp f(x + √(T - c) ξ)`. -/
theorem oneJumpSecondMoment_self (f : ℝ → ℝ) (T c : ℝ) : oneJumpSecondMoment f T c c =
    ∫ z, deriv (fun x => Real.log (∫ y, Real.exp (f (x + √(T - c) * y)) ∂gaussianReal 0 1))
      (√c * z) ^ 2 ∂gaussianReal 0 1 := by
  have e : parisiRecursion f 1 (fun p => if 2 + p < 1 then (0 : ℝ) else 1) (fun p =>
      √(if 2 + p = 0 then c else if 2 + p = 1 then c - c else T - c)) =
        parisiRecursion f 1 (fun _ => 1) fun _ => √(T - c) :=
    parisiRecursion_congr f (fun q _ => by simp) fun q _ => by
      simp [show ¬2 + q = 1 by omega]
  rw [oneJumpSecondMoment_of_le _ _ le_rfl, parisiDerivSecondMoment_def, e,
    parisiRecursion_one_weight_one]
  simp [parisiRecursionMean_succ, parisiRecursionMean_zero]

/-- **The second moment of the derivative at a constant path** `c` is the value of the curve
`oneJumpSecondMoment` at the time `c`. -/
theorem stepPathDerivSecondMoment_const_eq_oneJumpSecondMoment (f : ℝ → ℝ) (T c : ℝ) :
    stepPathDerivSecondMoment f T 1 (fun p => p) κ[c] 1 = oneJumpSecondMoment f T c c := by
  have e : parisiRecursion f 1 (fun q => ((1 + q : ℕ) : ℝ)) (fun q =>
      √(Function.update κ[c] (1 + 1) T (1 + q + 1) - κ[c] (1 + q))) =
        parisiRecursion f 1 (fun _ => 1) fun _ => √(T - c) :=
    parisiRecursion_congr f (fun q hq => by simp [Nat.lt_one_iff.1 hq])
      (fun q hq => by simp [Nat.lt_one_iff.1 hq])
  rw [oneJumpSecondMoment_self, ← parisiRecursion_one_weight_one, stepPathDerivSecondMoment_def,
    parisiDerivSecondMoment_def, e, parisiRecursionMean_succ]
  simp [parisiRecursionMean_zero]

/-- The second moment of the first derivative at a constant path `s`: it is `𝔼 F'(√s z)²` for
`F x = log 𝔼 exp f(x + √(T - s) ξ)`. -/
theorem stepPathDerivSecondMoment_const (f : ℝ → ℝ) (T s : ℝ) :
    stepPathDerivSecondMoment f T 1 (fun p => p) κ[s] 1 =
      ∫ z, deriv (fun x => Real.log (∫ y, Real.exp (f (x + √(T - s) * y)) ∂gaussianReal 0 1))
        (√s * z) ^ 2 ∂gaussianReal 0 1 :=
  (stepPathDerivSecondMoment_const_eq_oneJumpSecondMoment f T s).trans
    (oneJumpSecondMoment_self f T s)

end SpinGlasses
