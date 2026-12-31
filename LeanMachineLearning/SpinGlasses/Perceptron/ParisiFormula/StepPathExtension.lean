/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathConjugate
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion

/-!
# Step paths with one more value

A step path `P` on `[0, 1)` is compressed to the interval `[0, a)`, and it is followed by the value
`c` on `[a, 1)`. The result is a step path with one more level, whose weights are the weights of `P`
multiplied by `a`, and `1`.

## Main results

* `SpinGlasses.IsStepPath.extend`: the extended data are the data of a step path.
* `SpinGlasses.IsStepPath.stepPath_extend`: the values of the extended path.
* `SpinGlasses.IsStepPath.sum_weight_mul_increment`: the distance of the integral from `T`.
-/

public section

open Set

namespace SpinGlasses

variable {n : ℕ} {ζ p : ℕ → ℝ} {a c : ℝ}

/-- **A step path followed by one more value.** The weights of a step path are multiplied by `a`,
and they are followed by the weight `1`, where `0 < a < 1`. The values are followed by `c`, where
`p n ≤ c`. -/
theorem IsStepPath.extend (h : IsStepPath n ζ p) (ha : 0 < a) (ha1 : a < 1) (hc : p n ≤ c) :
    IsStepPath (n + 1) (fun i => if i ≤ n then a * ζ i else 1)
      (fun i => if i ≤ n then p i else c) where
  weight_zero := by simp [h.weight_zero]
  weight_last := by simp
  value_zero := by simp [h.value_zero]
  strictMonoOn_weight := fun i hi j hj hij => by
    simp only [mem_Iic] at hi hj
    dsimp only
    split_ifs with h2 h3 <;> try omega
    · exact mul_lt_mul_of_pos_left (h.strictMonoOn_weight h2 h3 hij) ha
    · exact (mul_le_of_le_one_right ha.le (h.weight_le_one h2)).trans_lt ha1
  monotoneOn_value := fun i hi j hj hij => by
    simp only [mem_Iic] at hi hj
    dsimp only
    split_ifs with h2 h3 <;> try omega
    · exact h.monotoneOn_value h2 h3 hij
    · exact (h.value_le_last h2).trans hc
    · exact le_rfl

/-- **The values of the extended path:** it is the path `P (u / a)` for `u < a`, and then it has the
value `c`. -/
theorem IsStepPath.stepPath_extend (h : IsStepPath n ζ p) (ha : 0 < a) (u : ℝ) :
    stepPath (n + 1) (fun i => if i ≤ n then a * ζ i else 1) (fun i => if i ≤ n then p i else c) u =
      if u < a then stepPath n ζ p (u / a) else c := by
  have e : ∑ i ∈ Finset.range n, (if (if i ≤ n then a * ζ i else 1) ≤ u
      then (if i + 1 ≤ n then p (i + 1) else c) - (if i ≤ n then p i else c) else 0) =
        stepPath n ζ p (u / a) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp only [hi.le, Nat.succ_le_of_lt hi, ite_true, le_div_iff₀' ha]
  rw [stepPath_def, Finset.sum_range_succ, e]
  simp only [le_refl, ite_true, h.weight_last, mul_one, Nat.not_succ_le_self, ite_false]
  rcases lt_or_ge u a with hu | hu
  · simp [hu, not_le.2 hu]
  · have hlast : stepPath n ζ p (u / a) = p n := by
      have e1 : ∀ i ∈ Finset.range n,
          (if ζ i ≤ u / a then p (i + 1) - p i else 0) = p (i + 1) - p i := fun i hi =>
        ite_eq_left ((h.weight_le_one (Finset.mem_range.1 hi).le).trans ((one_le_div ha).2 hu))
      rw [stepPath_def, Finset.sum_congr rfl e1, Finset.sum_range_sub]
      simp [h.value_zero]
    simp [hu, not_lt.2 hu, hlast]

/-- **The distance of the integral of a step path from** `T` as a sum over its jumps, where the last
jump goes from the largest value to `T` and has the weight `1`. -/
theorem IsStepPath.sum_weight_mul_increment (h : IsStepPath n ζ p) (T : ℝ) :
    ∑ i ∈ Finset.range (n + 1), ζ i * (Function.update p (n + 1) T (i + 1) - p i) =
      T - ∫ u in (0 : ℝ)..1, stepPath n ζ p u := by
  have e : ∀ i ∈ Finset.range n, ζ i * (Function.update p (n + 1) T (i + 1) - p i) =
      ζ i * (p (i + 1) - p i) := fun i hi => by
    rw [Function.update_of_ne (by have := Finset.mem_range.1 hi; omega)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl e, h.sum_weight_mul_sub]
  simp [h.weight_last]

end SpinGlasses
