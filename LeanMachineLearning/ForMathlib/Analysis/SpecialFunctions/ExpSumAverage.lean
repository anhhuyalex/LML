/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen

/-!
# The exponential of a finite sum is at most an average of exponentials

By convexity, `exp (∑ i, a i)` is at most the average of the numbers `exp (n * a i)`, where `n` is
the number of terms. This turns a bound that is exponential in `∑ i, |y i|` into a sum of
exponentials of one coordinate each, whose Gaussian integrals are explicit.

* `Real.exp_sum_le_average_exp`: the inequality for a family `a`.
* `Real.exp_mul_sum_abs_le_average_exp`: the case `a i = c * |y i|`, with the absolute values
  removed at the price of one exponential for each sign.
-/

@[expose] public section

namespace Real

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The exponential of a finite sum is at most the average of the exponentials of the terms, each
multiplied by the number of terms. -/
theorem exp_sum_le_average_exp (a : ι → ℝ) :
    exp (∑ i, a i) ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i, exp (Fintype.card ι * a i) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : ι => 1 / (Fintype.card ι : ℝ))
    (p := fun i => Fintype.card ι * a i) (fun _ _ => by positivity)
    (by simp [hn]) (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, one_div, inv_mul_cancel_left₀ hn, ← Finset.mul_sum] using h

/-- An exponential of the `ℓ¹` norm is at most an average of exponentials of one coordinate, with
both signs. -/
theorem exp_mul_sum_abs_le_average_exp {c : ℝ} (hc : 0 ≤ c) (y : ι → ℝ) :
    exp (c * ∑ i, |y i|) ≤ (1 / (Fintype.card ι : ℝ)) *
      ∑ i, (exp (Fintype.card ι * c * y i) + exp (-(Fintype.card ι * c) * y i)) := by
  rw [Finset.mul_sum]
  refine (exp_sum_le_average_exp _).trans ?_
  gcongr with i
  have h := exp_abs_le (Fintype.card ι * c * y i)
  rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Fintype.card ι * c), mul_assoc,
    ← neg_mul] at h

end Real
