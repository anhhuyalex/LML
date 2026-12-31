/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.SubGaussian

/-!
# The maximum of many sub-Gaussian variables

The maximum of `n` sub-Gaussian variables with a common variance proxy `c` is at most of the order
`√(2 c log n)`. No independence is assumed: the proof is a union bound.

## Main results

* `ProbabilityTheory.tendsto_measureReal_exists_ge_of_hasSubgaussianMGF`: the probability that some
  variable exceeds `s √(2 c log n)` tends to zero for `s > 1`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.5.
-/

open Filter MeasureTheory Real
open scoped NNReal Topology

public section

namespace ProbabilityTheory

variable {α : Type*} {l : Filter α} {κ Ω : α → Type*} [∀ n, Fintype (κ n)]
  [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {Y : ∀ n, κ n → Ω n → ℝ} {c : ℝ≥0}

/-- **The maximum of many sub-Gaussian variables.** Let `Y n i`, `i ∈ κ n`, be sub-Gaussian with
variance proxy `c > 0`, and let `|κ n|` tend to infinity. For `s > 1`, the probability that some
`Y n i` is at least `s √(2 c log |κ n|)` tends to zero. The variables need not be independent, and
each `n` may have its own probability space. -/
theorem tendsto_measureReal_exists_ge_of_hasSubgaussianMGF (hc : c ≠ 0)
    (hY : ∀ n i, HasSubgaussianMGF (Y n i) c (μ n))
    (hκ : Tendsto (fun n ↦ Fintype.card (κ n)) l atTop) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n ↦ (μ n).real {ω | ∃ i, s * √(2 * c * log (Fintype.card (κ n))) ≤ Y n i ω}) l
      (𝓝 0) := by
  have hL : Tendsto (fun n ↦ log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have h0 : Tendsto (fun n ↦ exp (-((s ^ 2 - 1) * log (Fintype.card (κ n))))) l (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop (by nlinarith))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h0
  filter_upwards [hL.eventually_ge_atTop 0, hκ.eventually_gt_atTop 0] with n hn hpos
  refine (HasSubgaussianMGF.measureReal_exists_ge_le (hY n)
    (mul_nonneg (by linarith) (sqrt_nonneg _))).trans_eq ?_
  nth_rewrite 1 [← exp_log (Nat.cast_pos.2 hpos : (0 : ℝ) < Fintype.card (κ n))]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [← exp_add, mul_pow, sq_sqrt (by positivity)]
  congr 1
  field

end ProbabilityTheory
