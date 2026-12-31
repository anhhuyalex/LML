/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.PaleyZygmund

/-!
# The one-sided Chebyshev inequality, and quantiles

For a square-integrable variable `X` and `t > 0`, `P (X ≥ E X + t) ≤ Var X / (Var X + t²)`. This is
the inequality of Cantelli. It is the variance form of the Paley–Zygmund inequality in Tau Ceti for
the complementary event. Hence every point that `X` exceeds with probability at least `p` is at most
`√(Var X (1 - p) / p)` above the mean. For `p = 1 / 2`, a median is within one standard deviation of
the mean.

## Main results

* `MeasureTheory.MemLp.measureReal_add_le_le_variance_div`,
  `MeasureTheory.MemLp.measureReal_le_sub_le_variance_div`: the inequality of Cantelli.
* `MeasureTheory.MemLp.sub_integral_le_sqrt_of_le_measureReal`,
  `MeasureTheory.MemLp.integral_sub_le_sqrt_of_le_measureReal`: quantiles.
* `MeasureTheory.MemLp.abs_sub_integral_le_sqrt_variance`: medians.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 2.1 and 2.3.
-/

public section

open ProbabilityTheory Real Set

namespace MeasureTheory.MemLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- **The one-sided Chebyshev inequality of Cantelli, lower tail**:
`P (X ≤ E X - t) ≤ Var X / (Var X + t²)` for `t > 0`. -/
theorem measureReal_le_sub_le_variance_div (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | X ω ≤ μ[X] - t} ≤
      variance X μ / (variance X μ + t ^ 2) := by
  have hv := variance_nonneg X μ
  have h := hX.sq_integral_sub_le_measureReal_lt_mul_variance_add_sq (sub_le_self (μ[X]) ht.le)
  have hc : μ.real {ω | X ω ≤ μ[X] - t} = 1 - μ.real {ω | μ[X] - t < X ω} := by
    have hS : NullMeasurableSet {ω | μ[X] - t < X ω} μ :=
      hX.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
    rw [← probReal_compl_eq_one_sub₀ hS, compl_ofPred]
    simp only [not_lt]
  rw [sub_sub_cancel] at h
  rw [hc, le_div_iff₀ (by positivity)]
  linarith

/-- **The one-sided Chebyshev inequality of Cantelli, upper tail**:
`P (X ≥ E X + t) ≤ Var X / (Var X + t²)` for `t > 0`. -/
theorem measureReal_add_le_le_variance_div (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | μ[X] + t ≤ X ω} ≤
      variance X μ / (variance X μ + t ^ 2) := by
  have h := hX.neg.measureReal_le_sub_le_variance_div ht
  rw [variance_neg] at h
  refine (measureReal_mono fun ω hω ↦ ?_).trans h
  simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg] at hω ⊢
  linarith

/-- **A quantile is not far above the mean.** If `X` is at least `m` with probability at least
`p > 0`, then `m - E X ≤ √(Var X (1 - p) / p)`. -/
theorem sub_integral_le_sqrt_of_le_measureReal (hX : MemLp X 2 μ) {m p : ℝ} (hp : 0 < p)
    (hm : p ≤ μ.real {ω | m ≤ X ω}) :
    m - μ[X] ≤ √(variance X μ * ((1 - p) / p)) := by
  rcases le_or_gt m (μ[X]) with h | h
  · exact (sub_nonpos.2 h).trans (sqrt_nonneg _)
  have h1 := hX.measureReal_add_le_le_variance_div (sub_pos.2 h)
  rw [add_sub_cancel] at h1
  have h2 := hm.trans h1
  have hv := variance_nonneg X μ
  rw [le_div_iff₀ (by nlinarith [sq_pos_of_pos (sub_pos.2 h)])] at h2
  refine le_sqrt_of_sq_le ?_
  rw [← mul_div_assoc, le_div_iff₀ hp]
  linarith

/-- **A quantile is not far below the mean.** If `X` is at most `m` with probability at least
`p > 0`, then `E X - m ≤ √(Var X (1 - p) / p)`. -/
theorem integral_sub_le_sqrt_of_le_measureReal (hX : MemLp X 2 μ) {m p : ℝ} (hp : 0 < p)
    (hm : p ≤ μ.real {ω | X ω ≤ m}) :
    μ[X] - m ≤ √(variance X μ * ((1 - p) / p)) := by
  have h := hX.neg.sub_integral_le_sqrt_of_le_measureReal (m := -m) hp (by simpa using hm)
  rw [variance_neg] at h
  simp only [Pi.neg_apply, integral_neg] at h
  linarith

/-- **The distance of a median from the mean** is at most the standard deviation. -/
theorem abs_sub_integral_le_sqrt_variance (hX : MemLp X 2 μ) {m : ℝ}
    (hm : 1 / 2 ≤ μ.real {ω | m ≤ X ω}) (hm' : 1 / 2 ≤ μ.real {ω | X ω ≤ m}) :
    |m - μ[X]| ≤ √(variance X μ) := by
  have h1 := hX.sub_integral_le_sqrt_of_le_measureReal one_half_pos hm
  have h2 := hX.integral_sub_le_sqrt_of_le_measureReal one_half_pos hm'
  norm_num at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end MeasureTheory.MemLp
