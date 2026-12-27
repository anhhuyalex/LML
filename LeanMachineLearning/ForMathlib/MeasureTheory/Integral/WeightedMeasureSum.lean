/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Weighted sums of measures of sets

Let the weights `w n` grow geometrically, in the sense that `∑ n ≤ m, w n ≤ K * w m` for all `m`,
and let `g` be at least `w n` on the set `A n`. Then `∑ n, w n * μ (A n) ≤ K * ∫⁻ x, g x ∂μ`. The
sets need not be nested or disjoint. This turns a sum over scales into an integral, for example the
chaining sum over entropy numbers into Dudley's entropy integral.

## Main results

* `MeasureTheory.tsum_mul_measure_le_mul_lintegral`
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- If the partial sums of the weights `w` are at most `K` times the last weight and `g` is at
least `w n` on `A n`, then `∑ n, w n * μ (A n) ≤ K * ∫⁻ x, g x ∂μ`. -/
theorem tsum_mul_measure_le_mul_lintegral {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {A : ℕ → Set α} {w : ℕ → ℝ≥0∞} {g : α → ℝ≥0∞} {K : ℝ≥0∞} (hA : ∀ n, MeasurableSet (A n))
    (hK : K ≠ ∞) (hw : ∀ m, ∑ n ∈ Finset.range (m + 1), w n ≤ K * w m)
    (hg : ∀ n, ∀ x ∈ A n, w n ≤ g x) :
    ∑' n, w n * μ (A n) ≤ K * ∫⁻ x, g x ∂μ := by
  have hsum : ∑' n, w n * μ (A n) = ∫⁻ x, ∑' n, (A n).indicator (fun _ => w n) x ∂μ := by
    rw [lintegral_tsum fun n => (measurable_const.indicator (hA n)).aemeasurable]
    simp only [lintegral_indicator_const (hA _)]
  have hpt (x : α) : ∑' n, (A n).indicator (fun _ => w n) x ≤ K * g x := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun F => ?_
    classical
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    rcases (F.filter fun n => x ∈ A n).eq_empty_or_nonempty with hF | hF
    · simp [hF]
    have hmem := (Finset.mem_filter.1 (Finset.max'_mem _ hF)).2
    refine (Finset.sum_le_sum_of_subset fun n hn => ?_).trans
      ((hw _).trans (mul_le_mul_right (hg _ x hmem) K))
    exact Finset.mem_range_succ_iff.2 (Finset.le_max' _ n hn)
  rw [hsum, ← lintegral_const_mul' K g hK]
  exact lintegral_mono hpt

end MeasureTheory
