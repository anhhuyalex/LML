/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF

/-!
# The distribution functions of two different laws differ on an interval

A distribution function is right-continuous. So if two probability measures on `ℝ` are different,
their distribution functions differ by at least a positive number on an interval. For two measures
on `[a, b]` this interval is a part of `[a, b)`.

## Main results

* `ProbabilityTheory.exists_forall_mem_Ico_le_cdf_sub`
* `ProbabilityTheory.mem_Ico_of_cdf_lt_cdf`
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace ProbabilityTheory

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **The distribution functions of two different laws** differ by at least a positive number `d` on
an interval `[t, u)`, with the same sign at all points of the interval. -/
theorem exists_forall_mem_Ico_le_cdf_sub (hne : μ ≠ ν) :
    ∃ t u d : ℝ, t < u ∧ 0 < d ∧ ((∀ x ∈ Ico t u, d ≤ cdf μ x - cdf ν x) ∨
      ∀ x ∈ Ico t u, d ≤ cdf ν x - cdf μ x) := by
  have key {F G : StieltjesFunction ℝ} {t : ℝ} (ht : G t < F t) :
      ∃ u d : ℝ, t < u ∧ 0 < d ∧ ∀ x ∈ Ico t u, d ≤ F x - G x := by
    obtain ⟨u, hu, hus⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      ((G.right_continuous t).eventually_lt_const (show G t < (F t + G t) / 2 by linarith))
    refine ⟨u, (F t - G t) / 2, hu, by linarith, fun x hx => ?_⟩
    have h2 : G x < (F t + G t) / 2 := hus hx
    linarith [F.mono hx.1]
  obtain ⟨t, ht⟩ : ∃ t, cdf μ t ≠ cdf ν t := by
    by_contra! h
    exact hne (Measure.eq_of_cdf μ ν (StieltjesFunction.ext h))
  rcases lt_or_gt_of_ne ht with h | h
  · obtain ⟨u, d, hu, hd, hle⟩ := key h
    exact ⟨t, u, d, hu, hd, .inr hle⟩
  · obtain ⟨u, d, hu, hd, hle⟩ := key h
    exact ⟨t, u, d, hu, hd, .inl hle⟩

/-- The distribution functions of two laws on `[a, b]` can only differ in `[a, b)`. -/
theorem mem_Ico_of_cdf_lt_cdf {a b x : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (h : cdf ν x < cdf μ x) : x ∈ Ico a b := by
  constructor
  · by_contra! hx
    refine (h.trans_le ?_).not_ge (cdf_nonneg ν x)
    rw [cdf_eq_real, measureReal_def, measure_eq_zero_iff_ae_notMem.2 (hμ.mono fun y hy hy' =>
      (hy.1.trans hy').not_gt hx), ENNReal.toReal_zero]
  · by_contra! hx
    refine (h.trans_le (cdf_le_one μ x)).not_ge ?_
    rw [cdf_eq_real, measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).1
      (hν.mono fun y hy => hy.2.trans hx), ENNReal.toReal_one]

end ProbabilityTheory
