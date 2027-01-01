/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Quantile

/-!
# The level sets of a random variable at its quantiles

Let `Q t` be the quantile of the level `t` of the law of a real random variable `f`. Then `f > Q t`
has probability at most `1 - t`, `f ≥ Q t` has probability at least `1 - t`, and `f ≤ c` has
probability at least `t` if `Q t ≤ c`. These are the facts about the quantiles of a law, stated for
the random variable.

## Main results

* `MeasureTheory.measureReal_quantile_map_lt_le`,
  `MeasureTheory.one_sub_le_measureReal_quantile_map_le` and
  `MeasureTheory.le_measureReal_le_of_quantile_map_le`.
-/

public section

open ProbabilityTheory Set

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
  {t c : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem measureReal_map_of_aemeasurable (hf : AEMeasurable f μ) {s : Set ℝ}
    (hs : MeasurableSet s) : (μ.map f).real s = μ.real (f ⁻¹' s) :=
  congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable hf hs)

/-- If `c` is at least the quantile of the level `t`, then `f ≤ c` has probability at least `t`. -/
theorem le_measureReal_le_of_quantile_map_le (hf : AEMeasurable f μ) (ht : t < 1)
    (hc : (μ.map f).quantile t ≤ c) : t ≤ μ.real {ω | f ω ≤ c} := by
  have := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have h := ((μ.map f).le_cdf_quantile ht).trans (monotone_cdf _ hc)
  rwa [cdf_eq_real, measureReal_map_of_aemeasurable hf measurableSet_Iic] at h

/-- A random variable exceeds its quantile of the level `t` with probability at most `1 - t`. -/
theorem measureReal_quantile_map_lt_le (hf : AEMeasurable f μ) (ht : t < 1) :
    μ.real {ω | (μ.map f).quantile t < f ω} ≤ 1 - t := by
  have := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have h := (μ.map f).le_cdf_quantile ht
  rw [cdf_eq_real] at h
  refine (measureReal_map_of_aemeasurable hf measurableSet_Ioi).symm.trans_le ?_
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  linarith

/-- A random variable is at least its quantile of the level `t` with probability at least
`1 - t`. -/
theorem one_sub_le_measureReal_quantile_map_le (hf : AEMeasurable f μ) (ht : 0 < t) :
    1 - t ≤ μ.real {ω | (μ.map f).quantile t ≤ f ω} := by
  have := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have h := (μ.map f).measureReal_Iio_quantile_le ht
  refine le_trans ?_ (measureReal_map_of_aemeasurable hf measurableSet_Ici).le
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  linarith

end MeasureTheory
