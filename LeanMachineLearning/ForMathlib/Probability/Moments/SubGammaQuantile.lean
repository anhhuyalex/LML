/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.SubGamma

/-!
# The quantile form of the sub-gamma tail bound for closed half-lines

Tau Ceti has the bound `ℙ(X > √(2 v t) + c t) ≤ exp (-t)` for sub-gamma variables. If the variance
factor `v` is positive, the inequality in the event need not be strict.
-/

public section

open Filter MeasureTheory Real Topology
open scoped NNReal

namespace TauCeti

/-- **Sub-gamma tail bound**, quantile form for a positive variance factor:
`ℙ(X ≥ √(2 v t) + c t) ≤ exp (-t)`. For `v = c = 0` and `X = 0` this is false. -/
theorem HasSubgammaMGF.measureReal_ge_sqrt_add_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) (hv : 0 < v) {t : ℝ}
    (ht : 0 ≤ t) : μ.real {ω | √(2 * v * t) + c * t ≤ X ω} ≤ exp (-t) := by
  have := h.isFiniteMeasure
  rcases ht.eq_or_lt with rfl | ht
  · simpa using h.measureReal_le_one _
  -- For `t' < t` the event is contained in the open half-line of the level for `t'`.
  have hlim : Tendsto (fun t' ↦ exp (-t')) (𝓝[<] t) (𝓝 (exp (-t))) :=
    (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t' ht'
  refine (measureReal_mono fun ω hω ↦ ?_).trans (h.measureReal_gt_sqrt_add_le t')
  refine lt_of_lt_of_le ?_ (Set.mem_ofPred_eq ▸ hω)
  have hv' : (0 : ℝ) < v := hv
  have h1 : √(2 * v * t') < √(2 * v * t) :=
    sqrt_lt_sqrt (by have := ht'.1; positivity) (by gcongr; exact ht'.2)
  have h2 : (c : ℝ) * t' ≤ c * t := by gcongr; exact ht'.2.le
  exact add_lt_add_of_lt_of_le h1 h2

end TauCeti
