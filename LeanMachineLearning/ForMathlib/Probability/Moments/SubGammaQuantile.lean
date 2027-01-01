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
factor `v` or the scale `c` is positive, the inequality in the event need not be strict.

With `log n + t` in place of `t` the same bound holds for the maximum of `n` variables.

## Main results

* `TauCeti.HasSubgammaMGF.measureReal_ge_sqrt_add_le`: one variable.
* `TauCeti.HasSubgammaMGF.measureReal_exists_sqrt_add_le`: finitely many variables.
-/

public section

open Filter MeasureTheory Real Topology
open scoped NNReal

namespace TauCeti

/-- **Sub-gamma tail bound**, quantile form, if `v` or `c` is positive:
`ℙ(X ≥ √(2 v t) + c t) ≤ exp (-t)`. For `v = c = 0` and `X = 0` this is false. -/
theorem HasSubgammaMGF.measureReal_ge_sqrt_add_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) (hvc : 0 < v ∨ 0 < c)
    {t : ℝ} (ht : 0 ≤ t) : μ.real {ω | √(2 * v * t) + c * t ≤ X ω} ≤ exp (-t) := by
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
  rcases hvc with hv | hc
  · have hv' : (0 : ℝ) < v := hv
    refine add_lt_add_of_lt_of_le (sqrt_lt_sqrt (by have := ht'.1; positivity) ?_) ?_
    · gcongr
      exact ht'.2
    · gcongr
      exact ht'.2.le
  · have hc' : (0 : ℝ) < c := hc
    refine add_lt_add_of_le_of_lt (sqrt_le_sqrt ?_) ?_
    · gcongr
      exact ht'.2.le
    · gcongr
      exact ht'.2

/-- **The maximum of finitely many sub-gamma variables**, which may be dependent: with probability
at least `1 - exp (-t)` all variables `X i`, `i ∈ s`, are below
`√(2 v (log |s| + t)) + c (log |s| + t)`. -/
theorem HasSubgammaMGF.measureReal_exists_sqrt_add_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {s : Finset ι} {X : ι → Ω → ℝ} {v c : ℝ≥0}
    (h : ∀ i ∈ s, HasSubgammaMGF (X i) v c μ) (hvc : 0 < v ∨ 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ i ∈ s, √(2 * v * (log s.card + t)) + c * (log s.card + t) ≤ X i ω} ≤
      exp (-t) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [exp_nonneg]
  have := (h _ hs.choose_spec).isFiniteMeasure
  have hs0 : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hsub : {ω | ∃ i ∈ s, √(2 * v * (log s.card + t)) + c * (log s.card + t) ≤ X i ω} =
      ⋃ i ∈ s, {ω | √(2 * v * (log s.card + t)) + c * (log s.card + t) ≤ X i ω} := by
    ext ω
    simp
  rw [hsub]
  refine (measureReal_biUnion_finset_le s _).trans <| (Finset.sum_le_sum fun i hi ↦
    (h i hi).measureReal_ge_sqrt_add_le hvc (add_nonneg (log_natCast_nonneg _) ht)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, neg_add, exp_add]
  rw [exp_neg (log _), exp_log hs0, mul_inv_cancel_left₀ hs0.ne']

end TauCeti
