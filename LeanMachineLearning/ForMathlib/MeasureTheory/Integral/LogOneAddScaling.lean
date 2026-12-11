/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Abel limit for `E log (1 + s X)`

For `x ∈ (-1, 1]` and `0 ≤ s ≤ 1`, `|log (1 + s x)| ≤ |log (1 + x)|`. Hence, if `|X| ≤ 1`,
`1 + X > 0` almost surely and `log (1 + X)` is integrable, then `E log (1 + s X) → E log (1 + X)` as
`s ↑ 1` (dominated convergence). This removes the strict inequality `|X| < 1` from series
expansions of the logarithm, at the end point `|X| = 1` where the series converges only
conditionally (Talagrand, proof of Lemma 6.5.5).
-/

@[expose] public section

open MeasureTheory Filter Topology Real

namespace MeasureTheory

/-- Scaling `x ∈ (-1, 1]` towards `0` decreases `|log (1 + x)|`. -/
theorem abs_log_one_add_mul_le {x s : ℝ} (hx : x ≤ 1) (hx' : -1 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |log (1 + s * x)| ≤ |log (1 + x)| := by
  rcases le_total 0 x with h | h
  · have h1 : 0 ≤ log (1 + s * x) := Real.log_nonneg (by nlinarith)
    have h2 : 0 ≤ log (1 + x) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  · have hpos : 0 < 1 + x := by linarith
    have h1 : log (1 + s * x) ≤ 0 := Real.log_nonpos (by nlinarith) (by nlinarith)
    have h2 : log (1 + x) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
    rw [abs_of_nonpos h1, abs_of_nonpos h2]
    have := Real.log_le_log hpos (show 1 + x ≤ 1 + s * x by nlinarith)
    linarith

/-- **Abel limit.** If `|X| ≤ 1` and `1 + X > 0` almost surely and `log (1 + X)` is integrable, then
`E log (1 + s X) → E log (1 + X)` as `s ↑ 1`. -/
theorem tendsto_integral_log_one_add_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hle : ∀ᵐ ω ∂μ, |X ω| ≤ 1) (hpos : ∀ᵐ ω ∂μ, 0 < 1 + X ω)
    (hint : Integrable (fun ω => log (1 + X ω)) μ) :
    Tendsto (fun s : ℝ => ∫ ω, log (1 + s * X ω) ∂μ) (𝓝[<] 1) (𝓝 (∫ ω, log (1 + X ω) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => |log (1 + X ω)|)
    (Eventually.of_forall fun s => ?_) ?_ hint.abs ?_
  · exact (Real.measurable_log.comp (measurable_const.add (hX.const_mul s))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    filter_upwards [hle, hpos] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact abs_log_one_add_mul_le (abs_le.1 h1).2 (by linarith) hs.1.le hs.2.le
  · filter_upwards [hpos] with ω h
    have hc : ContinuousAt (fun s : ℝ => log (1 + s * X ω)) 1 :=
      (Real.continuousAt_log (by simpa using h.ne')).comp (by fun_prop)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

end MeasureTheory
