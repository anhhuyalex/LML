/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Sequences with summable increments in `Lᵖ`

If the `Lᵖ` norms of `f (n + 1) - f n` are summable and `f n → g` almost everywhere, then `f n → g`
in `Lᵖ`. This is Tau Ceti's theorem on series with summable `Lᵖ` norms, for the series of the
increments. The summability holds for example if the squares of the norms are eventually at most
`4⁻ⁿ`.

## Main results

* `MeasureTheory.tendsto_eLpNorm_sub_of_tsum_eLpNorm_ne_top`: convergence in `Lᵖ`.
* `ENNReal.tsum_ne_top_of_eventually_sq_le`: a criterion for the summability.
-/

public section

open Filter Set
open scoped ENNReal Topology

/-- A sequence in `[0, ∞)` whose squares are eventually at most `4⁻ᵏ` is summable. -/
theorem ENNReal.tsum_ne_top_of_eventually_sq_le {x : ℕ → ℝ≥0∞} (hx : ∀ k, x k ≠ ∞)
    (h : ∀ᶠ k in atTop, x k ^ 2 ≤ ENNReal.ofReal ((1 / 4) ^ k)) : ∑' k, x k ≠ ∞ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hs : Summable fun k ↦ (1 / 2 : ℝ) ^ (k + N) :=
    (summable_nat_add_iff N).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [← Summable.sum_add_tsum_nat_add' (f := x) (k := N) CompleteLattice.summable]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ ↦ hx k,
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun k ↦ ?_)⟩
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  refine (hN (k + N) (Nat.le_add_left _ _)).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm, pow_mul]
  norm_num

namespace MeasureTheory

/-- If the consecutive differences of `f n` have summable `Lᵖ` norms and `f n → g` almost
everywhere, then `f n → g` in `Lᵖ`. -/
theorem tendsto_eLpNorm_sub_of_tsum_eLpNorm_ne_top {α E : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → α → E} {g : α → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : ∑' n, eLpNorm (f (n + 1) - f n) p μ ≠ ∞)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  have h1 : ∀ᵐ x ∂μ, HasSum (fun n ↦ (f (n + 1) - f n) x) ((g - f 0) x) := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp h, hlim] with x hx hx'
    refine hx.of_norm.hasSum_iff_tendsto_nat.2 ((hx'.sub_const (f 0 x)).congr fun n ↦ ?_)
    exact (Finset.sum_range_sub (fun n ↦ f n x) n).symm
  refine ((tendsto_eLpNorm_sum_sub_of_tsum_eLpNorm_ne_top hp h1 h).comp
    tendsto_finset_range).congr fun n ↦ ?_
  rw [Function.comp_apply, Finset.sum_range_sub, sub_sub_sub_cancel_right]

end MeasureTheory
