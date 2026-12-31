/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Real

/-!
# Lemmas about topology on `ℝ≥0∞`.
-/

@[expose] public section

open Filter

open scoped Topology ENNReal

namespace ENNReal

/-- The tail bounds `C / (c u²)` of a fourth-moment Markov argument tend to `0` (in `ℝ≥0∞`) as the
sample-size parameter `u → ∞`. No sign condition on `c` is needed: `C / (c u²) = (C / c) / u²`
(for `c = 0` both sides are `0` by Lean's convention `x / 0 = 0`). -/
lemma tendsto_ofReal_div_mul_sq {α : Type*} {ι : Filter α} {u : α → ℝ} (hu : Tendsto u ι atTop)
    (C c : ℝ) : Tendsto (fun k => ENNReal.ofReal (C / (c * u k ^ 2))) ι (𝓝 0) := by
  have h1 : Tendsto (fun k => u k ^ 2) ι atTop := (tendsto_pow_atTop (by norm_num)).comp hu
  simp_rw [← div_div]
  simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := C / c)).div_atTop h1)

/-- If `u → ∞` and `a / u` converges, then `a * (C / (c * u ^ 2)) → 0`, as extended nonnegative
reals. -/
lemma tendsto_ofReal_mul_div_mul_sq {α : Type*} {ι : Filter α} {a u : α → ℝ} {l : ℝ}
    (hu : Tendsto u ι atTop) (h : Tendsto (fun k => a k / u k) ι (𝓝 l)) (C c : ℝ) :
    Tendsto (fun k => ENNReal.ofReal (a k * (C / (c * u k ^ 2)))) ι (𝓝 0) := by
  have h0 := h.mul ((tendsto_const_nhds (x := C / c)).div_atTop hu)
  rw [mul_zero] at h0
  refine (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal h0).congr fun k => ?_
  congr 1
  ring

/-- Subadditivity of `limsup` in `ℝ≥0∞` along **any** filter. Mathlib's `ENNReal.limsup_add_le`
assumes a `CountableInterFilter`, which excludes `atTop` on `ℕ`. -/
theorem limsup_add_le' {α : Type*} {f : Filter α} (u v : α → ℝ≥0∞) :
    limsup (fun x => u x + v x) f ≤ limsup u f + limsup v f := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_or_ne (limsup u f) ⊤ with hu | hu
  · rw [hu, top_add] at hc; exact (not_top_lt hc).elim
  rcases eq_or_ne (limsup v f) ⊤ with hv | hv
  · rw [hv, add_top] at hc; exact (not_top_lt hc).elim
  set ε := c - (limsup u f + limsup v f)
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos (tsub_pos_iff_lt.2 hc).ne').ne'
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2),
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2)] with x hx1 hx2
  calc u x + v x ≤ (limsup u f + ε / 2) + (limsup v f + ε / 2) := add_le_add hx1.le hx2.le
    _ = limsup u f + limsup v f + (ε / 2 + ε / 2) := by ring
    _ = c := by rw [ENNReal.add_halves, add_tsub_cancel_of_le hc.le]

end ENNReal

/-- A family of nonnegative real numbers is summable if its sum in `ℝ≥0∞` is finite. -/
theorem summable_of_tsum_ofReal_lt_top {α : Type*} {G : α → ℝ}
    (hG : ∀ a, 0 ≤ G a) (h : ∑' a, ENNReal.ofReal (G a) < ∞) : Summable G := by
  have hs := ENNReal.summable_toReal h.ne
  simpa only [ENNReal.toReal_ofReal (hG _)] using hs

/-- The supremum of a family of real numbers that is bounded above, in `ℝ≥0∞`. -/
theorem ENNReal.iSup_ofReal_of_bddAbove {ι : Sort*} {f : ι → ℝ} (hf : BddAbove (Set.range f)) :
    ⨆ i, ENNReal.ofReal (f i) = ENNReal.ofReal (⨆ i, f i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact (ENNReal.ofReal_mono.map_ciSup_of_continuousAt
      ENNReal.continuous_ofReal.continuousAt hf).symm
