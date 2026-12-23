/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear stability of fixed points of discrete dynamical systems

## Main results

* `HasFDerivAt.eventually_tendsto_iterate`: a fixed point whose derivative has norm less than one
  attracts the orbits of all nearby points.
* `HasFDerivAt.exists_nhds_forall_exists_iterate_notMem`: if the derivative expands all vectors,
  every orbit starting nearby, other than the fixed point, leaves a neighbourhood.
-/

public section

open Filter Metric
open scoped Topology

namespace HasFDerivAt

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : E → E} {f' : E →L[𝕜] E} {x : E}

/-- **Linear stability.** -/
theorem eventually_tendsto_iterate (hf : HasFDerivAt f f' x) (hx : f x = x) (h : ‖f'‖ < 1) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun n => f^[n] y) atTop (𝓝 x) := by
  obtain ⟨c, hc, hc1⟩ := exists_between h
  have hc0 : 0 ≤ c := (norm_nonneg f').trans hc.le
  have hstep : ∀ᶠ y in 𝓝 x, ‖f y - x‖ ≤ c * ‖y - x‖ := by
    filter_upwards [hf.isLittleO.def (sub_pos.2 hc)] with y hy
    rw [hx] at hy
    calc ‖f y - x‖ = ‖(f y - x - f' (y - x)) + f' (y - x)‖ := by rw [sub_add_cancel]
      _ ≤ (c - ‖f'‖) * ‖y - x‖ + ‖f'‖ * ‖y - x‖ :=
        norm_add_le_of_le hy (f'.le_opNorm _)
      _ = c * ‖y - x‖ := by ring
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hstep
  filter_upwards [ball_mem_nhds x hδ] with y hy
  have hiter (n : ℕ) : ‖f^[n] y - x‖ ≤ c ^ n * ‖y - x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmem : f^[n] y ∈ ball x δ := by
        rw [mem_ball_iff_norm] at hy ⊢
        exact (ih.trans (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ hc0 hc1.le))).trans_lt hy
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hball _ hmem).trans (mul_le_mul_of_nonneg_left ih hc0)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖y - x‖
  rw [zero_mul] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) hiter hlim)

/-- **Linear instability.** -/
theorem exists_nhds_forall_exists_iterate_notMem (hf : HasFDerivAt f f' x) (hx : f x = x) {c : ℝ}
    (hc : 1 < c) (h : ∀ v, c * ‖v‖ ≤ ‖f' v‖) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ≠ x → ∃ n, f^[n] y ∉ U := by
  obtain ⟨d, hd1, hdc⟩ := exists_between hc
  have hstep : ∀ᶠ y in 𝓝 x, d * ‖y - x‖ ≤ ‖f y - x‖ := by
    filter_upwards [hf.isLittleO.def (sub_pos.2 hdc)] with y hy
    rw [hx] at hy
    have h1 := norm_sub_norm_le (f' (y - x)) (f y - x)
    rw [norm_sub_rev (f' (y - x))] at h1
    linarith [h (y - x)]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hstep
  refine ⟨ball x δ, ball_mem_nhds x hδ, fun y _ hne => ?_⟩
  by_contra! hstay
  have hiter (n : ℕ) : d ^ n * ‖y - x‖ ≤ ‖f^[n] y - x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hd1.le)).trans (hball _ (hstay n))
  have h0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ / ‖y - x‖) hd1
  have hlt := mem_ball_iff_norm.1 (hstay n)
  rw [div_lt_iff₀ h0] at hn
  linarith [hiter n]

end HasFDerivAt
