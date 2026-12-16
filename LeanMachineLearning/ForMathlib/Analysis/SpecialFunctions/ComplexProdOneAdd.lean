/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Limits of finite products `∏ (1 + z)` with small factors

If a triangular array of complex numbers has row sums tending to `L` and row sums of squares
tending to `0`, then the row products of `1 + z` tend to `exp L`. This is the last step in the
computation of the limit of the characteristic functions of sums of independent small variables.

## Main statement

* `Complex.tendsto_prod_one_add_exp`.
-/

public section

open Filter Topology

namespace Complex

/-- **Products of factors near one.** If `∑ⱼ z i j → L` and `∑ⱼ ‖z i j‖² → 0` along a filter, then
`∏ⱼ (1 + z i j) → exp L`. The number of factors may vary with `i`. -/
theorem tendsto_prod_one_add_exp {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {z : ∀ i, κ i → ℂ} {L : ℂ} (hz : Tendsto (fun i => ∑ j, z i j) l (𝓝 L))
    (hz2 : Tendsto (fun i => ∑ j, ‖z i j‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun i => ∏ j, (1 + z i j)) l (𝓝 (exp L)) := by
  have hsmall : ∀ᶠ i in l, ∀ j, ‖z i j‖ ≤ 1 / 2 := by
    filter_upwards [hz2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with i hi j
    have h := (Finset.single_le_sum (f := fun j => ‖z i j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans hi.le
    nlinarith [norm_nonneg (z i j)]
  have hlog : Tendsto (fun i => ∑ j, (log (1 + z i j) - z i j)) l (𝓝 0) := by
    refine squeeze_zero_norm' (hsmall.mono fun i hi => ?_) hz2
    refine norm_sum_le_of_le _ fun j _ => (norm_log_one_add_sub_self_le
      ((hi j).trans_lt (by norm_num))).trans ?_
    have h : (1 - ‖z i j‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith [hi j])
    nlinarith [sq_nonneg ‖z i j‖]
  have hexp := (continuous_exp.tendsto _).comp (hz.add hlog)
  rw [add_zero] at hexp
  refine hexp.congr' (hsmall.mono fun i hi => ?_)
  rw [Function.comp_apply, ← Finset.sum_add_distrib, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [add_sub_cancel, exp_log]
  intro h0
  have h1 : ‖z i j‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
  linarith [hi j]

end Complex
