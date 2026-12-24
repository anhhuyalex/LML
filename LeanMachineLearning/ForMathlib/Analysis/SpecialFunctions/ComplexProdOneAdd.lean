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
The hypothesis on the squares holds when the largest entry of the row tends to `0` and the row sums
of the absolute values stay bounded.

## Main statements

* `Complex.tendsto_prod_one_add_exp`, `Real.tendsto_prod_one_add_exp`: row sums of squares tend
  to `0`.
* `Real.tendsto_prod_one_add_exp_of_norm_le`: the largest entry tends to `0` and the row sums of the
  absolute values are bounded.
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

/-- If the largest norm in the row `i` tends to `0` and the row sums of the norms stay bounded, then
the row sums of the squared norms tend to `0`. -/
theorem tendsto_sum_norm_sq_zero {ι E : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [SeminormedAddCommGroup E] {z : ∀ i, κ i → E}
    (hmax : ∀ ε > 0, ∀ᶠ i in l, ∀ j, ‖z i j‖ ≤ ε) {C : ℝ}
    (hsum : ∀ᶠ i in l, ∑ j, ‖z i j‖ ≤ C) :
    Tendsto (fun i => ∑ j, ‖z i j‖ ^ 2) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hD : 0 < |C| + 1 := by positivity
  filter_upwards [hmax (ε / (|C| + 1)) (by positivity), hsum] with i hi hC
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
  calc ∑ j, ‖z i j‖ ^ 2 ≤ ∑ j, ε / (|C| + 1) * ‖z i j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hi j) (norm_nonneg _)
    _ ≤ ε / (|C| + 1) * |C| := by
        rw [← Finset.mul_sum]
        gcongr
        exact hC.trans (le_abs_self C)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
        exact mul_lt_mul_of_pos_left (lt_add_one _) hε

namespace Real

variable {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)] {a : ∀ i, κ i → ℝ} {r : ℝ}

/-- **Real factors near one.** If `∑ⱼ a i j → r` and `∑ⱼ (a i j)² → 0` along a filter, then
`∏ⱼ (1 + a i j) → exp r`. -/
theorem tendsto_prod_one_add_exp (ha : Tendsto (fun i => ∑ j, a i j) l (𝓝 r))
    (ha2 : Tendsto (fun i => ∑ j, a i j ^ 2) l (𝓝 0)) :
    Tendsto (fun i => ∏ j, (1 + a i j)) l (𝓝 (exp r)) := by
  have h := Complex.tendsto_prod_one_add_exp (L := (r : ℂ)) (z := fun i j => (a i j : ℂ))
    (by simpa only [← Complex.ofReal_sum, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp ha)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using ha2)
  simpa only [Function.comp_def, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_prod,
    ← Complex.ofReal_exp, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h

/-- If the largest `|a i j|` in the row `i` tends to `0`, the row sums of `|a i j|` stay bounded and
`∑ⱼ a i j → r`, then `∏ⱼ (1 + a i j) → exp r`. -/
theorem tendsto_prod_one_add_exp_of_norm_le (hmax : ∀ ε > 0, ∀ᶠ i in l, ∀ j, |a i j| ≤ ε) {C : ℝ}
    (hsum : ∀ᶠ i in l, ∑ j, |a i j| ≤ C) (ha : Tendsto (fun i => ∑ j, a i j) l (𝓝 r)) :
    Tendsto (fun i => ∏ j, (1 + a i j)) l (𝓝 (exp r)) :=
  tendsto_prod_one_add_exp ha (by
    simpa only [Real.norm_eq_abs, sq_abs] using tendsto_sum_norm_sq_zero (z := a) hmax hsum)

end Real
