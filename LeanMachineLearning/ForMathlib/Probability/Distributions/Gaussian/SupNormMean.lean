/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.IidLogSumExp
import TauCeti.Probability.Moments.SubGaussian.Maximum
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The mean of the largest absolute value of independent Gaussians

Let `g i`, `i : ι`, be independent standard Gaussians. The norm on `ι → ℝ` is the largest absolute
value, so `𝔼 max_i |g i| = ∫ g, ‖g‖`. It is at most `√(2 log (2 |ι|))`, and it is asymptotic to
`√(2 log |ι|)` as `|ι| → ∞`.

## Main results

* `ProbabilityTheory.integral_norm_pi_gaussianReal_le`: the upper bound for every finite `ι`.
* `ProbabilityTheory.tendsto_integral_norm_pi_gaussianReal_div_sqrt`: the asymptotics.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.1(a).
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace ProbabilityTheory

/-- The norm of a vector of independent standard Gaussians is integrable. -/
theorem integrable_norm_pi_gaussianReal (ι : Type*) [Fintype ι] :
    Integrable (fun g : ι → ℝ => ‖g‖) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (Integrable.of_eval fun i => integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)).norm

/-- **The mean of the largest absolute value of `n` independent standard Gaussians** is at most
`√(2 log (2 n))`. -/
theorem integral_norm_pi_gaussianReal_le (ι : Type*) [Fintype ι] :
    ∫ g : ι → ℝ, ‖g‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      √(2 * log (2 * Fintype.card ι)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim _ (0 : ι → ℝ)]
  have hnorm (g : ι → ℝ) : ‖g‖ = Finset.univ.sup' Finset.univ_nonempty fun i => |g i| :=
    le_antisymm ((pi_norm_le_iff_of_nonempty g).2 fun i =>
      Finset.le_sup' (fun i => |g i|) (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun i _ => norm_le_pi_norm g i)
  simp only [hnorm]
  refine (TauCeti.integral_sup'_abs_le_of_hasSubgaussianMGF (c := 1)
    (Y := fun i (g : ι → ℝ) => g i) Finset.univ_nonempty fun i _ =>
      hasSubgaussianMGF_eval_pi_gaussianReal i 1).trans_eq (by simp)

/-- **The mean of the largest absolute value of `n` independent standard Gaussians is asymptotic
to `√(2 log n)`.** -/
theorem tendsto_integral_norm_pi_gaussianReal_div_sqrt {α : Type*} {l : Filter α} {κ : α → Type*}
    [∀ n, Fintype (κ n)] (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) :
    Tendsto (fun n => (∫ g : κ n → ℝ, ‖g‖ ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)) /
      √(2 * log (Fintype.card (κ n)))) l (𝓝 1) := by
  have hlog : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hac, hc1⟩ := exists_between (max_lt ha one_pos)
    have hc0 : 0 < c := (le_max_right _ _).trans_lt hac
    have hP := tendsto_measureReal_forall_lt_gaussian hκ hc1
    have hlim : Tendsto (fun n => c * (1 - (Measure.pi fun _ : κ n => gaussianReal 0 1).real
        {g | ∀ i, g i < c * √(2 * log (Fintype.card (κ n)))})) l (𝓝 c) := by
      simpa using (hP.const_sub 1).const_mul c
    filter_upwards [hlim.eventually_const_lt ((le_max_left a 0).trans_lt hac),
      hlog.eventually_gt_atTop 0] with n hn hL
    have hr : 0 < √(2 * log (Fintype.card (κ n))) := by positivity
    rw [lt_div_iff₀ hr]
    refine (mul_lt_mul_of_pos_right hn hr).trans_le ?_
    have hm : MeasurableSet {g : κ n → ℝ | ∀ i, g i < c * √(2 * log (Fintype.card (κ n)))} := by
      measurability
    have hMk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g : κ n → ℝ => norm_nonneg g)
      (integrable_norm_pi_gaussianReal (κ n)) (c * √(2 * log (Fintype.card (κ n))))
    refine le_trans ?_ hMk
    rw [← probReal_compl_eq_one_sub hm, mul_right_comm]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun g hg => ?_) (by positivity)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hg ⊢
    obtain ⟨i, hi⟩ := hg
    exact hi.trans ((le_abs_self _).trans (norm_le_pi_norm g i))
  · have hlim : Tendsto (fun n => 1 + log 2 / log (Fintype.card (κ n))) l (𝓝 1) := by
      simpa using (hlog.const_div_atTop (log 2)).const_add 1
    filter_upwards [hlim.eventually_lt_const (by nlinarith : (1 : ℝ) < a ^ 2),
      hlog.eventually_gt_atTop 0, hκ.eventually_gt_atTop 0] with n hn hL hpos
    have hr : 0 < √(2 * log (Fintype.card (κ n))) := by positivity
    have hcard : (Fintype.card (κ n) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [div_lt_iff₀ hr]
    refine (integral_norm_pi_gaussianReal_le (κ n)).trans_lt ?_
    rw [Real.log_mul two_ne_zero hcard, ← Real.sqrt_sq (zero_le_one.trans ha.le),
      ← Real.sqrt_mul (sq_nonneg a)]
    refine Real.sqrt_lt_sqrt (by have := Real.log_pos one_lt_two; positivity) ?_
    rw [one_add_div hL.ne', div_lt_iff₀ hL] at hn
    linarith

end ProbabilityTheory
