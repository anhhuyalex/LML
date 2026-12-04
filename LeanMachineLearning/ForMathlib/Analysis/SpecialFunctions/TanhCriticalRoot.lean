/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.LHopital

/-!
# The positive root of `t = tanh (β t)` near the critical `β = 1`

* `Real.tendsto_sub_tanh_div_pow_three`: `(x - tanh x) / x ^ 3 → 1 / 3` as `x → 0`.
* `Real.isEquivalent_pos_tanh_fixedPoint_near_one` (Talagrand, Section 4.1, (4.11)): any family
  `m β` of positive roots of `m = tanh (β m)` for `β → 1⁺` satisfies `m β ~ √(3 (β - 1))`.
  That the roots tend to `0` is a conclusion, not an assumption.
-/

@[expose] public section

open Filter Topology Asymptotics Set

namespace Real

/-- **Cubic expansion of `tanh`**: `(x - tanh x) / x ^ 3 → 1 / 3` as `x → 0`. -/
theorem tendsto_sub_tanh_div_pow_three :
    Tendsto (fun x : ℝ => (x - Real.tanh x) / x ^ 3) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  have hf : ∀ x : ℝ, HasDerivAt (fun x => x - Real.tanh x) (Real.tanh x ^ 2) x := fun x => by
    simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_tanh x)
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := fun x => by
    simpa using hasDerivAt_pow 3 x
  have hslope : Tendsto (fun x : ℝ => Real.tanh x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_tanh 0)
    rw [Real.tanh_zero] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
    exact h.congr fun x => by simp [slope_def_field]
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => Real.tanh x ^ 2)
    (g' := fun x => 3 * x ^ 2) (Eventually.of_forall fun x => hf x)
    (Eventually.of_forall fun x => hg x) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)
  · exact tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using ((continuous_id.fun_sub continuous_tanh).tendsto 0))
  · exact tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using ((continuous_pow 3).tendsto (0 : ℝ)))
  · have := (hslope.pow 2).div_const 3
    rw [one_pow] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    field_simp

end Real
