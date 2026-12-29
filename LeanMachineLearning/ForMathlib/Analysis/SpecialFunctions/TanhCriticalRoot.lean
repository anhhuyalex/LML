/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.LHopital
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.Complex.Trigonometric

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
    simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_tanh_one_sub_sq x)
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := fun x => by
    simpa using hasDerivAt_pow 3 x
  have hslope : Tendsto (fun x : ℝ => Real.tanh x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_tanh_one_sub_sq 0)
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

/-- A positive solution of `tanh (β * m) = m` has `m² ≤ 3 * (β - 1)`.
Adapted from TauCeti's Curie--Weiss argument in `MeanFieldEquation.lean`, stated for any
positive solution using `Real.artanh_tanh` and the cubic lower bound. -/
theorem sq_le_three_mul_sub_one_of_tanh_mul_eq_self {β m : ℝ} (hm : 0 < m)
    (hroot : tanh (β * m) = m) : m ^ 2 ≤ 3 * (β - 1) := by
  have hm₁ := hroot ▸ tanh_lt_one (β * m)
  have hinv : artanh m = β * m :=
    (congrArg artanh hroot.symm).trans (artanh_tanh _)
  have h := add_pow_three_div_three_le_artanh hm.le hm₁
  rw [hinv] at h
  exact (mul_le_mul_iff_right₀ hm).1
    (show m * m ^ 2 ≤ m * (3 * (β - 1)) by nlinarith only [h])

/-- Positive roots `m β` of `m = tanh (β m)` tend to zero as `β → 1⁺`.
The upper bound comes from the Curie--Weiss estimate adapted from TauCeti in
`sq_le_three_mul_sub_one_of_tanh_mul_eq_self`. -/
theorem tendsto_pos_tanh_fixedPoint_near_one {m : ℝ → ℝ}
    (hroot : ∀ᶠ β in 𝓝[>] (1 : ℝ), 0 < m β ∧ Real.tanh (β * m β) = m β) :
    Tendsto m (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hc : Continuous fun β : ℝ => √(3 * (β - 1)) := by fun_prop
  have hlim : Tendsto (fun β : ℝ => √(3 * (β - 1))) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact hroot.mono fun _ h => h.1.le
  · exact hroot.mono fun _ h =>
      le_sqrt_of_sq_le (sq_le_three_mul_sub_one_of_tanh_mul_eq_self h.1 h.2)

/-- **Critical asymptotics of the root** (Talagrand, Section 4.1, (4.11)): if `m β > 0` solves
`m β = tanh (β m β)` for `β` close to `1` from the right, then `m β ~ √(3 (β - 1))` as `β → 1⁺`. -/
theorem isEquivalent_pos_tanh_fixedPoint_near_one {m : ℝ → ℝ}
    (hroot : ∀ᶠ β in 𝓝[>] (1 : ℝ), 0 < m β ∧ Real.tanh (β * m β) = m β) :
    m ~[𝓝[>] (1 : ℝ)] fun β => √(3 * (β - 1)) := by
  have hm0 := tendsto_pos_tanh_fixedPoint_near_one hroot
  have hX : Tendsto (fun β => β * m β) (𝓝[>] (1 : ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id).mul hm0
    · filter_upwards [hroot, self_mem_nhdsWithin] with β hβ hβ1
      exact (mul_pos (lt_trans one_pos hβ1) hβ.1).ne'
  have hq := tendsto_sub_tanh_div_pow_three.comp hX
  have hr : Tendsto (fun β => (β - 1) / m β ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 (1 / 3)) := by
    have h3 : Tendsto (fun β : ℝ => β ^ 3) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa using ((continuous_pow 3).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h3.mul hq |>.congr' (by
      filter_upwards [hroot, self_mem_nhdsWithin] with β hβ hβ1
      have hβ0 : 0 < β := lt_trans one_pos hβ1
      have := hβ.1
      simp only [Function.comp]
      rw [hβ.2]
      field_simp)
  have hr3 : Tendsto (fun β => (3 * ((β - 1) / m β ^ 2))⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have := (hr.const_mul 3).inv₀ (by norm_num)
    simpa using this
  have hsq : Tendsto (fun β => √((3 * ((β - 1) / m β ^ 2))⁻¹)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa using hr3.sqrt
  refine isEquivalent_of_tendsto_one (hsq.congr' ?_)
  filter_upwards [hroot, self_mem_nhdsWithin] with β hβ hβ1
  have hβ0 : 0 < β - 1 := sub_pos.2 hβ1
  have hm := hβ.1
  simp only [Pi.div_apply]
  rw [show (3 * ((β - 1) / m β ^ 2))⁻¹ = m β ^ 2 / (3 * (β - 1)) by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hm.le]

end Real
