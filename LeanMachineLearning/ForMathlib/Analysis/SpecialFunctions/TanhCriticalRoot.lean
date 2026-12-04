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

/-- **Roots tend to zero at the critical point.** Positive roots `m β` of `m = tanh (β m)` tend to
`0` as `β → 1⁺`. -/
theorem tendsto_pos_tanh_fixedPoint_near_one {m : ℝ → ℝ}
    (hroot : ∀ᶠ β in 𝓝[>] (1 : ℝ), 0 < m β ∧ Real.tanh (β * m β) = m β) :
    Tendsto m (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hq : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x - Real.tanh x := by
    have h := tendsto_sub_tanh_div_pow_three.eventually_const_lt
      (show (0 : ℝ) < 1 / 3 by norm_num)
    filter_upwards [nhdsGT_le_nhdsNE 0 h, self_mem_nhdsWithin] with x hx hx0
    have hx3 : 0 < x ^ 3 := pow_pos hx0 3
    exact (div_pos_iff_of_pos_right hx3).1 hx
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hroot] with β h using ha.trans h.1
  · have hIoo : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 a := Ioo_mem_nhdsGT ha
    obtain ⟨ε, ⟨hε0, hεa⟩, hε⟩ := (hIoo.and hq).exists
    have hlt : ∀ᶠ β in 𝓝 (1 : ℝ), Real.tanh (β * ε) < ε := by
      refine ContinuousAt.eventually_lt
        (continuous_tanh.comp (continuous_id.mul continuous_const)).continuousAt
        continuousAt_const ?_
      simpa using sub_pos.1 hε
    filter_upwards [hroot, nhdsWithin_le_nhds hlt, self_mem_nhdsWithin] with β hβ hβε hβ1
    have hβ0 : 0 < β := lt_trans one_pos hβ1
    refine lt_trans ?_ hεa
    by_contra hcon
    rw [not_lt] at hcon
    rcases hcon.eq_or_lt with heq | hlt'
    · rw [heq, hβ.2] at hβε
      exact lt_irrefl _ hβε
    · have := tanh_mul_add_sub_self_pos_of_lt_of_root hβ0 le_rfl hβ.1 (by simpa using hβ.2)
        hε0 hlt'
      rw [add_zero] at this
      linarith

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
