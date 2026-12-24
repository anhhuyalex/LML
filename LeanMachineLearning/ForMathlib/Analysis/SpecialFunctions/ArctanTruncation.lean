/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Smooth truncation by `u ↦ T arctan (u / T)`

For `T > 0` the function `u ↦ T arctan (u / T)` is bounded by `T π / 2`, is `1`-Lipschitz, has
derivative `(1 + (u / T)²)⁻¹` and converges to the identity as `T → ∞`. It is a smooth substitute
for clamping to `[-T, T]`.

## Main results

* `Real.hasDerivAt_mul_arctan_div`: the derivative of the truncation.
* `Real.abs_sub_mul_arctan_div_sub_le`: what the truncation removes is `1`-Lipschitz.
* `Real.tendsto_mul_arctan_div`: the truncations converge to the identity.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- The truncation at level `T`. -/
local notation "τ[" T "]" u:max => T * arctan (u / T)

theorem abs_mul_arctan_div_le {T : ℝ} (hT : 0 < T) (u : ℝ) : |τ[T] u| ≤ T * (π / 2) := by
  rw [abs_mul, abs_of_pos hT]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(neg_pi_div_two_lt_arctan _).le,
    (arctan_lt_pi_div_two _).le⟩) hT.le

theorem hasDerivAt_mul_arctan_div {T : ℝ} (hT : 0 < T) (u : ℝ) :
    HasDerivAt (fun u => τ[T] u) (1 + (u / T) ^ 2)⁻¹ u := by
  refine ((hasDerivAt_arctan' _).comp u ((hasDerivAt_id u).div_const T)).const_mul T
    |>.congr_deriv ?_
  simp only [id_eq]
  field_simp

private theorem lipschitzWith_mul_arctan_div {T : ℝ} (hT : 0 < T) :
    LipschitzWith 1 fun u => τ[T] u := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u => (hasDerivAt_mul_arctan_div hT u).differentiableAt) fun u => ?_
  rw [(hasDerivAt_mul_arctan_div hT u).deriv, ← NNReal.coe_le_coe, coe_nnNorm, norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem abs_mul_arctan_div_sub_le {T : ℝ} (hT : 0 < T) (u v : ℝ) :
    |τ[T] u - τ[T] v| ≤ |u - v| := by
  have h := (lipschitzWith_mul_arctan_div hT).dist_le_mul u v
  rwa [dist_eq, dist_eq, NNReal.coe_one, one_mul] at h

theorem abs_mul_arctan_div_le_abs {T : ℝ} (hT : 0 < T) (u : ℝ) : |τ[T] u| ≤ |u| := by
  simpa using abs_mul_arctan_div_sub_le hT u 0

/-- What the truncation removes is `1`-Lipschitz. -/
theorem abs_sub_mul_arctan_div_sub_le {T : ℝ} (hT : 0 < T) (u v : ℝ) :
    |(u - τ[T] u) - (v - τ[T] v)| ≤ |u - v| := by
  have hd (x : ℝ) : HasDerivAt (fun u => u - τ[T] u) (1 - (1 + (x / T) ^ 2)⁻¹) x :=
    (hasDerivAt_id x).sub (hasDerivAt_mul_arctan_div hT x)
  have h : LipschitzWith 1 fun u => u - τ[T] u := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, norm_eq_abs]
    have h1 : (1 + (x / T) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : (0 : ℝ) ≤ (1 + (x / T) ^ 2)⁻¹ := by positivity
    exact abs_le.2 ⟨by rw [NNReal.coe_one]; linarith, by rw [NNReal.coe_one]; linarith⟩
  have h' := h.dist_le_mul u v
  rwa [dist_eq, dist_eq, NNReal.coe_one, one_mul] at h'

theorem abs_sub_mul_arctan_div_le_abs {T : ℝ} (hT : 0 < T) (u : ℝ) : |u - τ[T] u| ≤ |u| := by
  simpa using abs_sub_mul_arctan_div_sub_le hT u 0

/-- The truncations converge to the identity, along convergent arguments. -/
theorem tendsto_mul_arctan_div {u : ℕ → ℝ} {v : ℝ} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => τ[(n : ℝ) + 1] (u n)) atTop (𝓝 v) := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ => τ[(n : ℝ) + 1] v) atTop (𝓝 v) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_arctan' 0))
    have h0 : Tendsto (fun n : ℕ => v / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop hT,
        .of_forall fun n => div_ne_zero hv (by positivity)⟩
    have h2 := (h.comp h0).const_mul v
    rw [show v * (1 + (0 : ℝ) ^ 2)⁻¹ = v by norm_num] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, arctan_zero, sub_zero, smul_eq_mul]
    field_simp
  have h3 : Tendsto (fun n : ℕ => τ[(n : ℝ) + 1] (u n) - τ[(n : ℝ) + 1] v) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => |u n - v|) atTop (𝓝 0) := by
      have h5 := (hu.sub_const v).abs
      rwa [sub_self, abs_zero] at h5
    refine squeeze_zero_norm (fun n => ?_) h4
    rw [norm_eq_abs]
    exact abs_mul_arctan_div_sub_le (by positivity) _ _
  simpa using h3.add h1

end Real
