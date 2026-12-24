/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-!
# The second moment of `tanh` of a centered Gaussian

For a centered Gaussian `Y` with positive variance `v`, the second moment `𝔼 tanh² Y` is strictly
smaller than `v 𝔼 (1 - tanh² Y)²`. The weak inequality is the Gaussian Poincaré inequality for
`tanh`. The strict one follows from integration by parts for `tanh - tanh³ / 3`, whose derivative is
`(1 - tanh²)²`, and from the pointwise inequality `tanh² y < y (tanh y - tanh³ y / 3)`.

## Main results

* `Real.tanh_sq_lt_mul_tanh_sub`: the pointwise inequality, for `y ≠ 0`.
* `ProbabilityTheory.integral_tanh_sq_lt_sq_mul_integral`: the inequality for the integrals.
-/

public section

open MeasureTheory Set

/-- The derivative of `tanh - tanh³ / 3` is `(1 - tanh²)²`. -/
theorem Real.hasDerivAt_tanh_sub_tanh_cube (y : ℝ) :
    HasDerivAt (fun y => Real.tanh y - Real.tanh y ^ 3 / 3) ((1 - Real.tanh y ^ 2) ^ 2) y := by
  have h := Real.hasDerivAt_tanh_one_sub_sq y
  exact (h.sub ((h.pow 3).div_const 3)).congr_deriv (by push_cast; ring)

/-- `y (tanh y - tanh³ y / 3)` is larger than `tanh² y` for `y ≠ 0`. -/
theorem Real.tanh_sq_lt_mul_tanh_sub {y : ℝ} (hy : y ≠ 0) :
    Real.tanh y ^ 2 < y * (Real.tanh y - Real.tanh y ^ 3 / 3) := by
  wlog h : 0 < y generalizing y
  · have := this (neg_ne_zero.2 hy) (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hy))
    rw [Real.tanh_neg] at this
    linarith
  -- the difference `y - tanh y / (1 - tanh² y / 3)` is strictly increasing
  have hw (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 / 3 := by linarith [Real.tanh_sq_lt_one x]
  have hd (x : ℝ) : HasDerivAt (fun x => x - Real.tanh x / (1 - Real.tanh x ^ 2 / 3))
      (4 / 9 * Real.tanh x ^ 4 / (1 - Real.tanh x ^ 2 / 3) ^ 2) x := by
    have h1 := Real.hasDerivAt_tanh_one_sub_sq x
    refine ((hasDerivAt_id x).sub (h1.div (((h1.pow 2).div_const 3).const_sub 1)
      (hw x).ne')).congr_deriv ?_
    have : 3 - Real.tanh x ^ 2 ≠ 0 := (by linarith [hw x] : 0 < 3 - Real.tanh x ^ 2).ne'
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hmono : StrictMonoOn (fun x => x - Real.tanh x / (1 - Real.tanh x ^ 2 / 3)) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hd x).deriv]
    have := pow_pos (Real.tanh_zero ▸ Real.tanh_strictMono hx : 0 < Real.tanh x) 4
    have := hw x
    positivity
  have h2 := hmono self_mem_Ici h.le h
  simp only [Real.tanh_zero, zero_div, sub_zero] at h2
  rw [sub_pos, div_lt_iff₀ (hw y)] at h2
  have h3 := mul_lt_mul_of_pos_left h2 (Real.tanh_zero ▸ Real.tanh_strictMono h : 0 < Real.tanh y)
  linarith

namespace ProbabilityTheory

/-- **The second moment of `tanh` of a centered Gaussian:** for `a ≠ 0` and a standard Gaussian `z`,
`𝔼 tanh² (a z) < a² 𝔼 (1 - tanh² (a z))²`. -/
theorem integral_tanh_sq_lt_sq_mul_integral {a : ℝ} (ha : a ≠ 0) :
    ∫ z, Real.tanh (a * z) ^ 2 ∂gaussianReal 0 1 <
      a ^ 2 * ∫ z, (1 - Real.tanh (a * z) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  set G : ℝ → ℝ := fun y => Real.tanh y - Real.tanh y ^ 3 / 3 with hG
  have hd (z : ℝ) : HasDerivAt (fun z => G (a * z)) (a * (1 - Real.tanh (a * z) ^ 2) ^ 2) z := by
    exact ((Real.hasDerivAt_tanh_sub_tanh_cube (a * z)).comp z
      ((hasDerivAt_id z).const_mul a)).congr_deriv (by ring)
  have hT : Continuous Real.tanh := Real.continuous_tanh
  have hb (z : ℝ) : |G (a * z)| ≤ 2 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (Real.abs_tanh_lt_one (a * z))
    have h3 := Real.tanh_sq_lt_one (a * z)
    rw [hG, abs_le]
    constructor <;> nlinarith [sq_nonneg (Real.tanh (a * z))]
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hi : Integrable (fun z => z * G (a * z)) (gaussianReal 0 1) :=
    hid.mul_bdd (c := 2) (by fun_prop) (ae_of_all _ hb)
  have hi' : Integrable (fun z => a * (1 - Real.tanh (a * z) ^ 2) ^ 2) (gaussianReal 0 1) := by
    refine (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => ?_)).const_mul a
    have h1 := Real.tanh_sq_lt_one (a * z)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (sub_nonneg.2 h1.le) (by linarith [sq_nonneg (Real.tanh (a * z))])
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun z => G (a * z)) (fun z => (hd z).differentiableAt) hi
    (by simpa only [funext fun z => (hd z).deriv] using hi')
  rw [funext fun z => (hd z).deriv, integral_const_mul] at hstein
  have h0 : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact Measure.ae_ne _ 0
  calc _ < ∫ z, a * (z * G (a * z)) ∂gaussianReal 0 1 := by
        refine integral_lt_integral_of_ae_lt (Integrable.of_bound (by fun_prop) 1
          (ae_of_all _ fun z => ?_)) (hi.const_mul a) (h0.mono fun z hz => ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (Real.tanh_sq_lt_one _).le
        · exact (Real.tanh_sq_lt_mul_tanh_sub (mul_ne_zero ha hz)).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul, hstein]; ring

end ProbabilityTheory
