/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# `cosh (θ x)` as a function of the parameter `θ`

The power series of `cosh (θ x)` is a power series in `θ²` with nonnegative coefficients. So
`cosh (θ x)` is a convex function of `θ²`. The derivative of `log cosh (θ x)` in `x` grows at most
linearly in `θ²`; hence a Gaussian factor makes the ratio `cosh (θ x) / cosh x` nonincreasing in
`|x|`, also for some `θ > 1`.

## Main results

* `Real.convexOn_cosh_sqrt_mul`: `u ↦ cosh (√u x)` is convex on `[0, ∞)`.
* `Real.cosh_mul_cosh_le_cosh_mul_cosh`: `cosh (b z) / cosh (a z)` is nondecreasing in `|z|` for
  `|a| ≤ |b|`.
* `Real.mul_tanh_mul_sub_tanh_le`: `θ tanh (θ x) - tanh x ≤ (θ² - 1) x` for `θ ≥ 1` and `x ≥ 0`.
* `Real.exp_neg_mul_cosh_div_cosh_le`: `exp (-c x² / 2) cosh (θ x) / cosh x` is nonincreasing in
  `|x|` if `θ² ≤ 1 + c`.
* `Real.exp_neg_sq_le_inv_cosh_sq`, `Real.inv_cosh_le`: the bounds `exp (-x²) ≤ 1 / cosh² x` and
  `1 / cosh x ≤ (1 + exp (-x²)) / 2`.
* `Real.one_add_sq_div_two_add_le_cosh`, `Real.inv_cosh_le_one_sub_add`: the bounds
  `1 + x² / 2 + x⁴ / 24 ≤ cosh x` and `1 / cosh x ≤ 1 - x² / 2 + 5 x⁴ / 24`.
* `Real.cosh_mul_div_cosh_sq_le`: a bound of `cosh (θ x) / cosh² x` by a constant plus a multiple
  of `exp (-x²)`, for `1 ≤ θ² ≤ 4`.
* `Real.two_thirds_mul_sq_sub_le_tanh_sq`: `(2 / 3) x² - x⁴ / 6 ≤ tanh² x`.
-/

public section

open Set

namespace Real

/-- **`cosh (θ x)` is a convex function of `θ²`.** -/
theorem convexOn_cosh_sqrt_mul (x : ℝ) : ConvexOn ℝ (Ici 0) fun u => cosh (√u * x) := by
  have hs {u : ℝ} (hu : 0 ≤ u) : HasSum (fun n : ℕ => x ^ (2 * n) / (2 * n).factorial * u ^ n)
      (cosh (√u * x)) := by
    refine (hasSum_cosh (√u * x)).congr_fun fun n => ?_
    rw [mul_pow, pow_mul (√u), sq_sqrt hu]
    ring
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine hasSum_le (fun n => ?_) (hs (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)))
    (((hs hu).mul_left a).add ((hs hv).mul_left b))
  have h := (convexOn_pow n).2 hu hv ha hb hab
  simp only [smul_eq_mul] at h
  have hc : 0 ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    rw [pow_mul]; positivity
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)

/-- The ratio `cosh (b z) / cosh (a z)` is nondecreasing in `|z|` for `|a| ≤ |b|`, in a form without
division. -/
theorem cosh_mul_cosh_le_cosh_mul_cosh {a b z w : ℝ} (hab : |a| ≤ |b|) (hzw : |z| ≤ |w|) :
    cosh (b * z) * cosh (a * w) ≤ cosh (b * w) * cosh (a * z) := by
  have e : ∀ c u : ℝ, cosh (c * u) = cosh (|c| * |u|) := fun c u => by
    rw [← abs_mul, cosh_abs]
  rw [e b z, e a w, e b w, e a z]
  have ha := abs_nonneg a
  have hz := abs_nonneg z
  generalize |a| = a at *
  generalize |b| = b at *
  generalize |z| = z at *
  generalize |w| = w at *
  have key : ∀ u v : ℝ, cosh u * cosh v = (cosh (u + v) + cosh (u - v)) / 2 :=
    fun u v => by rw [cosh_add, cosh_sub]; ring
  rw [key, key]
  have h1 : 0 ≤ (b - a) * (w - z) := mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hzw)
  have h2 : 0 ≤ (b - a) * (w + z) := mul_nonneg (sub_nonneg.2 hab) (by linarith)
  have h3 : 0 ≤ a * z := mul_nonneg ha hz
  have h4 : 0 ≤ a * (w - z) := mul_nonneg ha (sub_nonneg.2 hzw)
  have h5 : 0 ≤ (b - a) * z := mul_nonneg (sub_nonneg.2 hab) hz
  refine div_le_div_of_nonneg_right (add_le_add (cosh_le_cosh.2 ?_)
    (cosh_le_cosh.2 ?_)) two_pos.le
  · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [abs_of_nonneg (by nlinarith : 0 ≤ b * w - a * z)]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The logarithmic derivative of `cosh (θ x) / cosh x` is at most `(θ² - 1) x`. -/
theorem mul_tanh_mul_sub_tanh_le {θ x : ℝ} (hθ : 1 ≤ θ) (hx : 0 ≤ x) :
    θ * tanh (θ * x) - tanh x ≤ (θ ^ 2 - 1) * x := by
  have hd (y : ℝ) : HasDerivAt (fun y => (θ ^ 2 - 1) * y - (θ * tanh (θ * y) - tanh y))
      (θ ^ 2 * tanh (θ * y) ^ 2 - tanh y ^ 2) y := by
    have h1 := (hasDerivAt_tanh_one_sub_sq (θ * y)).comp y ((hasDerivAt_id y).const_mul θ)
    refine (((hasDerivAt_id y).const_mul (θ ^ 2 - 1)).sub
      ((h1.const_mul θ).sub (hasDerivAt_tanh_one_sub_sq y))).congr_deriv ?_
    ring
  have hmono : MonotoneOn (fun y => (θ ^ 2 - 1) * y - (θ * tanh (θ * y) - tanh y)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici, mem_Ioi] at hy
    rw [(hd y).deriv, sub_nonneg]
    have h1 : tanh y ^ 2 ≤ tanh (θ * y) ^ 2 := sq_le_sq.2 (abs_tanh_le_abs_tanh.2 (by
      rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (hθ.trans (le_abs_self _))))
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hθ))
  have h := hmono self_mem_Ici hx hx
  simp only [mul_zero, tanh_zero, sub_zero] at h
  linarith

/-- **A Gaussian factor compensates a parameter `θ > 1`:** the function
`exp (-c x² / 2) cosh (θ x) / cosh x` is nonincreasing in `|x|` if `c ≥ 0` and `θ² ≤ 1 + c`. -/
theorem exp_neg_mul_cosh_div_cosh_le {c θ : ℝ} (hc : 0 ≤ c) (hθ : θ ^ 2 ≤ 1 + c) {x y : ℝ}
    (hxy : |x| ≤ |y|) :
    exp (-(c * y ^ 2 / 2)) * (cosh (θ * y) / cosh y) ≤
      exp (-(c * x ^ 2 / 2)) * (cosh (θ * x) / cosh x) := by
  rcases le_total |θ| 1 with h1 | h1
  · refine mul_le_mul (exp_le_exp.2 ?_) ?_ (by positivity) (exp_pos _).le
    · have := mul_le_mul_of_nonneg_left (sq_le_sq.2 hxy) hc
      linarith
    · have h2 := cosh_mul_cosh_le_cosh_mul_cosh (a := θ) (b := 1) (by simpa using h1) hxy
      rw [div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
      simpa only [one_mul, mul_comm (cosh (θ * _)) (cosh _)] using h2
  -- reduce to `θ ≥ 1` and `0 ≤ x ≤ y`
  have e (z : ℝ) : exp (-(c * z ^ 2 / 2)) * (cosh (θ * z) / cosh z) =
      exp (log (cosh (|θ| * |z|)) - log (cosh |z|) - c * |z| ^ 2 / 2) := by
    simp only [exp_sub, exp_log (cosh_pos _), ← abs_mul, cosh_abs, sq_abs, exp_neg]
    ring
  rw [e, e, exp_le_exp]
  have hd (z : ℝ) : HasDerivAt (fun z => log (cosh (|θ| * z)) - log (cosh z) - c * z ^ 2 / 2)
      (|θ| * tanh (|θ| * z) - tanh z - c * z) z := by
    have h2 := (hasDerivAt_log_cosh (|θ| * z)).comp z ((hasDerivAt_id z).const_mul |θ|)
    refine ((h2.sub (hasDerivAt_log_cosh z)).sub
      (((hasDerivAt_pow 2 z).const_mul c).div_const 2)).congr_deriv ?_
    push_cast
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    (mem_Ici.2 (abs_nonneg x)) (mem_Ici.2 (abs_nonneg y)) hxy
  rw [interior_Ici, mem_Ioi] at hz
  rw [(hd z).deriv]
  have h2 := mul_tanh_mul_sub_tanh_le h1 hz.le
  rw [sq_abs] at h2
  have h3 := mul_le_mul_of_nonneg_right hθ hz.le
  linarith

/-- The bound `exp (-x²) ≤ 1 / cosh² x`. -/
theorem exp_neg_sq_le_inv_cosh_sq (x : ℝ) : exp (-x ^ 2) ≤ (cosh x ^ 2)⁻¹ := by
  rw [exp_neg]
  refine inv_anti₀ (pow_pos (cosh_pos x) 2) ((pow_le_pow_left₀ (cosh_pos x).le
    (cosh_le_exp_half_sq x) 2).trans_eq ?_)
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The first three terms of the series of `cosh` are a lower bound. -/
theorem one_add_sq_div_two_add_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 + x ^ 4 / 24 ≤ cosh x := by
  have h1 := (hasSum_cosh x).summable.sum_le_tsum (Finset.range 3) fun n _ => by
    rw [pow_mul]; positivity
  rw [(hasSum_cosh x).tsum_eq] at h1
  simpa [Finset.sum_range_succ, Nat.factorial] using h1

/-- The bound `1 / cosh x ≤ 1 - x² / 2 + 5 x⁴ / 24`. The right side is the start of the series. -/
theorem inv_cosh_le_one_sub_add (x : ℝ) : (cosh x)⁻¹ ≤ 1 - x ^ 2 / 2 + 5 * x ^ 4 / 24 := by
  have h0 : 0 < 1 - x ^ 2 / 2 + 5 * x ^ 4 / 24 := by nlinarith [sq_nonneg (x ^ 2 - 6 / 5)]
  rw [inv_le_iff_one_le_mul₀ (cosh_pos x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_add_sq_div_two_add_le_cosh x) h0.le)
  have : 0 ≤ x ^ 6 / 12 + 5 * x ^ 8 / 576 := by positivity
  linarith

/-- The bound `1 / cosh x ≤ (1 + exp (-x²)) / 2`. Both sides are `1 - x² / 2 + O(x⁴)`. -/
theorem inv_cosh_le (x : ℝ) : (cosh x)⁻¹ ≤ (1 + exp (-x ^ 2)) / 2 := by
  -- `cosh x ≥ 1 + v` with `v = x² / 2`
  set v := x ^ 2 / 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have hc : 1 + v ≤ cosh x := one_add_sq_div_two_le_cosh x
  refine (inv_anti₀ (by linarith) hc).trans ?_
  -- `(1 - v) exp v ≤ (1 + v) exp (-v)`, which is `sinh v ≤ v cosh v`
  have hs : sinh v ≤ v * cosh v := by
    have h := (abs_tanh_le_abs v).trans_eq (abs_of_nonneg hv0)
    rw [tanh_eq_sinh_div_cosh] at h
    exact (div_le_iff₀ (cosh_pos v)).1 ((le_abs_self _).trans h)
  have h2 : (1 - v) * exp v ≤ (1 + v) * exp (-v) := by
    rw [sinh_eq, cosh_eq] at hs
    linarith
  have h3 : 1 - v ≤ (1 + v) * exp (-x ^ 2) := by
    have h := mul_le_mul_of_nonneg_right h2 (exp_pos (-v)).le
    simp only [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h
    rwa [show -x ^ 2 = -v + -v by rw [hv]; ring]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

/-- **An upper bound of `cosh (θ x) / cosh² x` with a Gaussian function,** for `1 ≤ θ² ≤ 4`. The
convexity in `θ²` reduces it to `θ = 1` and `θ = 2`. -/
theorem cosh_mul_div_cosh_sq_le {θ : ℝ} (h1 : 1 ≤ θ ^ 2) (h2 : θ ^ 2 ≤ 4) (x : ℝ) :
    cosh (θ * x) / cosh x ^ 2 ≤ θ ^ 2 / 2 + (1 - θ ^ 2 / 2) * exp (-x ^ 2) := by
  have hc := cosh_pos x
  have hconv := (convexOn_cosh_sqrt_mul x).2 (mem_Ici.2 zero_le_one) (mem_Ici.2 zero_le_four)
    (div_nonneg (sub_nonneg.2 h2) zero_le_three) (div_nonneg (sub_nonneg.2 h1) zero_le_three)
    (by ring)
  have e4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq zero_le_two
  have eθ : cosh (√(θ ^ 2) * x) = cosh (θ * x) := by
    rcases abs_choice θ with h | h <;> simp [sqrt_sq_eq_abs, h]
  simp only [smul_eq_mul, sqrt_one, one_mul, e4] at hconv
  rw [show (4 - θ ^ 2) / 3 * 1 + (θ ^ 2 - 1) / 3 * 4 = θ ^ 2 by ring, eθ, cosh_two_mul,
    sinh_sq] at hconv
  have h3 := div_le_div_of_nonneg_right hconv (pow_pos hc 2).le
  have h4 := mul_le_mul_of_nonneg_left (inv_cosh_le x) (sub_nonneg.2 h2)
  have h5 := mul_le_mul_of_nonneg_left (exp_neg_sq_le_inv_cosh_sq x) (sub_nonneg.2 h1)
  have e : ((4 - θ ^ 2) / 3 * cosh x + (θ ^ 2 - 1) / 3 * (cosh x ^ 2 + (cosh x ^ 2 - 1))) /
      cosh x ^ 2 = (4 - θ ^ 2) * (cosh x)⁻¹ / 3 +
        ((θ ^ 2 - 1) * 2 - (θ ^ 2 - 1) * (cosh x ^ 2)⁻¹) / 3 := by
    field_simp
    ring
  rw [e] at h3
  linarith

/-- A polynomial lower bound of `tanh²`. -/
theorem two_thirds_mul_sq_sub_le_tanh_sq (x : ℝ) :
    2 / 3 * x ^ 2 - 1 / 6 * x ^ 4 ≤ tanh x ^ 2 := by
  have hc := cosh_pos x
  have hv : 0 ≤ x ^ 2 / 2 := by positivity
  have h1 := pow_le_pow_left₀ (by linarith) (one_add_sq_div_two_le_cosh x) 2
  have h2 : tanh x ^ 2 = 1 - (cosh x ^ 2)⁻¹ := by
    rw [tanh_eq_sinh_div_cosh, div_pow, sinh_sq]
    field_simp
  have h3 := inv_anti₀ (by positivity) h1
  have h4 : ((1 + x ^ 2 / 2) ^ 2)⁻¹ ≤ 1 - (2 / 3 * x ^ 2 - 1 / 6 * x ^ 4) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    obtain ⟨v, hv'⟩ : ∃ v, v = x ^ 2 / 2 := ⟨_, rfl⟩
    rw [show x ^ 4 = (2 * (x ^ 2 / 2)) ^ 2 by ring, show x ^ 2 = 2 * (x ^ 2 / 2) by ring]
    simp only [← hv'] at hv ⊢
    nlinarith [mul_nonneg hv (sq_nonneg (v - 3 / 4)), sq_nonneg (v - 3 / 4), mul_nonneg hv hv]
  linarith

end Real
