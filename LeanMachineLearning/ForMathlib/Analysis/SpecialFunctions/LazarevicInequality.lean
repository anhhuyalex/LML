/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The inequalities of Cusa–Huygens and Lazarević

For `x ≥ 0` this file proves `3 sinh x ≤ x (cosh x + 2)`, by three integrations of
`0 ≤ x sinh x`. At `2 x` this inequality says that the derivative of `x ^ 3 cosh x / sinh x ^ 3` is
at most `0`. So this quotient decreases on `(0, ∞)`. Its limit at `0` is `1`, and this gives
Lazarević's inequality `x ^ 3 cosh x ≤ sinh x ^ 3`.

The monotonicity compares the quotient at `x` and at `c x`, so the function
`(sinh x)⁻² - c² (sinh (c x))⁻²` decreases for `c ≥ 1`. For an integer `c = n` this is the variance
of the uniform law on `n` equally spaced points in the field `x`.

## Main results

* `Real.two_mul_cosh_le`: `2 cosh x ≤ x sinh x + 2`.
* `Real.three_mul_sinh_le`: the hyperbolic inequality of Cusa and Huygens.
* `Real.tanh_sq_mul_three_add_le`: `tanh² x (3 + 2 x²) ≤ 3 x²`, an upper bound that is exact up to
  the order `x⁴`.
* `Real.antitoneOn_pow_three_mul_cosh_div_sinh_pow_three`: the quotient decreases.
* `Real.pow_three_mul_cosh_le_sinh_pow_three`: Lazarević's inequality.
* `Real.antitoneOn_inv_sinh_sq_sub`: the difference of two inverse squares decreases.
* `Real.sinh_mul_sum_exp_equally_spaced`: the sum of `exp` over equally spaced points.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Springer, 1970, for the inequality of Lazarević.
-/

public section

open Filter Set Topology

namespace Real

/-- A function with the value `0` at `0` and a nonnegative derivative is nonnegative. -/
private theorem nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  rw [← h0]
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
    self_mem_Ici hx hx
  rw [interior_Ici] at hy
  rw [(hf y).deriv]
  exact h y (le_of_lt hy)

/-- `2 cosh x ≤ x sinh x + 2` for `x ≥ 0`. Both sides are `2 + x² + O(x⁴)`. -/
theorem two_mul_cosh_le {x : ℝ} (hx : 0 ≤ x) : 2 * cosh x ≤ x * sinh x + 2 := by
  have h1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x * cosh x - sinh x :=
    nonneg_of_hasDerivAt (f' := fun x => 1 * cosh x + x * sinh x - cosh x)
      (fun x => ((hasDerivAt_id' x).fun_mul (hasDerivAt_cosh x)).fun_sub (hasDerivAt_sinh x))
      (by simp) (fun x hx => by linarith [mul_nonneg hx (sinh_nonneg_iff.2 hx)]) hx
  have h2 := nonneg_of_hasDerivAt (f := fun x => x * sinh x + 2 - 2 * cosh x)
    (f' := fun x => 1 * sinh x + x * cosh x - 2 * sinh x)
    (fun x => (((hasDerivAt_id' x).fun_mul (hasDerivAt_sinh x)).add_const 2).fun_sub
      ((hasDerivAt_cosh x).const_mul 2))
    (by simp) (fun x hx => by linarith [h1 x hx]) hx
  linarith

/-- **The hyperbolic Cusa–Huygens inequality:** `3 sinh x ≤ x (cosh x + 2)` for `x ≥ 0`. -/
theorem three_mul_sinh_le {x : ℝ} (hx : 0 ≤ x) : 3 * sinh x ≤ x * (cosh x + 2) := by
  have h3 := nonneg_of_hasDerivAt (f := fun x => x * (cosh x + 2) - 3 * sinh x)
    (f' := fun x => 1 * (cosh x + 2) + x * sinh x - 3 * cosh x)
    (fun x => ((hasDerivAt_id' x).fun_mul ((hasDerivAt_cosh x).add_const 2)).fun_sub
      ((hasDerivAt_sinh x).const_mul 3))
    (by simp) (fun x hx => by linarith [two_mul_cosh_le hx]) hx
  linarith

/-- **A rational upper bound of `tanh²`:** `tanh² x ≤ 3 x² / (3 + 2 x²)`. Both sides are
`x² - 2 x⁴ / 3 + O(x⁶)`. -/
theorem tanh_sq_mul_three_add_le (x : ℝ) : tanh x ^ 2 * (3 + 2 * x ^ 2) ≤ 3 * x ^ 2 := by
  wlog hx : 0 ≤ x generalizing x
  · simpa using this (-x) (by linarith)
  -- for `y = 2 x` this is `12 (cosh y - 1) ≤ y² (cosh y + 5)`
  have key := nonneg_of_hasDerivAt (f := fun y => y ^ 2 * (cosh y + 5) - 12 * (cosh y - 1))
      (f' := fun y => ((2 : ℕ) * y ^ (2 - 1)) * (cosh y + 5) + y ^ 2 * sinh y - 12 * sinh y)
      (fun y => ((hasDerivAt_pow 2 y).fun_mul ((hasDerivAt_cosh y).add_const 5)).fun_sub
        (((hasDerivAt_cosh y).sub_const 1).const_mul 12)) (by simp) (fun y hy => by
          norm_num
          linarith [three_mul_sinh_le hy, mul_le_mul_of_nonneg_left (two_mul_cosh_le hy) hy])
      (x := 2 * x) (by positivity)
  rw [cosh_two_mul, cosh_sq] at key
  rw [tanh_eq_sinh_div_cosh, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [cosh_sq x, congrArg (3 * x ^ 2 * ·) (cosh_sq x)]

/-- **The quotient in Lazarević's inequality decreases:** the function `x³ cosh x / sinh³ x` is
nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_pow_three_mul_cosh_div_sinh_pow_three :
    AntitoneOn (fun x => x ^ 3 * cosh x / sinh x ^ 3) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) := ((hasDerivAt_pow 3 x).fun_mul (hasDerivAt_cosh x)).fun_div
    ((hasDerivAt_sinh x).fun_pow 3) (pow_pos (sinh_pos_iff.2 hx) 3).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => ?_
  have hx : 0 < x := interior_subset hx
  have h := three_mul_sinh_le (x := 2 * x) (by positivity)
  rw [sinh_two_mul, cosh_two_mul] at h
  have hs := sinh_pos_iff.2 hx
  rw [(hd x hx).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have e : (((3 : ℕ) : ℝ) * x ^ (3 - 1) * cosh x + x ^ 3 * sinh x) * sinh x ^ 3 -
      x ^ 3 * cosh x * (((3 : ℕ) : ℝ) * sinh x ^ (3 - 1) * cosh x) =
      x ^ 2 * sinh x ^ 2 * (3 * sinh x * cosh x - x * (cosh x ^ 2 + sinh x ^ 2 + 2)) := by
    simp only [Nat.add_one_sub_one, Nat.cast_ofNat]
    linear_combination -2 * x ^ 3 * sinh x ^ 2 * cosh_sq x
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- **Lazarević's inequality:** `x ^ 3 * cosh x ≤ sinh x ^ 3` for `x ≥ 0`. -/
theorem pow_three_mul_cosh_le_sinh_pow_three {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  obtain rfl | hx := hx.eq_or_lt
  · simp
  have hs := sinh_pos_iff.2 hx
  have h1 : Tendsto (fun y => sinh y / y) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_sinh 0).tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using h
  have h2 : Tendsto (fun y => cosh y / (sinh y / y) ^ 3) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun y => cosh y / (sinh y / y) ^ 3) (𝓝[>] 0) (𝓝 (cosh 0 / 1 ^ 3)) :=
      ((continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds).div (h1.pow 3) (by norm_num)
    rwa [cosh_zero, one_pow, div_one] at h
  have h3 : x ^ 3 * cosh x / sinh x ^ 3 ≤ 1 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    refine (antitoneOn_pow_three_mul_cosh_div_sinh_pow_three hy.1 hx hy.2.le).trans_eq ?_
    rw [div_pow, div_div_eq_mul_div, mul_comm]
  exact (div_le_one (pow_pos hs 3)).1 h3

/-- For `c ≥ 1` the function `(sinh x)⁻² - c² (sinh (c x))⁻²` is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_inv_sinh_sq_sub {c : ℝ} (hc : 1 ≤ c) :
    AntitoneOn (fun x => (sinh x ^ 2)⁻¹ - c ^ 2 * (sinh (c * x) ^ 2)⁻¹) (Ioi 0) := by
  have hc0 := one_pos.trans_le hc
  have hd (x : ℝ) (hx : 0 < x) := (((hasDerivAt_sinh x).fun_pow 2).fun_inv
    (pow_pos (sinh_pos_iff.2 hx) 2).ne').fun_sub ((((((hasDerivAt_id' x).const_mul c).sinh).fun_pow
      2).fun_inv (pow_pos (sinh_pos_iff.2 (mul_pos hc0 hx)) 2).ne').const_mul (c ^ 2))
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => ?_
  have hx : 0 < x := interior_subset hx
  have h := antitoneOn_pow_three_mul_cosh_div_sinh_pow_three hx (mul_pos hc0 hx)
    (le_mul_of_one_le_left hx.le hc)
  have hs := sinh_pos_iff.2 hx
  have hs' := sinh_pos_iff.2 (mul_pos hc0 hx)
  rw [(hd x hx).deriv]
  calc _ = 2 / x ^ 3 * ((c * x) ^ 3 * cosh (c * x) / sinh (c * x) ^ 3 -
        x ^ 3 * cosh x / sinh x ^ 3) := by
        field_simp
        ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 h)

/-- `∑ k < n, exp (x (2 k + 1 - n)) = sinh (n x) / sinh x`, without a division. -/
theorem sinh_mul_sum_exp_equally_spaced (n : ℕ) (x : ℝ) :
    sinh x * ∑ k ∈ Finset.range n, exp (x * (2 * k + 1 - n)) = sinh (n * x) := by
  have h (k : ℕ) : sinh x * exp (x * (2 * k + 1 - n)) =
      exp (x * (2 * (k + 1 : ℕ) - n)) / 2 - exp (x * (2 * k - n)) / 2 := by
    simp only [sinh_eq, ← sub_div, div_mul_eq_mul_div, sub_mul, ← exp_add]
    push_cast
    ring_nf
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => h k,
    Finset.sum_range_sub fun k : ℕ => exp (x * (2 * k - n)) / 2, sinh_eq]
  push_cast
  ring_nf

end Real
