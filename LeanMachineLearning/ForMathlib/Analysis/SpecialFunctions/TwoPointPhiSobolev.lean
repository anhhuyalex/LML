/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
import LeanMachineLearning.ForMathlib.Analysis.Convex.CompSqrt
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Fourier.BooleanCube.TwoPoint

/-!
# The two-point inequality between the variance and the entropy of a power

Let `X` have the values `a` and `b` with the probabilities `p` and `1 - p`. For `1 ≤ r ≤ 2` the gap
`E X ^ 2 - (E |X| ^ r) ^ (2 / r)` is at most a constant times the variance `p (1 - p) (a - b) ^ 2`.
The best constant `C(p, r)` is computed. It interpolates between the Poincaré inequality (`r = 1`,
`C = 1`) and the logarithmic Sobolev inequality, which is the limit of the inequality divided by
`2 - r` for `r → 2`.

For `p ≠ 1 / 2` the proof writes the inequality as a comparison of `(u ^ r + v ^ r) ^ (2 / r)` with
a symmetric quadratic form. With `u + v = 2` both sides are functions of `(u - v) ^ 2`. The left
side is convex in this variable, and the right side is its tangent. For `p = 1 / 2` it is the
two-point inequality of Bonami.

## Main definitions

* `Real.twoPointSobolevConstant`: the constant `C(p, r)`.

## Main results

* `Real.twoPoint_sub_rpow_le`: the inequality.
* `Real.isLeast_twoPointSobolevConstant`: the constant is optimal.
* `Real.tendsto_twoPointSobolevConstant_div`: `C(p, r) / (2 - r)` converges to
  `1 / (2 * twoPointConstant p)`, the constant of the logarithmic Sobolev inequality, for `r → 2`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 14.8 and 14.9 and Corollary 14.10.
-/

public section

open Set Filter Topology

namespace Real

private theorem rpow_rpow_two_div {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) :
    (x ^ r) ^ (2 / r) = x ^ 2 := by
  rw [← rpow_mul hx, mul_div_cancel₀ _ hr, rpow_two]

private theorem mul_rpow_add_mul_rpow {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (r : ℝ) :
    (c * u) ^ r + (c * v) ^ r = c ^ r * (u ^ r + v ^ r) := by
  rw [mul_rpow hc hu, mul_rpow hc hv, mul_add]

/-- The tangent of the convex function `((1 + √z) ^ r + (1 - √z) ^ r) ^ (2 / r)` at the point
`z = ((Q - P) / (Q + P)) ^ 2`. -/
private theorem tangent_le_rpow {r A D P Q : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) (hP : 0 < P)
    (hPQ : P < Q) (hsum : P ^ r + Q ^ r = 1) (eP : A * P ^ 2 + D * (P * Q) = P ^ r)
    (eQ : A * Q ^ 2 + D * (P * Q) = Q ^ r) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    2 * (A + D) + 2 * (A - D) * z ≤ ((1 + √z) ^ r + (1 - √z) ^ r) ^ (2 / r) := by
  have hr : 0 < r := by linarith
  have hQ : 0 < Q := hP.trans hPQ
  have hS : 0 < P + Q := add_pos hP hQ
  have hd : 0 < Q - P := sub_pos.2 hPQ
  set y := (Q - P) / (P + Q) with hy
  set c := 2 / (P + Q) with hc
  have hy0 : 0 < y := div_pos hd hS
  have hy1 : y < 1 := (div_lt_one hS).2 (by linarith)
  have hc0 : 0 < c := div_pos two_pos hS
  have e1 : 1 + y = c * Q := by rw [hy, hc]; field_simp; ring
  have e2 : 1 - y = c * P := by rw [hy, hc]; field_simp; ring
  have hsy : √(y ^ 2) = y := sqrt_sq hy0.le
  have hG : (1 + y) ^ r + (1 - y) ^ r = c ^ r := by
    rw [add_comm] at hsum
    have h := mul_rpow_add_mul_rpow hc0.le hQ.le hP.le r
    rwa [← e1, ← e2, hsum, mul_one] at h
  have hdiv {x : ℝ} (hx : 0 < x) : (c * x) ^ (r - 1) = c ^ r * x ^ r / (c * x) := by
    rw [rpow_sub (mul_pos hc0 hx), rpow_one, mul_rpow hc0.le hx.le]
  have hsqrt : HasDerivAt (fun z : ℝ => √z) (1 / (2 * y)) (y ^ 2) := by
    simpa only [hsy] using hasDerivAt_sqrt (pow_pos hy0 2).ne'
  have hder : HasDerivAt (fun z : ℝ => ((1 + √z) ^ r + (1 - √z) ^ r) ^ (2 / r))
      (2 * (A - D)) (y ^ 2) := by
    have h := (((hsqrt.const_add 1).rpow_const (p := r) (.inr h1)).add
      ((hsqrt.const_sub 1).rpow_const (p := r) (.inr h1))).rpow_const (p := 2 / r)
        (.inr ((one_le_div hr).2 h2))
    refine h.congr_deriv ?_
    have hcr : (c ^ r) ^ (2 / r - 1) = c ^ 2 / c ^ r := by
      rw [rpow_sub (rpow_pos_of_pos hc0 r), rpow_one, rpow_rpow_two_div hc0.le hr.ne']
    have hcr0 := (rpow_pos_of_pos hc0 r).ne'
    simp only [Pi.add_apply, hsy, hG, hcr]
    simp only [e1, e2, hdiv hQ, hdiv hP, ← eP, ← eQ]
    have hyc : y = c * (Q - P) / 2 := by rw [hy, hc]; field_simp
    have hcS : c * (P + Q) = 2 := by rw [hc]; field_simp
    rw [hyc]
    field_simp
    ring
  have h := (convexOn_one_add_sqrt_rpow_add_rpow h1 h2 ((one_le_div hr).2
    h2)).add_mul_sub_le_of_hasDerivWithinAt (x := y ^ 2) ⟨by positivity, by nlinarith⟩ hz
      hder.hasDerivWithinAt
  refine le_trans (le_of_eq ?_) h
  rw [hsy, hG, rpow_rpow_two_div hc0.le hr.ne']
  have : A * (Q ^ 2 + P ^ 2) + 2 * D * (P * Q) = 1 := by linarith
  have h3 : c ^ 2 = A * ((1 + y) ^ 2 + (1 - y) ^ 2) + 2 * D * ((1 - y) * (1 + y)) := by
    rw [e1, e2]
    linear_combination -c ^ 2 * this
  rw [h3]
  ring

/-- **A symmetric quadratic form below the square of the `ℓ^r` norm.** For `1 ≤ r ≤ 2` let the
gradients of `A * (u ^ 2 + v ^ 2) + 2 * D * (u * v)` and of `(u ^ r + v ^ r) ^ (2 / r)` agree at a
point `(P, Q)` with `P ≠ Q` on the unit sphere of `ℓ^r`. Then the quadratic form is at most
`(u ^ r + v ^ r) ^ (2 / r)` in the whole quadrant. -/
private theorem quadratic_le_rpow {r A D P Q : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) (hP : 0 < P)
    (hQ : 0 < Q) (hPQ : P ≠ Q) (hsum : P ^ r + Q ^ r = 1) (eP : A * P ^ 2 + D * (P * Q) = P ^ r)
    (eQ : A * Q ^ 2 + D * (P * Q) = Q ^ r) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    A * (u ^ 2 + v ^ 2) + 2 * D * (u * v) ≤ (u ^ r + v ^ r) ^ (2 / r) := by
  have hr : 0 < r := by linarith
  wlog hlt : P < Q generalizing P Q
  · exact this hQ hP hPQ.symm (by rw [add_comm, hsum]) (by rw [mul_comm Q, eQ])
      (by rw [mul_comm Q, eP]) (hPQ.lt_or_gt.resolve_left hlt)
  wlog hvu : v ≤ u generalizing u v
  · simpa only [add_comm, mul_comm] using this hv hu (le_of_not_ge hvu)
  rcases hu.eq_or_lt with rfl | hu
  · obtain rfl : v = 0 := le_antisymm hvu hv
    simpa using rpow_nonneg (add_nonneg (rpow_nonneg le_rfl r) (rpow_nonneg le_rfl r)) (2 / r)
  set m := (u + v) / 2 with hm
  set y := (u - v) / (u + v) with hy
  have hs : 0 < u + v := by linarith
  have hm0 : 0 < m := by positivity
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.2 hvu) hs.le
  have hy1 : y ≤ 1 := (div_le_one hs).2 (by linarith)
  have eu : u = m * (1 + y) := by rw [hm, hy]; field_simp; ring
  have ev : v = m * (1 - y) := by rw [hm, hy]; field_simp; ring
  have h := tangent_le_rpow h1 h2 hP hlt hsum eP eQ (z := y ^ 2) ⟨by positivity, by nlinarith⟩
  rw [sqrt_sq hy0] at h
  have hX : 0 ≤ (1 + y) ^ r + (1 - y) ^ r :=
    add_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg (by linarith) _)
  have hN : (u ^ r + v ^ r) ^ (2 / r) = m ^ 2 * ((1 + y) ^ r + (1 - y) ^ r) ^ (2 / r) := by
    have h := mul_rpow_add_mul_rpow hm0.le (show 0 ≤ 1 + y by linarith)
      (show 0 ≤ 1 - y by linarith) r
    rw [← eu, ← ev] at h
    rw [h, mul_rpow (rpow_nonneg hm0.le _) hX, rpow_rpow_two_div hm0.le hr.ne']
  rw [hN, eu, ev]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (sq_nonneg m))

/-- The best constant in the inequality between the variance and the entropy of the power `r` on
two points with the probabilities `p` and `1 - p`. -/
noncomputable def twoPointSobolevConstant (p r : ℝ) : ℝ :=
  if p = 1 / 2 then 2 - r else
    (p ^ (1 - 2 / r) - (1 - p) ^ (1 - 2 / r)) /
      ((1 - p) * p ^ (1 - 2 / r) - p * (1 - p) ^ (1 - 2 / r))

theorem twoPointSobolevConstant_half (r : ℝ) : twoPointSobolevConstant (1 / 2) r = 2 - r := by
  simp [twoPointSobolevConstant]

theorem twoPointSobolevConstant_of_ne {p : ℝ} (hp : p ≠ 1 / 2) (r : ℝ) :
    twoPointSobolevConstant p r = (p ^ (1 - 2 / r) - (1 - p) ^ (1 - 2 / r)) /
      ((1 - p) * p ^ (1 - 2 / r) - p * (1 - p) ^ (1 - 2 / r)) := by
  rw [twoPointSobolevConstant, ite_eq_right hp]

theorem twoPointSobolevConstant_one_sub (p r : ℝ) :
    twoPointSobolevConstant (1 - p) r = twoPointSobolevConstant p r := by
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · norm_num
  · rw [twoPointSobolevConstant_of_ne hp, twoPointSobolevConstant_of_ne fun h => hp (by linarith),
      sub_sub_cancel, ← neg_div_neg_eq]
    simp only [neg_sub]

/-- The constant in terms of `p ^ (2 / r)`. -/
private theorem twoPointSobolevConstant_mul {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≠ 1 / 2) (hr : 0 < r) : twoPointSobolevConstant p r * (p * (1 - p)) =
      ((1 - p) * p ^ (2 / r) - p * (1 - p) ^ (2 / r)) / (p ^ (2 / r) - (1 - p) ^ (2 / r)) := by
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  have hX := rpow_pos_of_pos hp0 (2 / r)
  have hY := rpow_pos_of_pos hq0 (2 / r)
  have hne : p ^ (2 / r) - (1 - p) ^ (2 / r) ≠ 0 := fun h => hp (by
    have := (rpow_left_inj hp0.le hq0.le (div_pos two_pos hr).ne').1 (sub_eq_zero.1 h)
    linarith)
  have hd : (1 - p) * (p / p ^ (2 / r)) - p * ((1 - p) / (1 - p) ^ (2 / r)) =
      p * (1 - p) * ((1 - p) ^ (2 / r) - p ^ (2 / r)) / (p ^ (2 / r) * (1 - p) ^ (2 / r)) := by
    field_simp
  have hne' : (1 - p) ^ (2 / r) - p ^ (2 / r) ≠ 0 := fun h => hne (by linarith)
  simp only [twoPointSobolevConstant_of_ne hp, rpow_sub hp0, rpow_sub hq0, rpow_one, hd]
  field_simp
  ring

private theorem twoPointNorm_sq {r : ℝ} (a b : ℝ) :
    TauCeti.twoPointNorm r a b ^ 2 = ((|a + b| ^ r + |a - b| ^ r) / 2) ^ (2 / r) := by
  rw [TauCeti.twoPointNorm_def, ← rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

private theorem twoPointNorm_two_sq (a b : ℝ) :
    TauCeti.twoPointNorm 2 a b ^ 2 = a ^ 2 + b ^ 2 := by
  simp only [twoPointNorm_sq, div_self (two_ne_zero (α := ℝ)), rpow_one, rpow_two, sq_abs]
  ring

/-- The case `p = 1 / 2` is the inequality of Bonami with the exponents `r` and `2`. -/
private theorem half_twoPoint_sub_rpow_le {r a b : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 1 / 2 * a ^ 2 + (1 - 1 / 2) * b ^ 2 -
        (1 / 2 * a ^ r + (1 - 1 / 2) * b ^ r) ^ (2 / r) ≤
      twoPointSobolevConstant (1 / 2) r * (1 / 2 * (1 - 1 / 2) * (a - b) ^ 2) := by
  have ea : (a + b) / 2 + (a - b) / 2 = a := by ring
  have eb : (a + b) / 2 - (a - b) / 2 = b := by ring
  have h := pow_le_pow_left₀ (TauCeti.twoPointNorm_nonneg _ _ _)
    (TauCeti.twoPointNorm_mul_le (ρ := √(r - 1)) h2 one_lt_two
      (by rw [sq_sqrt (by linarith)]; linarith) ((a + b) / 2) ((a - b) / 2)) 2
  have hs : √(r - 1) ^ 2 = r - 1 := sq_sqrt (by linarith)
  rw [twoPointNorm_two_sq, twoPointNorm_sq, ea, eb] at h
  rw [abs_of_nonneg ha, abs_of_nonneg hb] at h
  rw [twoPointSobolevConstant_half,
    show 1 / 2 * a ^ r + (1 - 1 / 2) * b ^ r = (a ^ r + b ^ r) / 2 by ring]
  linear_combination h - (a - b) ^ 2 / 4 * hs

/-- **The two-point inequality between the variance and the entropy of a power**, for nonnegative
values. -/
private theorem twoPoint_sub_rpow_le_of_nonneg {p r a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h1 : 1 ≤ r) (h2 : r ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p * a ^ 2 + (1 - p) * b ^ 2 - (p * a ^ r + (1 - p) * b ^ r) ^ (2 / r) ≤
      twoPointSobolevConstant p r * (p * (1 - p) * (a - b) ^ 2) := by
  have hr : 0 < r := by linarith
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · exact half_twoPoint_sub_rpow_le h1 h2 ha hb
  set P := p ^ r⁻¹ with hPdef
  set Q := (1 - p) ^ r⁻¹ with hQdef
  have hP : 0 < P := rpow_pos_of_pos hp0 _
  have hQ : 0 < Q := rpow_pos_of_pos hq0 _
  have hPr : P ^ r = p := rpow_inv_rpow hp0.le hr.ne'
  have hQr : Q ^ r = 1 - p := rpow_inv_rpow hq0.le hr.ne'
  have hP2 : p ^ (2 / r) = P ^ 2 := by
    rw [hPdef, ← rpow_mul_natCast hp0.le]
    congr 1
    push_cast
    ring
  have hQ2 : (1 - p) ^ (2 / r) = Q ^ 2 := by
    rw [hQdef, ← rpow_mul_natCast hq0.le]
    congr 1
    push_cast
    ring
  have hPQ : P ≠ Q := fun h => hp (by
    have : P ^ r = Q ^ r := by rw [h]
    linarith)
  have hne : P ^ 2 - Q ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 hPQ)
  have hK := twoPointSobolevConstant_mul hp0 hp1 hp hr
  rw [hP2, hQ2] at hK
  set K := twoPointSobolevConstant p r * (p * (1 - p)) with hKdef
  have hKP : (p - (1 - p)) / (P ^ 2 - Q ^ 2) * P ^ 2 + K = p := by
    rw [hK]
    field_simp
    ring
  have hKQ : (p - (1 - p)) / (P ^ 2 - Q ^ 2) * Q ^ 2 + K = 1 - p := by
    rw [hK]
    field_simp
    ring
  have hD : K / (P * Q) * (P * Q) = K := div_mul_cancel₀ _ (by positivity)
  have h := quadratic_le_rpow h1 h2 hP hQ hPQ (by rw [hPr, hQr]; ring)
    (by rw [hD, hPr, hKP]) (by rw [hD, hQr, hKQ]) (mul_nonneg hP.le ha) (mul_nonneg hQ.le hb)
  rw [mul_rpow hP.le ha, mul_rpow hQ.le hb, hPr, hQr] at h
  have e : twoPointSobolevConstant p r * (p * (1 - p) * (a - b) ^ 2) = K * (a - b) ^ 2 := by
    rw [hKdef]; ring
  rw [e]
  linear_combination h - a ^ 2 * hKP - b ^ 2 * hKQ - 2 * a * b * hD

/-- The constant is nonnegative for `r ≤ 2`. -/
theorem twoPointSobolevConstant_nonneg {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (h2 : r ≤ 2) : 0 ≤ twoPointSobolevConstant p r := by
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · rw [twoPointSobolevConstant_half]
    linarith
  wlog hlt : p < 1 / 2 generalizing p
  · rw [← twoPointSobolevConstant_one_sub]
    exact this (by linarith) (by linarith) (fun h => hp (by linarith))
      (by linarith [hp.lt_or_gt.resolve_left hlt])
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  have h : (1 - p) ^ (1 - 2 / r) ≤ p ^ (1 - 2 / r) := rpow_le_rpow_of_nonpos hp0 (by linarith)
    (sub_nonpos.2 ((one_le_div hr).2 h2))
  rw [twoPointSobolevConstant_of_ne hp]
  refine div_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ?_)
  exact mul_le_mul (by linarith) h (rpow_nonneg hq0.le _) hq0.le

/-- **The two-point inequality between the variance and the entropy of a power** (Boucheron, Lugosi
and Massart, Theorems 14.8 and 14.9 for one variable). -/
theorem twoPoint_sub_rpow_le {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h1 : 1 ≤ r) (h2 : r ≤ 2)
    (a b : ℝ) : p * a ^ 2 + (1 - p) * b ^ 2 - (p * |a| ^ r + (1 - p) * |b| ^ r) ^ (2 / r) ≤
      twoPointSobolevConstant p r * (p * (1 - p) * (a - b) ^ 2) := by
  have h := twoPoint_sub_rpow_le_of_nonneg hp0 hp1 h1 h2 (abs_nonneg a) (abs_nonneg b)
  rw [sq_abs, sq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (mul_pos hp0 (sub_pos.2 hp1)).le) (twoPointSobolevConstant_nonneg hp0 hp1 (by linarith) h2))
  exact sq_le_sq.2 (abs_abs_sub_abs_le a b)

/-- For `p ≠ 1 / 2` there is equality at the values `(1 - p) ^ (2 / r)` and `p ^ (2 / r)`. -/
theorem twoPoint_sub_rpow_eq {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2)
    (hr : 0 < r) : p * ((1 - p) ^ (2 / r)) ^ 2 + (1 - p) * (p ^ (2 / r)) ^ 2 -
        (p * ((1 - p) ^ (2 / r)) ^ r + (1 - p) * (p ^ (2 / r)) ^ r) ^ (2 / r) =
      twoPointSobolevConstant p r * (p * (1 - p) * ((1 - p) ^ (2 / r) - p ^ (2 / r)) ^ 2) := by
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  have hne : p ^ (2 / r) - (1 - p) ^ (2 / r) ≠ 0 := fun h => hp (by
    have := (rpow_left_inj hp0.le hq0.le (div_pos two_pos hr).ne').1 (sub_eq_zero.1 h)
    linarith)
  have e {x : ℝ} (hx : 0 < x) : (x ^ (2 / r)) ^ r = x ^ 2 := by
    rw [← rpow_mul hx.le, div_mul_cancel₀ _ hr.ne', rpow_two]
  have e' : p * (1 - p) ^ 2 + (1 - p) * p ^ 2 = p * (1 - p) := by ring
  rw [e hp0, e hq0, e', mul_rpow hp0.le hq0.le]
  rw [← mul_assoc, twoPointSobolevConstant_mul hp0 hp1 hp hr]
  field_simp
  ring

/-- **The constant is optimal** (Boucheron, Lugosi and Massart, Theorem 14.9). -/
theorem isLeast_twoPointSobolevConstant {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h1 : 1 ≤ r)
    (h2 : r ≤ 2) : IsLeast {C : ℝ | ∀ a b : ℝ, p * a ^ 2 + (1 - p) * b ^ 2 -
      (p * |a| ^ r + (1 - p) * |b| ^ r) ^ (2 / r) ≤ C * (p * (1 - p) * (a - b) ^ 2)}
      (twoPointSobolevConstant p r) := by
  have hr : 0 < r := by linarith
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  refine ⟨twoPoint_sub_rpow_le hp0 hp1 h1 h2, fun C hC => ?_⟩
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · rw [twoPointSobolevConstant_half]
    by_contra! hlt
    -- Then the inequality of Bonami would hold with a larger factor than `√(r - 1)`.
    have h := (TauCeti.twoPointNorm_mul_le_iff (p := r) (q := 2) (ρ := √(1 - C)) h1 h2
      (sqrt_nonneg _)).1 fun a b => ?_
    · rw [sq_sqrt (by linarith)] at h
      linarith [h.2]
    · refine (sq_le_sq₀ (TauCeti.twoPointNorm_nonneg _ _ _)
        (TauCeti.twoPointNorm_nonneg _ _ _)).1 ?_
      have h := hC (a + b) (a - b)
      rw [show 1 / 2 * |a + b| ^ r + (1 - 1 / 2) * |a - b| ^ r =
        (|a + b| ^ r + |a - b| ^ r) / 2 by ring] at h
      rw [twoPointNorm_two_sq, twoPointNorm_sq, mul_pow, sq_sqrt (by linarith)]
      linear_combination h
  · have h := hC ((1 - p) ^ (2 / r)) (p ^ (2 / r))
    rw [abs_of_pos (rpow_pos_of_pos hp0 _), abs_of_pos (rpow_pos_of_pos hq0 _),
      twoPoint_sub_rpow_eq hp0 hp1 hp hr] at h
    refine le_of_mul_le_mul_right h (mul_pos (mul_pos hp0 hq0) (sq_pos_of_ne_zero fun h => hp ?_))
    have := (rpow_left_inj hq0.le hp0.le (div_pos two_pos hr).ne').1 (sub_eq_zero.1 h)
    linarith

/-- **The limit `r → 2` of the constant** (Boucheron, Lugosi and Massart, proof of
Corollary 14.10): `C(p, r) / (2 - r)` converges to `1 / (2 * twoPointConstant p)`, which is
`log ((1 - p) / p) / (2 * (1 - 2 * p))` for `p ≠ 1 / 2`. -/
theorem tendsto_twoPointSobolevConstant_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun r => twoPointSobolevConstant p r / (2 - r)) (𝓝[≠] 2)
      (𝓝 (1 / (2 * twoPointConstant p))) := by
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [twoPointSobolevConstant_half, twoPointConstant_half, div_self (sub_ne_zero.2 (Ne.symm hr))]
    norm_num
  have he : HasDerivAt (fun r : ℝ => 1 - 2 / r) (1 / 2) 2 :=
    (((hasDerivAt_inv two_ne_zero).const_mul 2).const_sub 1).congr_deriv (by norm_num)
  have hpow {x : ℝ} (hx : 0 < x) : HasDerivAt (fun r : ℝ => x ^ (1 - 2 / r)) (log x / 2) 2 :=
    (he.const_rpow hx).congr_deriv (by norm_num; ring)
  have hN := (((hpow hp0).sub (hpow hq0)).tendsto_slope)
  have hD : Tendsto (fun r : ℝ => (1 - p) * p ^ (1 - 2 / r) - p * (1 - p) ^ (1 - 2 / r)) (𝓝[≠] 2)
      (𝓝 (1 - 2 * p)) := by
    have := (((hpow hp0).const_mul (1 - p)).sub
      ((hpow hq0).const_mul p)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {2}ᶜ))
    refine this.trans (le_of_eq ?_)
    norm_num
    ring
  have hne : 1 - 2 * p ≠ 0 := fun h => hp (by linarith)
  have h := (hN.div hD hne).neg
  rw [twoPointConstant_of_ne hp, log_div hq0.ne' hp0.ne']
  refine (h.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have h2 : 2 - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
    have h2' : r - 2 = -(2 - r) := by ring
    simp only [Pi.div_apply, Pi.sub_apply, slope_def_field, twoPointSobolevConstant_of_ne hp, h2',
      div_self (two_ne_zero (α := ℝ)), sub_self, rpow_zero, sub_zero, div_neg, neg_div, neg_neg]
    rw [div_right_comm]
  · congr 1
    field_simp
    ring

end Real
