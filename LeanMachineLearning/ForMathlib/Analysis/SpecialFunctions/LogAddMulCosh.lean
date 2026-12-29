/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The function `log (p + q cosh (β x))`

For `p ≥ 0` and `q > 0` the function `log (p + q cosh (β x))` is smooth, convex and even, and its
derivative is bounded by `|β|`. For `β = 1` the second derivative is
`q (p cosh x + q) / (p + q cosh x)²`. This file proves that the second derivative decreases on
`[0, ∞)` if and only if `p ≤ 2 q`. For `p + q = 1` the function is the cumulant generating function
of a variable with the values `-1`, `0`, `1` and the probabilities `q / 2`, `p`, `q / 2`, and the
condition is `p ≤ 2 / 3`.

## Main results

* `Real.deriv_log_add_mul_cosh_mul`, `Real.deriv_deriv_log_add_mul_cosh_mul`: the derivatives.
* `Real.contDiff_log_add_mul_cosh_mul`, `Real.convexOn_log_add_mul_cosh_mul`,
  `Real.abs_deriv_log_add_mul_cosh_mul_le`: regularity.
* `Real.antitoneOn_deriv_deriv_log_add_mul_cosh_iff`: the condition `p ≤ 2 q`.
-/

public section

open Set

namespace Real

variable {p q : ℝ}

/-- The number `p + q cosh x` is positive. -/
theorem add_mul_cosh_pos (hp : 0 ≤ p) (hq : 0 < q) (x : ℝ) : 0 < p + q * cosh x :=
  add_pos_of_nonneg_of_pos hp (mul_pos hq (cosh_pos x))

private theorem hasDerivAt_log_add_mul_cosh_mul (hp : 0 ≤ p) (hq : 0 < q) (β x : ℝ) :
    HasDerivAt (fun x => log (p + q * cosh (β * x)))
      (q * β * sinh (β * x) / (p + q * cosh (β * x))) x := by
  have h := ((((hasDerivAt_id x).const_mul β).cosh.const_mul q).const_add p).log
    (add_mul_cosh_pos hp hq (β * x)).ne'
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- The first derivative of `log (p + q cosh (β x))`. -/
theorem deriv_log_add_mul_cosh_mul (hp : 0 ≤ p) (hq : 0 < q) (β x : ℝ) :
    deriv (fun x => log (p + q * cosh (β * x))) x =
      q * β * sinh (β * x) / (p + q * cosh (β * x)) :=
  (hasDerivAt_log_add_mul_cosh_mul hp hq β x).deriv

/-- The second derivative of `log (p + q cosh (β x))`. -/
theorem deriv_deriv_log_add_mul_cosh_mul (hp : 0 ≤ p) (hq : 0 < q) (β x : ℝ) :
    deriv (deriv fun x => log (p + q * cosh (β * x))) x =
      q * β ^ 2 * (p * cosh (β * x) + q) / (p + q * cosh (β * x)) ^ 2 := by
  have hl : HasDerivAt (fun x => β * x) β x := by simpa using (hasDerivAt_id x).const_mul β
  rw [funext (deriv_log_add_mul_cosh_mul hp hq β)]
  refine ((hl.sinh.const_mul (q * β)).fun_div ((hl.cosh.const_mul q).const_add p)
    (add_mul_cosh_pos hp hq _).ne').deriv.trans ?_
  congr 1
  linear_combination q ^ 2 * β ^ 2 * cosh_sq_sub_sinh_sq (β * x)

/-- The function `log (p + q cosh (β x))` is smooth. -/
theorem contDiff_log_add_mul_cosh_mul {n : WithTop ℕ∞} (hp : 0 ≤ p) (hq : 0 < q) (β : ℝ) :
    ContDiff ℝ n fun x => log (p + q * cosh (β * x)) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_cosh.comp (by fun_prop)))).log
    fun _ => (add_mul_cosh_pos hp hq _).ne'

/-- The function `log (p + q cosh (β x))` is convex. -/
theorem convexOn_log_add_mul_cosh_mul (hp : 0 ≤ p) (hq : 0 < q) (β : ℝ) :
    ConvexOn ℝ univ fun x => log (p + q * cosh (β * x)) := by
  have hs := contDiff_log_add_mul_cosh_mul (n := 2) hp hq β
  refine convexOn_univ_of_deriv2_nonneg (hs.differentiable (by simp))
    ((contDiff_succ_iff_deriv (n := 1)).1 hs).2.2.differentiable_one fun x => ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
    deriv_deriv_log_add_mul_cosh_mul hp hq]
  have := cosh_pos (β * x)
  positivity

/-- The derivative of `log (p + q cosh (β x))` is bounded by `|β|`. -/
theorem abs_deriv_log_add_mul_cosh_mul_le (hp : 0 ≤ p) (hq : 0 < q) (β x : ℝ) :
    |deriv (fun x => log (p + q * cosh (β * x))) x| ≤ |β| := by
  have hpos := add_mul_cosh_pos hp hq (β * x)
  rw [deriv_log_add_mul_cosh_mul hp hq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  simp only [abs_mul, abs_of_pos hq]
  rw [mul_comm q, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  have h3 : |sinh (β * x)| ≤ cosh (β * x) := abs_le.2
    ⟨by linarith [cosh_add_sinh (β * x), exp_pos (β * x)], (sinh_lt_cosh _).le⟩
  linarith [mul_le_mul_of_nonneg_left h3 hq.le]

/-- The comparison of `(p a + q) / (p + q a)²` at two points. -/
private theorem mul_sq_sub_mul_sq (p q a b : ℝ) :
    (p * a + q) * (p + q * b) ^ 2 - (p * b + q) * (p + q * a) ^ 2 =
      (b - a) * ((2 * q - p) * (p + q) ^ 2 +
        q ^ 2 * (p * (a * b - 1) + q * (a + b - 2))) := by
  ring

/-- **The second derivative of `log (p + q cosh x)` decreases on `[0, ∞)` if and only if
`p ≤ 2 q`,** for `p ≥ 0` and `q > 0`. -/
theorem antitoneOn_deriv_deriv_log_add_mul_cosh_iff (hp : 0 ≤ p) (hq : 0 < q) :
    AntitoneOn (deriv (deriv fun x => log (p + q * cosh x))) (Ici 0) ↔ p ≤ 2 * q := by
  have h0 {a : ℝ} (ha : 1 ≤ a) : 0 < (p + q * a) ^ 2 := by positivity
  have hd (x : ℝ) : deriv (deriv fun x => log (p + q * cosh x)) x =
      q * (p * cosh x + q) / (p + q * cosh x) ^ 2 := by
    simpa only [one_mul, one_pow, mul_one] using deriv_deriv_log_add_mul_cosh_mul hp hq 1 x
  refine ⟨fun h => ?_, fun h x hx y hy hxy => ?_⟩
  · by_contra! hlt
    -- close to `cosh x = 1` the second derivative increases
    have hc : 0 < (p - 2 * q) * (p + q) ^ 2 := mul_pos (sub_pos.2 hlt) (by positivity)
    have hq2 : 0 < q ^ 2 * (p + q) := by positivity
    obtain ⟨ε, hε, hlt'⟩ := exists_pos_mul_lt hc (q ^ 2 * (p + q))
    have hx := h self_mem_Ici (arcosh_nonneg (by linarith : 1 ≤ 1 + ε))
      (arcosh_nonneg (by linarith : 1 ≤ 1 + ε))
    simp only [hd, cosh_zero, cosh_arcosh (by linarith : 1 ≤ 1 + ε)] at hx
    rw [div_le_div_iff₀ (h0 (by linarith)) (h0 le_rfl), mul_assoc, mul_assoc] at hx
    have h2 := le_of_mul_le_mul_left hx hq
    have h3 := mul_sq_sub_mul_sq p q 1 (1 + ε)
    have h4 : (1 + ε - 1) * ((2 * q - p) * (p + q) ^ 2 +
        q ^ 2 * (p * (1 * (1 + ε) - 1) + q * (1 + (1 + ε) - 2))) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · have ha := one_le_cosh x
    have hab : cosh x ≤ cosh y := cosh_le_cosh.2 (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])
    simp only [hd]
    rw [div_le_div_iff₀ (h0 (ha.trans hab)) (h0 ha), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (sub_nonneg.1 ?_) hq.le
    rw [mul_sq_sub_mul_sq]
    have h1 : 0 ≤ cosh x * cosh y - 1 := sub_nonneg.2 (one_le_mul_of_one_le_of_one_le ha
      (ha.trans hab))
    have h2 : 0 ≤ cosh x + cosh y - 2 := by linarith
    have h3 : 0 ≤ 2 * q - p := sub_nonneg.2 h
    exact mul_nonneg (sub_nonneg.2 hab) (by positivity)

end Real
