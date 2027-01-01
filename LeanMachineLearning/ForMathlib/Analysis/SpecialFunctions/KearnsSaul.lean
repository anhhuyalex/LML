/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshSqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Kearns–Saul inequality

Let `X` take the value `1` with probability `p` and the value `0` with probability `1 - p`. Then
`E exp (t (X - p)) ≤ exp (c(p) t² / 4)` with `c(p) = (1 - 2 p) / log ((1 - p) / p)`. The constant
`c(p)` is also the logarithmic Sobolev constant of the two-point space, `Real.twoPointConstant`. It
is small for small `p`, and Hoeffding's lemma only has the constant `1 / 2` in the place of `c(p)`.

With `L = log ((1 - p) / p)` the inequality says that the quadratic function of `t - L` that touches
`log cosh ((t - L) / 2)` at `t = 0` and `t = 2 L` lies above it. This is the concavity of
`s ↦ log cosh √s`.

## Main results

* `Real.mul_exp_add_mul_exp_le_exp_twoPointConstant`: the inequality.
* `Real.mul_exp_add_mul_exp_eq_exp_twoPointConstant`: equality at `t = 2 log ((1 - p) / p)`.
* `Real.negMulLog_one_sub_le`: `(1 - p) log (1 / (1 - p)) ≤ p log (1 / p)` for `p ≤ 1 / 2`.
* `Real.twoPointConstant_le_mul_one_sub_div`: `c(q) ≤ q (1 - q) / (p log (1 / p))` for all
  `q ∈ [p, 1 - p]`.

## References

* M. Kearns and L. Saul, *Large deviation methods for approximate probabilistic inference*,
  Proceedings of the 14th Conference on Uncertainty in Artificial Intelligence (1998), 311–319.
-/

public section

open Set

namespace Real

/-- With `L = log ((1 - p) / p)` and `E = exp (L / 2)`, `2 p E cosh (L / 2) = 1` and
`2 p E sinh (L / 2) = 1 - 2 p`. -/
private theorem cosh_sinh_half_log {p L : ℝ} (hp0 : 0 < p) (hq : 0 < 1 - p)
    (hLdef : L = log ((1 - p) / p)) :
    exp (L / 2) * exp (L / 2) * p = 1 - p ∧ cosh (L / 2) * (2 * p * exp (L / 2)) = 1 ∧
      sinh (L / 2) * (2 * p * exp (L / 2)) = 1 - 2 * p := by
  have hE : exp (L / 2) * exp (L / 2) * p = 1 - p := by
    rw [← exp_add, add_halves, hLdef]
    rw [exp_log (div_pos hq hp0), div_mul_cancel₀ _ hp0.ne']
  have hinv : exp (-(L / 2)) * exp (L / 2) = 1 := by rw [← exp_add]; simp
  refine ⟨hE, ?_, ?_⟩
  · rw [cosh_eq]
    linear_combination hE + p * hinv
  · rw [sinh_eq]
    linear_combination hE - p * hinv

/-- The moment generating function of a centered Bernoulli variable as a ratio of hyperbolic
cosines. -/
private theorem mul_exp_add_mul_exp_eq_cosh_div_cosh {p L : ℝ} (hp0 : 0 < p) (hq : 0 < 1 - p)
    (hLdef : L = log ((1 - p) / p)) (t : ℝ) :
    p * exp (t * (1 - p)) + (1 - p) * exp (-(t * p)) =
      exp ((1 / 2 - p) * t) * (cosh ((t - L) / 2) / cosh (L / 2)) := by
  obtain ⟨hE, hcosh, -⟩ := cosh_sinh_half_log hp0 hq hLdef
  have hinv : exp (-(L / 2)) * exp (L / 2) = 1 := by rw [← exp_add]; simp
  have hdiv : cosh ((t - L) / 2) / cosh (L / 2) =
      cosh ((t - L) / 2) * (2 * p * exp (L / 2)) := by
    rw [div_eq_iff (cosh_pos _).ne', mul_assoc, mul_comm _ (cosh (L / 2))]
    rw [hcosh, mul_one]
  rw [hdiv]
  have e1 : exp (t * (1 - p)) = exp ((1 / 2 - p) * t) * exp (t / 2) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (-(t * p)) = exp ((1 / 2 - p) * t) * exp (-(t / 2)) := by
    rw [← exp_add]; ring_nf
  have e3 : exp ((t - L) / 2) = exp (t / 2) * exp (-(L / 2)) := by rw [← exp_add]; ring_nf
  have e4 : exp (-((t - L) / 2)) = exp (-(t / 2)) * exp (L / 2) := by rw [← exp_add]; ring_nf
  rw [e1, e2, cosh_eq]
  rw [e3, e4]
  linear_combination (-exp ((1 / 2 - p) * t) * exp (t / 2) * p) * hinv -
    exp ((1 / 2 - p) * t) * exp (-(t / 2)) * hE

/-- **The Kearns–Saul inequality**: a quadratic bound of the logarithmic moment generating function
of a centered Bernoulli variable, with the optimal constant. -/
theorem mul_exp_add_mul_exp_le_exp_twoPointConstant {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * exp (t * (1 - p)) + (1 - p) * exp (-(t * p)) ≤ exp (twoPointConstant p * t ^ 2 / 4) := by
  rcases hp0.eq_or_lt with rfl | hp0
  · simp
  rcases hp1.eq_or_lt with rfl | hp1
  · simp
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · refine (le_of_eq ?_).trans ((cosh_le_exp_half_sq (t / 2)).trans_eq ?_)
    · rw [cosh_eq]
      ring_nf
    · rw [twoPointConstant_half]
      ring_nf
  wlog hlt : p < 1 / 2 generalizing p t
  · have h := this (p := 1 - p) (sub_nonneg.2 hp1.le) (by linarith) (-t) (sub_pos.2 hp1)
      (by linarith) (fun h ↦ hp (by linarith)) (by
        have := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hp)
        linarith)
    rw [twoPointConstant_one_sub] at h
    convert h using 1 <;> ring_nf
  have hq : 0 < 1 - p := sub_pos.2 hp1
  set L := log ((1 - p) / p) with hLdef
  have hL : 0 < L := log_pos ((one_lt_div hp0).2 (by linarith))
  obtain ⟨-, hcosh, hsinh⟩ := cosh_sinh_half_log hp0 hq hLdef
  have htanh : tanh (L / 2) = 1 - 2 * p := by
    rw [tanh_eq_sinh_div_cosh, div_eq_iff (cosh_pos _).ne', ← hsinh]
    rw [mul_assoc, mul_comm _ (cosh _), hcosh, mul_one]
  have hle := log_cosh_le_add_tanh_div_mul (half_pos hL) ((t - L) / 2)
  rw [← sub_le_iff_le_add', ← log_div (cosh_pos _).ne' (cosh_pos _).ne',
    log_le_iff_le_exp (div_pos (cosh_pos _) (cosh_pos _)), htanh] at hle
  rw [mul_exp_add_mul_exp_eq_cosh_div_cosh hp0 hq hLdef]
  refine (mul_le_mul_of_nonneg_left hle (exp_nonneg _)).trans_eq ?_
  rw [← exp_add, twoPointConstant_of_ne hp, ← hLdef]
  congr 1
  field_simp
  ring

/-- There is equality in the Kearns–Saul inequality at `t = 2 log ((1 - p) / p)`, so its constant
cannot be improved for `p ≠ 1 / 2`. -/
theorem mul_exp_add_mul_exp_eq_exp_twoPointConstant {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≠ 1 / 2) (ht : t = 2 * log ((1 - p) / p)) :
    p * exp (t * (1 - p)) + (1 - p) * exp (-(t * p)) = exp (twoPointConstant p * t ^ 2 / 4) := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  set L := log ((1 - p) / p) with hLdef
  have hL : L ≠ 0 := log_ne_zero_of_pos_of_ne_one (div_pos hq hp0) fun h ↦ hp (by
    rw [div_eq_one_iff_eq hp0.ne'] at h
    linarith)
  have hE : exp L * p = 1 - p := by
    rw [hLdef, exp_log (div_pos hq hp0), div_mul_cancel₀ _ hp0.ne']
  have e1 : exp (t * (1 - p)) = exp L * exp L * exp (-(t * p)) := by
    rw [← exp_add, ← exp_add, ht]
    ring_nf
  have e2 : exp (twoPointConstant p * t ^ 2 / 4) = exp L * exp (-(t * p)) := by
    rw [← exp_add, twoPointConstant_of_ne hp, ← hLdef, ht]
    congr 1
    field_simp
    ring
  rw [e1, e2]
  linear_combination (exp L * exp (-(t * p)) - exp (-(t * p))) * hE

/-- `(1 - p) log (1 / (1 - p)) ≤ p log (1 / p)` for `p ≤ 1 / 2`. -/
theorem negMulLog_one_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    negMulLog (1 - p) ≤ negMulLog p := by
  have hint : interior (Icc (0 : ℝ) (1 / 2)) = Ioo 0 (1 / 2) := interior_Icc
  have hc : ConcaveOn ℝ (Icc 0 (1 / 2)) fun x ↦ negMulLog x - negMulLog (1 - x) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := fun x ↦ (-log x - 1) + (-log (1 - x) - 1)) (f'' := fun x ↦ -x⁻¹ + (1 - x)⁻¹)
      (by fun_prop) ?_ ?_ ?_ <;> rw [hint] <;> intro x hx
    · have h1 : 1 - x ≠ 0 := by linarith [hx.2]
      refine (((hasDerivAt_negMulLog hx.1.ne').sub ((hasDerivAt_negMulLog h1).comp x
        ((hasDerivAt_id x).const_sub 1))).congr_deriv ?_).hasDerivWithinAt
      ring
    · have h1 : 1 - x ≠ 0 := by linarith [hx.2]
      refine ((((hasDerivAt_log hx.1.ne').neg.sub_const 1).add
        ((((hasDerivAt_log h1).comp x ((hasDerivAt_id x).const_sub 1)).neg).sub_const
          1)).congr_deriv ?_).hasDerivWithinAt
      ring
    · have := inv_anti₀ hx.1 (by linarith [hx.2] : x ≤ 1 - x)
      linarith
  have h := hc.2 (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
    (sub_nonneg.2 (by linarith : 2 * p ≤ 1)) (by linarith : 0 ≤ 2 * p) (by ring)
  have e : 2 * p * (1 / 2) = p := by ring
  norm_num [e] at h
  exact h

/-- The two-point constant in terms of `s = log ((1 - q) / q)`. -/
theorem twoPointConstant_mul_log_eq {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : q ≠ 1 / 2) :
    twoPointConstant q = 2 * (q * (1 - q)) * (sinh (log ((1 - q) / q)) / log ((1 - q) / q)) := by
  have h1' : 0 < 1 - q := sub_pos.2 h1
  rw [twoPointConstant_of_ne hq, sinh_eq, ← log_inv]
  rw [exp_log (div_pos h1' h0), exp_log (inv_pos.2 (div_pos h1' h0))]
  field_simp
  ring

/-- The two-point constant is at most a multiple of the variance `q (1 - q)`, with a factor that is
the same for all `q ∈ [p, 1 - p]`. -/
theorem twoPointConstant_le_mul_one_sub_div {p q : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hq : q ∈ Icc p (1 - p)) :
    twoPointConstant q ≤ q * (1 - q) / negMulLog p := by
  wlog hq2 : q ≤ 1 / 2 generalizing q
  · have h := this (q := 1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩ (by linarith)
    rwa [twoPointConstant_one_sub, sub_sub_cancel, mul_comm (1 - q)] at h
  have hpL : 0 < negMulLog p := by
    rw [negMulLog, neg_mul, neg_pos]
    exact mul_neg_of_pos_of_neg hp0 (log_neg hp0 (by linarith))
  have hq0 : 0 < q := hp0.trans_le hq.1
  rcases hq2.eq_or_lt with rfl | hq2
  · rw [twoPointConstant_half, le_div_iff₀ hpL]
    have h := mul_le_mul_of_nonneg_left
      (one_sub_inv_le_log_of_pos (mul_pos two_pos hp0)) hp0.le
    rw [log_mul two_ne_zero hp0.ne', mul_inv, mul_sub] at h
    rw [mul_left_comm, mul_inv_cancel₀ hp0.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left (log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ))) hp0.le
    rw [negMulLog]
    linarith
  have hp2 : p < 1 / 2 := hq.1.trans_lt hq2
  have hs {x : ℝ} (h0 : 0 < x) (h : x < 1 / 2) : 0 < log ((1 - x) / x) :=
    log_pos ((one_lt_div h0).2 (by linarith))
  have hmono : log ((1 - q) / q) ≤ log ((1 - p) / p) :=
    log_le_log (div_pos (by linarith) hq0)
      (div_le_div₀ (by linarith) (by linarith [hq.1]) hp0 hq.1)
  have hsinh : ConvexOn ℝ (Ici 0) sinh := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) continuous_sinh.continuousOn
      (fun x _ ↦ (hasDerivAt_sinh x).hasDerivWithinAt)
      (fun x _ ↦ (hasDerivAt_cosh x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact (sinh_pos_iff.2 hx).le
  have hsec := hsinh.secant_mono (a := 0) self_mem_Ici (hs hq0 hq2).le (hs hp0 hp2).le
    (hs hq0 hq2).ne' (hs hp0 hp2).ne' hmono
  simp only [sinh_zero, sub_zero] at hsec
  have hP : 2 * (sinh (log ((1 - p) / p)) / log ((1 - p) / p)) ≤ (negMulLog p)⁻¹ := by
    have h1 := twoPointConstant_mul_log_eq hp0 (by linarith) hp2.ne
    have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    rw [← mul_le_mul_iff_right₀ hpp]
    refine (le_of_eq (by rw [h1]; ring) : _ ≤ twoPointConstant p).trans ?_
    rw [twoPointConstant_of_ne hp2.ne, ← div_eq_mul_inv, div_le_div_iff₀ (hs hp0 hp2) hpL,
      log_div (by linarith) hp0.ne']
    have h2 := negMulLog_one_sub_le hp0.le hp
    rw [negMulLog, negMulLog] at h2
    rw [negMulLog]
    nlinarith
  rw [twoPointConstant_mul_log_eq hq0 (by linarith) hq2.ne, div_eq_mul_inv, mul_comm 2,
    mul_assoc (q * (1 - q))]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsec zero_le_two).trans hP)
    (mul_nonneg hq0.le (by linarith))

end Real
