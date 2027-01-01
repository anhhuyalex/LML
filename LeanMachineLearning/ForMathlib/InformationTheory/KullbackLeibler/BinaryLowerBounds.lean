/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv

/-!
# Lower bounds for the binary relative entropy

`TauCeti.klBin a b` is the relative entropy of the Bernoulli law with parameter `a` with respect to
the Bernoulli law with parameter `b`. Pinsker's inequality gives the lower bound `2 (a - b)²`. The
bounds of this file are better for `b` near `0` or `1`. They give the tail bounds of Okamoto for the
binomial law.

## Main results

* `TauCeti.sq_sqrt_sub_sqrt_le_klBin`: `(√a - √b)² ≤ klBin a b`.
* `TauCeti.two_mul_sq_sqrt_sub_sqrt_le_klBin`: `2 (√a - √b)² ≤ klBin a b` for `b ≤ a`.
* `TauCeti.sq_sub_div_le_klBin`, `TauCeti.sq_sub_div_le_klBin_of_le`:
  `(a - b)² / (2 b (1 - b)) ≤ klBin a b` for `1 / 2 ≤ b ≤ a` and for `a ≤ b ≤ 1 / 2`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 2.12 and 2.13.
* M. Okamoto, *Some inequalities relating to the partial sum of binomial probabilities*, Annals of
  the Institute of Statistical Mathematics 10 (1958), 29-35.
-/

public section

open Filter Real Set
open scoped Topology

namespace TauCeti

variable {a b : ℝ}

/-- The tangent line bound `x - y ≤ x log (x / y)`. -/
private theorem sub_le_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy.le
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hx hy)) hx.le)
  field_simp

/-- The ratio `x` of `√b` and `√a`, and the logarithm of `a / b` in terms of `x`. -/
private theorem exists_sqrt_eq_mul_sqrt (ha : 0 < a) (hb : 0 < b) :
    ∃ x, 0 < x ∧ √b = x * √a ∧ b = x ^ 2 * a ∧ log (a / b) = -(2 * log x) := by
  have hsa : 0 < √a := sqrt_pos.2 ha
  have hx : 0 < √b / √a := div_pos (sqrt_pos.2 hb) hsa
  have h : b = (√b / √a) ^ 2 * a := by
    rw [div_pow, sq_sqrt ha.le, sq_sqrt hb.le, div_mul_cancel₀ _ ha.ne']
  refine ⟨√b / √a, hx, (div_mul_cancel₀ _ hsa.ne').symm, h, ?_⟩
  rw [← inv_div, log_inv, show b / a = (√b / √a) ^ 2 by rw [div_pow, sq_sqrt ha.le, sq_sqrt hb.le],
    log_pow]
  norm_num

/-- **The binary relative entropy and square roots**: `(√a - √b)² ≤ klBin a b`. -/
theorem sq_sqrt_sub_sqrt_le_klBin (ha : a ∈ Icc 0 1) (hb : b ∈ Ioo 0 1) :
    (√a - √b) ^ 2 ≤ klBin a b := by
  have h1 := sub_le_mul_log_div (sub_nonneg.2 ha.2) (sub_pos.2 hb.2)
  rw [klBin_def]
  rcases ha.1.eq_or_lt with rfl | ha0
  · simp only [sqrt_zero, zero_sub, neg_sq, sq_sqrt hb.1.le]
    linarith
  obtain ⟨x, hx, hs, hbx, hl⟩ := exists_sqrt_eq_mul_sqrt ha0 hb.1
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) ha0.le
  have h3 : (√a - √b) ^ 2 = a * (1 - x) ^ 2 := by
    linear_combination (√a - √b + √a * (1 - x)) * (-hs) + (1 - x) ^ 2 * sq_sqrt ha0.le
  rw [h3, hl]
  linarith

/-- **The binary relative entropy and square roots, upper tail**: `2 (√a - √b)² ≤ klBin a b` if
`b ≤ a`. -/
theorem two_mul_sq_sqrt_sub_sqrt_le_klBin (hb : b ∈ Ioo 0 1) (hba : b ≤ a) (ha : a ≤ 1) :
    2 * (√a - √b) ^ 2 ≤ klBin a b := by
  have h1 := sub_le_mul_log_div (sub_nonneg.2 ha) (sub_pos.2 hb.2)
  have ha0 : 0 < a := hb.1.trans_le hba
  obtain ⟨x, hx, hs, hbx, hl⟩ := exists_sqrt_eq_mul_sqrt ha0 hb.1
  have hx1 : x ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.2 h) ha0, mul_pos (mul_pos (sub_pos.2 h) ha0) hx]
  have h2 := neg_log_one_sub_sub_sum_Icc_nonneg (sub_nonneg.2 hx1) (sub_lt_self 1 hx) 2
  simp only [Finset.sum_Icc_succ_top (Nat.le_add_left 1 1), Finset.Icc_self, Finset.sum_singleton,
    sub_sub_cancel] at h2
  norm_num at h2
  have h3 : (√a - √b) ^ 2 = a * (1 - x) ^ 2 := by
    linear_combination (√a - √b + √a * (1 - x)) * (-hs) + (1 - x) ^ 2 * sq_sqrt ha0.le
  have h4 := mul_le_mul_of_nonneg_left h2 ha0.le
  rw [klBin_def, h3, hl]
  linarith

/-- The derivative of the binary relative entropy in the first variable. -/
theorem hasDerivAt_klBin (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ klBin x b) (log (a / b) + log ((1 - b) / (1 - a))) a := by
  have ha1 := sub_pos.2 ha.2
  have hb1 := sub_pos.2 hb.2
  have h1 := (hasDerivAt_id a).mul (((hasDerivAt_id a).div_const b).log (div_pos ha.1 hb.1).ne')
  have h2 := ((hasDerivAt_id a).const_sub 1).mul
    ((((hasDerivAt_id a).const_sub 1).div_const (1 - b)).log (div_pos ha1 hb1).ne')
  refine ((h1.add h2).congr_of_eventuallyEq (.of_forall fun x ↦ klBin_def x b)).congr_deriv ?_
  have := ha.1.ne'
  have := hb.1.ne'
  have := ha1.ne'
  have := hb1.ne'
  rw [← inv_div (1 - a), log_inv]
  simp only [id]
  field_simp
  ring

/-- The binary relative entropy is continuous in the first variable. -/
theorem continuous_klBin_left (b : ℝ) : Continuous fun a ↦ klBin a b := by
  have h (c : ℝ) : Continuous fun x ↦ x * log (x / c) := by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using continuous_const
    refine ((continuous_mul_log.comp (continuous_id.div_const c)).const_mul c).congr fun x ↦ ?_
    simp only [Function.comp_apply, id]
    rw [← mul_assoc, mul_div_cancel₀ _ hc]
  simp only [klBin_def]
  exact (h b).add ((h (1 - b)).comp (continuous_const.sub continuous_id))

/-- **The binary relative entropy and the variance**: `(a - b)² / (2 b (1 - b)) ≤ klBin a b` if
`1 / 2 ≤ b ≤ a`. The derivatives of both sides in `a` are compared by the bound
`2 (x - 1) / (x + 1) ≤ log x`. -/
theorem sq_sub_div_le_klBin (hb : 1 / 2 ≤ b) (hb1 : b < 1) (hba : b ≤ a) (ha : a ≤ 1) :
    (a - b) ^ 2 / (2 * (b * (1 - b))) ≤ klBin a b := by
  have hb0 : 0 < b := one_half_pos.trans_le hb
  have hbb : 0 < b * (1 - b) := mul_pos hb0 (sub_pos.2 hb1)
  have hd (x : ℝ) : HasDerivAt (fun x ↦ (x - b) ^ 2 / (2 * (b * (1 - b))))
      ((x - b) / (b * (1 - b))) x := by
    refine ((((hasDerivAt_id x).sub_const b).pow 2).div_const _).congr_deriv ?_
    simp only [id]
    field_simp
    norm_num
    ring
  have hm : MonotoneOn (fun x ↦ klBin x b - (x - b) ^ 2 / (2 * (b * (1 - b)))) (Icc b 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b 1)
      ((continuous_klBin_left b).sub (by fun_prop)).continuousOn
      (f' := fun x ↦ log (x / b) + log ((1 - b) / (1 - x)) - (x - b) / (b * (1 - b)))
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    all_goals
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hb0.trans hx.1
    · exact ((hasDerivAt_klBin ⟨hx0, hx.2⟩ ⟨hb0, hb1⟩).sub (hd x)).hasDerivWithinAt
    have hx1 : 0 < 1 - x := sub_pos.2 hx.2
    have h1 := two_mul_sub_one_div_add_one_le_log ((one_le_div hb0).2 hx.1.le)
    have h2 := two_mul_sub_one_div_add_one_le_log
      ((one_le_div hx1).2 (sub_le_sub_left hx.1.le 1))
    have h3 : 2 * (x / b - 1) / (x / b + 1) + 2 * ((1 - b) / (1 - x) - 1) /
        ((1 - b) / (1 - x) + 1) = 4 * (x - b) / ((x + b) * (2 - x - b)) := by
      have : x + b ≠ 0 := by positivity
      have h4 : 2 - x - b ≠ 0 := by linarith
      have h5 : 1 - b + (1 - x) ≠ 0 := by linarith
      field_simp
      ring
    have h4 : (x - b) / (b * (1 - b)) ≤ 4 * (x - b) / ((x + b) * (2 - x - b)) := by
      rw [div_le_div_iff₀ hbb (mul_pos (by linarith) (by linarith))]
      have := sub_pos.2 hx.1
      nlinarith [mul_nonneg this.le (mul_nonneg this.le (by linarith : 0 ≤ x + 3 * b - 2))]
    linarith
  have h := hm ⟨le_rfl, hb1.le⟩ ⟨hba, ha⟩ hba
  simp only [klBin_self, sub_self] at h
  linarith [show (0 : ℝ) ^ 2 / (2 * (b * (1 - b))) = 0 by simp]

/-- **The binary relative entropy and the variance**: `(a - b)² / (2 b (1 - b)) ≤ klBin a b` if
`a ≤ b ≤ 1 / 2`. -/
theorem sq_sub_div_le_klBin_of_le (hb0 : 0 < b) (hb : b ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    (a - b) ^ 2 / (2 * (b * (1 - b))) ≤ klBin a b := by
  have h := sq_sub_div_le_klBin (a := 1 - a) (b := 1 - b) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [klBin_one_sub_one_sub] at h
  convert h using 2 <;> ring

end TauCeti
