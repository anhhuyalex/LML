/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The behaviour of the Curie--Weiss equations near the critical point

Krzakala--Zdeborová, Appendix 1.B: the Landau expansion of the potential
`φ (m) = β m² / 2 + binEntropy ((1 + m) / 2)` around `m = 0`, the expansion of the update map
`x ↦ tanh (β x)`, and the slowing down of the iteration as `β` approaches `1`.

## Main results

* `Real.abs_binEntropy_half_add_sub_le`: `|binEntropy ((1 + m) / 2) - (log 2 - m² / 2)| ≤ 3 m⁴`.
* `Real.abs_tanh_sub_self_le`: `|tanh x - x| ≤ |x|³ / 3`.
* `Real.sq_sub_two_thirds_mul_pow_four_le_tanh_sq`: `x² - 2 x⁴ / 3 ≤ tanh² x`.
* `Real.iterate_tanh_mul_le_pow_mul`: `t` iterations from `x ≥ 0` reach at most `βᵗ x`.
* `Real.log_div_div_log_le_of_le_iterate_tanh_mul`: hence reaching a level `δ` needs at least
  `log (δ / x) / log β` iterations, which diverges as `β → 1⁺`.

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Appendix 1.B.
-/

@[expose] public section

namespace Real

/-- **Landau expansion of the entropy** at zero magnetization. -/
theorem abs_binEntropy_half_add_sub_le {m : ℝ} (hm : |m| ≤ 1 / 2) :
    |binEntropy ((1 + m) / 2) - (log 2 - m ^ 2 / 2)| ≤ 3 * m ^ 4 := by
  have h1 : (0 : ℝ) < 1 + m := by linarith [(abs_le.1 hm).1]
  have h2 : (0 : ℝ) < 1 - m := by linarith [(abs_le.1 hm).2]
  have e : binEntropy ((1 + m) / 2) =
      log 2 - ((1 + m) * log (1 + m) + (1 - m) * log (1 - m)) / 2 := by
    have h3 : (1 - (1 + m) / 2) = (1 - m) / 2 := by ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h3, negMulLog, negMulLog,
      log_div h1.ne' two_ne_zero, log_div h2.ne' two_ne_zero]
    ring
  -- the logarithms to third order
  have hb (x : ℝ) (hx : |x| ≤ 1 / 2) : |x + x ^ 2 / 2 + x ^ 3 / 3 + log (1 - x)| ≤ 2 * x ^ 4 := by
    have h := abs_log_sub_add_sum_range_le (hx.trans_lt (by norm_num)) 3
    norm_num [Finset.sum_range_succ] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith), show x ^ 4 = |x| ^ 4 by rw [← abs_pow]; exact
      (abs_of_nonneg (by positivity)).symm]
    have h4 : 0 ≤ |x| ^ 4 := by positivity
    linear_combination (2 * |x| ^ 4) * hx
  have ha := abs_le.1 (hb m hm)
  have hc := abs_le.1 (hb (-m) (by rwa [abs_neg]))
  rw [neg_sq, Even.neg_pow (by decide : Even 4), sub_neg_eq_add] at hc
  have h4 : 0 ≤ m ^ 4 := by positivity
  have hA := mul_le_mul_of_nonneg_left ha.1 h2.le
  have hB := mul_le_mul_of_nonneg_left ha.2 h2.le
  have hC := mul_le_mul_of_nonneg_left hc.1 h1.le
  have hD := mul_le_mul_of_nonneg_left hc.2 h1.le
  rw [e, abs_le]
  constructor
  · linear_combination hB / 2 + hD / 2 + (2 / 3) * h4
  · linear_combination hA / 2 + hC / 2 + (4 / 3) * h4

/-- `tanh x = x + O (x³)`. -/
theorem abs_tanh_sub_self_le (x : ℝ) : |tanh x - x| ≤ |x| ^ 3 / 3 := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    rwa [tanh_neg, neg_sub_neg, abs_sub_comm, abs_neg] at h
  have hmono : Monotone fun y : ℝ => y ^ 3 / 3 - (y - tanh y) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun y => y ^ 2 - tanh y ^ 2) (fun y => ?_)
      fun y => sub_nonneg.2 (sq_le_sq.2 (abs_tanh_le_abs y))
    have h := ((hasDerivAt_pow 3 y).div_const 3).sub ((hasDerivAt_id y).sub (hasDerivAt_tanh y))
    refine h.congr_deriv ?_
    have hc := (cosh_pos y).ne'
    rw [tanh_eq_sinh_div_cosh, div_pow, sinh_sq]
    field_simp
    ring
  have h0 := hmono hx
  have h1 : tanh x ≤ x := by
    simpa only [abs_of_nonneg hx] using (le_abs_self _).trans (abs_tanh_le_abs x)
  simp at h0
  rw [abs_of_nonpos (by linarith), abs_of_nonneg hx]
  linarith

/-- A lower bound of `tanh²` with the correct second-order term. -/
theorem sq_sub_two_thirds_mul_pow_four_le_tanh_sq (x : ℝ) :
    x ^ 2 - 2 / 3 * x ^ 4 ≤ tanh x ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (abs_tanh_sub_self_le x) (abs_nonneg x)
  rw [← abs_mul, show |x| * (|x| ^ 3 / 3) = (|x| ^ 2) ^ 2 / 3 by ring, sq_abs] at h
  linear_combination 2 * neg_le_of_abs_le h + sq_nonneg (tanh x - x)

/-- Iterating `x ↦ tanh (β x)` from `x ≥ 0` grows at most geometrically with ratio `β`. -/
theorem iterate_tanh_mul_le_pow_mul {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) (t : ℕ) :
    0 ≤ (fun y => tanh (β * y))^[t] x ∧ (fun y => tanh (β * y))^[t] x ≤ β ^ t * x := by
  have h0 (n : ℕ) : 0 ≤ (fun y => tanh (β * y))^[n] x := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply', tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.2 (mul_nonneg hβ ih)) (cosh_pos _).le
  refine ⟨h0 t, le_geom (u := fun n => (fun y => tanh (β * y))^[n] x) hβ t fun k _ => ?_⟩
  rw [Function.iterate_succ_apply']
  refine (le_abs_self _).trans ((abs_tanh_le_abs _).trans_eq ?_)
  exact abs_of_nonneg (mul_nonneg hβ (h0 k))

/-- **Critical slowing down.** For `β > 1`, the iteration `x ↦ tanh (β x)` started at `x > 0`
needs at least `log (δ / x) / log β` steps to reach `δ`. -/
theorem log_div_div_log_le_of_le_iterate_tanh_mul {β x δ : ℝ} (hβ : 1 < β) (hx : 0 < x)
    (hδ : 0 < δ) {t : ℕ} (h : δ ≤ (fun y => tanh (β * y))^[t] x) :
    log (δ / x) / log β ≤ t := by
  have h1 := h.trans (iterate_tanh_mul_le_pow_mul (zero_le_one.trans hβ.le) hx.le t).2
  rw [div_le_iff₀ (log_pos hβ), ← log_pow]
  exact log_le_log (div_pos hδ hx) ((div_le_iff₀ hx).2 h1)

end Real
