/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A function bounded by the square of its value at half the argument

Let `g 0 = 1` and `g' 0 = 0`. If `(1 - a y²) g y ≤ g (y / 2)²` for all `y` between `0` and `x`, then
`g x ≤ (1 - a x²)⁻²`. Exponential moments satisfy such an inequality if the variance of exponentials
is bounded.

The function `h y = (1 - a y²)² g y` satisfies `h y ≤ h (y / 2)²`, as `(1 - u / 4)⁴ ≥ 1 - u`. So
`h x ≤ h (x / 2ⁿ) ^ 2ⁿ` for every `n`, and the right side has a limit at most `1`.

## Main results

* `Real.le_one_of_le_sq_succ`: the iteration for a sequence with `u n ≤ u (n + 1)²`.
* `Real.le_inv_sq_of_one_sub_mul_le_sq_half`

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 3.19. The proof there takes logarithms and sums a series.
-/

public section

open Asymptotics Filter Set
open scoped Topology

/-- If `0 ≤ u n ≤ u (n + 1)²` for all `n`, and `u n` is at most `1 + o(2⁻ⁿ)`, then `u 0 ≤ 1`. -/
theorem Real.le_one_of_le_sq_succ {u v : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (hu : ∀ n, u n ≤ u (n + 1) ^ 2) (huv : ∀ n, u n ≤ v n)
    (hv : Tendsto (fun n ↦ 2 ^ n * (v n - 1)) atTop (𝓝 0)) : u 0 ≤ 1 := by
  have hiter (n : ℕ) : u 0 ≤ u n ^ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ((pow_le_pow_left₀ (h0 n) (hu n) _).trans_eq ?_)
      rw [← pow_mul, pow_succ']
  have hexp (n : ℕ) : u 0 ≤ Real.exp (2 ^ n * (v n - 1)) := by
    have h1 : u n ≤ Real.exp (v n - 1) := by linarith [huv n, Real.add_one_le_exp (v n - 1)]
    refine (hiter n).trans ((pow_le_pow_left₀ (h0 n) h1 _).trans_eq ?_)
    rw [← Real.exp_natCast_mul]
    push_cast
    rfl
  have hlim := (Real.continuous_exp.tendsto 0).comp hv
  rw [Real.exp_zero] at hlim
  exact ge_of_tendsto' hlim hexp

/-- If `(1 - a y²) g y ≤ g (y / 2)²` between `0` and `x`, where `a x² < 1`, and `g y = 1 + o(y)` at
`0`, then `g x ≤ (1 - a x²)⁻²`. The number `x` may be negative. -/
theorem Real.le_inv_sq_of_one_sub_mul_le_sq_half {g : ℝ → ℝ} {a x : ℝ} (ha : 0 ≤ a)
    (hx : a * x ^ 2 < 1) (h0 : ∀ y ∈ uIcc 0 x, 0 ≤ g y)
    (hg : ∀ y ∈ uIcc 0 x, (1 - a * y ^ 2) * g y ≤ g (y / 2) ^ 2)
    (hlim : (fun y ↦ g y - 1) =o[𝓝[uIcc 0 x] 0] fun y ↦ y) :
    g x ≤ ((1 - a * x ^ 2) ^ 2)⁻¹ := by
  let h (y : ℝ) : ℝ := (1 - a * y ^ 2) ^ 2 * g y
  have hmem (n : ℕ) : x / 2 ^ n ∈ uIcc 0 x := by
    have h1 : (2 ^ n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have h2 : (0 : ℝ) ≤ (2 ^ n)⁻¹ := by positivity
    rw [div_eq_mul_inv]
    rcases le_total 0 x with hx0 | hx0
    · rw [uIcc_of_le hx0]
      exact ⟨mul_nonneg hx0 h2, mul_le_of_le_one_right hx0 h1⟩
    · rw [uIcc_of_ge hx0]
      exact ⟨le_mul_of_le_one_right hx0 h1, mul_nonpos_of_nonpos_of_nonneg hx0 h2⟩
  have hu (n : ℕ) : a * (x / 2 ^ n) ^ 2 < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ ha) hx
    rw [div_pow]
    exact div_le_self (sq_nonneg x) (one_le_pow₀ (one_le_pow₀ one_le_two))
  have hh0 (n : ℕ) : 0 ≤ h (x / 2 ^ n) := mul_nonneg (sq_nonneg _) (h0 _ (hmem n))
  -- One halving step.
  have hstep (n : ℕ) : h (x / 2 ^ n) ≤ h (x / 2 ^ (n + 1)) ^ 2 := by
    have hhalf : x / 2 ^ (n + 1) = x / 2 ^ n / 2 := by rw [pow_succ, div_mul_eq_div_div]
    have hy := hg _ (hmem n)
    have hv := hu n
    rw [hhalf]
    generalize x / 2 ^ n = y at hy hv ⊢
    have hb := one_add_mul_le_pow (a := -(a * y ^ 2 / 4)) (by linarith) 4
    have hu1 : 1 - a * y ^ 2 ≤ (1 - a * (y / 2) ^ 2) ^ 4 := by
      convert hb using 1 <;> push_cast <;> ring
    calc h y = (1 - a * y ^ 2) * ((1 - a * y ^ 2) * g y) := by simp only [h]; ring
      _ ≤ (1 - a * y ^ 2) * g (y / 2) ^ 2 := by
        gcongr
      _ ≤ (1 - a * (y / 2) ^ 2) ^ 4 * g (y / 2) ^ 2 := by gcongr
      _ = h (y / 2) ^ 2 := by simp only [h]; ring
  have hto : Tendsto (fun n : ℕ ↦ x / 2 ^ n) atTop (𝓝[uIcc 0 x] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two), Eventually.of_forall hmem⟩
  have hsmall : Tendsto (fun n : ℕ ↦ 2 ^ n * (g (x / 2 ^ n) - 1)) atTop (𝓝 0) := by
    have h1 := (isBigO_refl (fun n : ℕ ↦ (2 ^ n : ℝ)) atTop).mul_isLittleO (hlim.comp_tendsto hto)
    have h2 (n : ℕ) : (2 ^ n : ℝ) * (x / 2 ^ n) = x := mul_div_cancel₀ x (by positivity)
    simp only [Function.comp_apply, h2] at h1
    exact (isLittleO_one_iff ℝ).1 (h1.trans_isBigO (isBigO_const_const x one_ne_zero _))
  have hle := Real.le_one_of_le_sq_succ (u := fun n ↦ h (x / 2 ^ n)) hh0 hstep (fun n ↦
    mul_le_of_le_one_left (h0 _ (hmem n))
      (pow_le_one₀ (by linarith [hu n]) (sub_le_self _ (by positivity)))) hsmall
  simp only [pow_zero, div_one, h] at hle
  rwa [← one_div, le_div_iff₀' (pow_pos (sub_pos.2 hx) 2)]
