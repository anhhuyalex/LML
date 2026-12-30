/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.OneSubInvRpow
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Moment bounds from a recursion with a constant

Let `Y` be a nonnegative function on a probability space with
`∫⁻ Y ^ j ≤ (∫⁻ Y ^ (j - 1)) ^ (j / (j - 1)) + (j - 1) * c * ∫⁻ Y ^ (j - 2)` for the integers
`j ≥ 3`, and `∫⁻ Y ^ 2 ≤ c`. Then the norm of `Y` in `L ^ n` is at most `√(K * n * c)` with
`K = 1 / (e - √e) < 0.935`. For large `n` the constant `K` is the smallest one for which the
induction works. The bound of `RecursiveBound.lean` holds for real exponents, with a larger
constant.

## Main results

* `Real.rpow_mul_one_add_mul_rpow_le_one`: the elementary inequality behind the constant.
* `MeasureTheory.lintegral_rpow_le_of_moment_recursion`: the bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), proof of Theorem 15.4 and Exercise 15.1.
-/

public section

open scoped ENNReal

/-- Exercise 15.1 of Boucheron, Lugosi and Massart, for all real `q ≥ 4`. The left side tends to `1`
for `q → ∞`. -/
theorem Real.rpow_mul_one_add_mul_rpow_le_one {q : ℝ} (hq : 4 ≤ q) :
    ((q - 1) / q) ^ (q / 2) * (1 + (Real.exp 1 - Real.exp (1 / 2)) *
      ((q - 2) / (q - 1)) ^ (q / 2 - 1)) ≤ 1 := by
  have h1 : ((q - 1) / q) ^ (q / 2) ≤ Real.exp (-(1 / 2) - 1 / (4 * q)) := by
    rw [show (q - 1) / q = 1 - 1 / q by field_simp]
    refine (Real.one_sub_rpow_le_exp (by positivity) ((div_lt_one (by linarith)).2 (by linarith))
      (by linarith)).trans_eq (congrArg _ ?_)
    field_simp
    ring
  have hq1 : 0 < q - 1 := by linarith
  have h2 : ((q - 2) / (q - 1)) ^ (q / 2 - 1) ≤ Real.exp (-(1 / 2) + q / (4 * (q - 1) ^ 2)) := by
    rw [show (q - 2) / (q - 1) = 1 - 1 / (q - 1) by field_simp; ring]
    refine (Real.one_sub_rpow_le_exp (by positivity) ((div_lt_one hq1).2 (by linarith))
      (by linarith)).trans_eq (congrArg _ ?_)
    field_simp
    ring
  set δ := q / (4 * (q - 1) ^ 2) with hδ
  set ε := 1 / (4 * q) with hε
  set b := Real.exp (1 / 2) with hb
  have hb1 : 1 ≤ b := Real.one_le_exp (by norm_num)
  have hee : Real.exp 1 = b * b := by rw [hb, ← Real.exp_add]; norm_num
  have hb2 : b ≤ 1.65 := by
    have := Real.exp_one_lt_d9
    nlinarith
  have hinv : Real.exp (-(1 / 2)) * b = 1 := by rw [hb, ← Real.exp_add]; norm_num
  have hε0 : 0 < ε := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hδε : δ ≤ 16 / 9 * ε := by
    rw [hδ, hε, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hε1 : ε ≤ 1 / 16 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδe : Real.exp δ ≤ 1 + 9 / 8 * δ := by
    have := Real.exp_bound_div_one_sub_of_interval hδ0 (by linarith : δ < 1)
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc _ ≤ Real.exp (-(1 / 2) - ε) * (1 + (Real.exp 1 - b) * Real.exp (-(1 / 2) + δ)) := by
        have h0 : 0 ≤ Real.exp 1 - b := by rw [hee]; nlinarith
        have h3 : 0 ≤ ((q - 2) / (q - 1)) ^ (q / 2 - 1) :=
          Real.rpow_nonneg (div_nonneg (by linarith) hq1.le) _
        gcongr
    _ = Real.exp (-(1 / 2) - ε) * (1 + (b - 1) * Real.exp δ) := by
        rw [Real.exp_add, hee]
        linear_combination Real.exp (-(1 / 2) - ε) * (b - 1) * Real.exp δ * hinv
    _ ≤ Real.exp (-(1 / 2) - ε) * (b * (1 + ε)) := by
        gcongr
        nlinarith
    _ ≤ Real.exp (-(1 / 2) - ε) * (b * Real.exp ε) := by
        gcongr
        linarith [Real.add_one_le_exp ε]
    _ = 1 := by rw [hb, ← Real.exp_add, ← Real.exp_add]; norm_num

/-- The step of the induction in Theorem 15.4 of Boucheron, Lugosi and Massart. -/
private theorem rpow_add_mul_rpow_le {c q : ℝ} (hc : 0 ≤ c) (hq : 4 ≤ q) :
    ((q - 1) * c / (Real.exp 1 - Real.exp (1 / 2))) ^ (q / 2) +
      (q - 1) * c * ((q - 2) * c / (Real.exp 1 - Real.exp (1 / 2))) ^ (q / 2 - 1) ≤
        (q * c / (Real.exp 1 - Real.exp (1 / 2))) ^ (q / 2) := by
  set k := Real.exp 1 - Real.exp (1 / 2) with hk
  have hk0 : 0 < k := sub_pos.2 (Real.exp_lt_exp.2 (by norm_num))
  have hq1 : 0 < q - 1 := by linarith
  have hA : 0 ≤ q * c / k := by positivity
  have e1 : (q - 1) * c / k = (q - 1) / q * (q * c / k) := by field_simp
  have e2 : (q - 2) * c / k = (q - 2) / (q - 1) * ((q - 1) * c / k) := by field_simp
  have hB : 0 ≤ (q - 1) * c / k := by positivity
  have e3 : ((q - 1) * c / k) ^ (q / 2) =
      (q - 1) * c / k * ((q - 1) * c / k) ^ (q / 2 - 1) := by
    nth_rw 1 [show q / 2 = 1 + (q / 2 - 1) by ring]
    rw [Real.rpow_add_of_nonneg hB zero_le_one (by linarith), Real.rpow_one]
  calc _ = ((q - 1) * c / k) ^ (q / 2) * (1 + k * ((q - 2) / (q - 1)) ^ (q / 2 - 1)) := by
        rw [e2, Real.mul_rpow (div_nonneg (by linarith) hq1.le) hB, e3]
        field_simp
    _ = (q * c / k) ^ (q / 2) * (((q - 1) / q) ^ (q / 2) *
          (1 + k * ((q - 2) / (q - 1)) ^ (q / 2 - 1))) := by
        rw [e1, Real.mul_rpow (by positivity) hA]
        ring
    _ ≤ (q * c / k) ^ (q / 2) :=
        mul_le_of_le_one_right (Real.rpow_nonneg hA _) (Real.rpow_mul_one_add_mul_rpow_le_one hq)

/-- The first steps of the induction in Theorem 15.4 of Boucheron, Lugosi and Massart. -/
private theorem const_bounds : 0 < Real.exp 1 - Real.exp (1 / 2) ∧
    Real.exp 1 - Real.exp (1 / 2) ≤ 1.2 := by
  have h1 : 1 + 1 / 2 + 1 / 8 ≤ Real.exp (1 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  exact ⟨sub_pos.2 (Real.exp_lt_exp.2 (by norm_num)), by linarith [Real.exp_one_lt_d9]⟩

namespace MeasureTheory

/-- The step from the moments of orders `1` and `2` to the moment of order `3`. -/
private theorem rpow_three_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) {c : ℝ} (hc : 0 ≤ c)
    (h2 : ∫⁻ x, Y x ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal c) :
    (∫⁻ x, Y x ^ (((3 : ℕ) : ℝ) - 1) ∂P) ^ (((3 : ℕ) : ℝ) / ((3 : ℕ) - 1)) +
      ENNReal.ofReal ((((3 : ℕ) : ℝ) - 1) * c) * ∫⁻ x, Y x ^ (((3 : ℕ) : ℝ) - 2) ∂P ≤
        ENNReal.ofReal
          ((((3 : ℕ) : ℝ) * c / (Real.exp 1 - Real.exp (1 / 2))) ^ (((3 : ℕ) : ℝ) / 2)) := by
  obtain ⟨hk0, hk1⟩ := const_bounds
  have hx : 0 ≤ √c := Real.sqrt_nonneg c
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc
  have hhalf : ENNReal.ofReal c ^ (1 / 2 : ℝ) = ENNReal.ofReal √c := by
    rw [ENNReal.ofReal_rpow_of_nonneg hc (by norm_num), Real.sqrt_eq_rpow]
  have h1 : ∫⁻ x, Y x ∂P ≤ ENNReal.ofReal √c := by
    rw [← hhalf, one_div, ENNReal.le_rpow_inv_iff two_pos]
    exact (rpow_lintegral_le_lintegral_rpow hY one_le_two).trans h2
  have h3 : (∫⁻ x, Y x ^ (2 : ℝ) ∂P) ^ (3 / 2 : ℝ) ≤ ENNReal.ofReal (√c ^ 3) := by
    refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq ?_
    have e : (3 / 2 : ℝ) = 1 / 2 * (3 : ℕ) := by norm_num
    rw [e, ENNReal.rpow_mul, hhalf, ENNReal.rpow_natCast]
    exact (ENNReal.ofReal_pow hx 3).symm
  have hy : 1.5 * √c ≤ √(3 * c / (Real.exp 1 - Real.exp (1 / 2))) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hsq, le_div_iff₀ hk0]
    nlinarith
  have hy3 : (1.5 * √c) ^ 3 ≤ √(3 * c / (Real.exp 1 - Real.exp (1 / 2))) ^ 3 := by gcongr
  norm_num only [Nat.cast_ofNat, ENNReal.rpow_one]
  rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_ofNat]
  calc _ ≤ ENNReal.ofReal (√c ^ 3) + ENNReal.ofReal (2 * c) * ENNReal.ofReal √c := by gcongr
    _ = ENNReal.ofReal (3 * √c ^ 3) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        linear_combination -2 * √c * hsq
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg hx 3])

/-- **Solution of a moment recursion with a constant:** if `∫⁻ Y ^ 2 ≤ c` and
`∫⁻ Y ^ j ≤ (∫⁻ Y ^ (j - 1)) ^ (j / (j - 1)) + (j - 1) * c * ∫⁻ Y ^ (j - 2)` for all integers
`3 ≤ j ≤ n`, then `∫⁻ Y ^ n ≤ (n * c / (e - √e)) ^ (n / 2)`. -/
theorem lintegral_rpow_le_of_moment_recursion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) {c : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (hn : 2 ≤ n) (h2 : ∫⁻ x, Y x ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal c)
    (h : ∀ j : ℕ, 3 ≤ j → j ≤ n →
      ∫⁻ x, Y x ^ (j : ℝ) ∂P ≤ (∫⁻ x, Y x ^ ((j : ℝ) - 1) ∂P) ^ ((j : ℝ) / (j - 1)) +
        ENNReal.ofReal ((j - 1) * c) * ∫⁻ x, Y x ^ ((j : ℝ) - 2) ∂P) :
    ∫⁻ x, Y x ^ (n : ℝ) ∂P ≤
      ENNReal.ofReal ((n * c / (Real.exp 1 - Real.exp (1 / 2))) ^ ((n : ℝ) / 2)) := by
  obtain ⟨hk0, hk1⟩ := const_bounds
  have hroot {r s b : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (hs : 0 ≤ s)
      (hA : ∫⁻ x, Y x ^ r ∂P ≤ ENNReal.ofReal (b ^ (r / 2))) :
      (∫⁻ x, Y x ^ r ∂P) ^ (s / r) ≤ ENNReal.ofReal (b ^ (s / 2)) := by
    refine (ENNReal.rpow_le_rpow hA (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hb]
    congr 2
    field_simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · refine (by simpa using h2 : _ ≤ ENNReal.ofReal c).trans (ENNReal.ofReal_le_ofReal ?_)
      norm_num
      rw [le_div_iff₀ hk0]
      nlinarith
    · exact (h 3 le_rfl le_rfl).trans (rpow_three_step hY hc h2)
    · have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      have i1 := ih (n - 1) (by omega) (by omega) fun j h3 hj => h j h3 (by omega)
      have i2 := ih (n - 2) (by omega) (by omega) fun j h3 hj => h j h3 (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at i1
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat, sub_div, div_self two_ne_zero] at i2
      refine (h n (by omega) le_rfl).trans ?_
      calc _ ≤ ENNReal.ofReal
              (((n - 1) * c / (Real.exp 1 - Real.exp (1 / 2))) ^ ((n : ℝ) / 2)) +
            ENNReal.ofReal ((n - 1) * c) * ENNReal.ofReal
              (((n - 2) * c / (Real.exp 1 - Real.exp (1 / 2))) ^ ((n : ℝ) / 2 - 1)) := by
            gcongr
            exact hroot (div_nonneg (mul_nonneg (by linarith) hc) hk0.le) (by linarith)
              (by linarith) i1
        _ ≤ _ := by
            have h0 : 0 ≤ ((n - 2) * c / (Real.exp 1 - Real.exp (1 / 2))) ^ ((n : ℝ) / 2 - 1) :=
              Real.rpow_nonneg (div_nonneg (mul_nonneg (by linarith) hc) hk0.le) _
            have h1 : 0 ≤ (n - 1) * c := mul_nonneg (by linarith) hc
            rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add
              (Real.rpow_nonneg (div_nonneg h1 hk0.le) _) (mul_nonneg h1 h0)]
            exact ENNReal.ofReal_le_ofReal (rpow_add_mul_rpow_le hc hn')

end MeasureTheory
