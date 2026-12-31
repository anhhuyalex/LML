/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two conditions in exponential inequalities with a random variance proxy

Both examples use one coin, that is, a product of independent coordinates with one factor.

The first example concerns `ProbabilityTheory.integrable_and_cgf_sqrt_pi_le_of_drop_le_mul`, the
upper tail of `√f` for `V⁺ ≤ W f`. At a point with `f = 0` the assumption `V⁺ ≤ W f` says nothing
about `W`. If `W` is very negative there, then the exponential moment of `W` is less than `1`, and
the conclusion fails. So `W ≥ 0` has to be assumed.

The second example concerns `ProbabilityTheory.integrable_and_mgf_neg_pi_le_of_drop_le_monotone`,
the lower tail for `V⁺ ≤ g (f)` and drops of size at most `1`. The bound with the constant
`(exp K - 1) / K` holds for the rates `t ≤ K`. It does not hold for all rates `t < 1 / K`.

## Main results

* `ProbabilityTheory.exists_lt_cgf_sqrt_of_drop_le_mul`: the first example.
* `ProbabilityTheory.exists_lt_cgf_neg_of_drop_le_monotone`: the second example.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 6.28 and 6.29.
-/

public section

open MeasureTheory Real Function
open scoped unitInterval

namespace ProbabilityTheory

/-- The integral over a product with one factor, for the law of a coin. -/
private theorem integral_pi_unit_coin (p : I) (φ : Bool → ℝ) :
    ∫ x, φ (x ()) ∂Measure.pi (fun _ : Unit ↦ Ber(true, false, p)) =
      p * φ true + (1 - p) * φ false := by
  refine ((measurePreserving_funUnique Ber(true, false, p) Unit).integral_comp' φ).trans ?_
  simp only [integral_bernoulliMeasure, smul_eq_mul]

/-- The mean squared drop of a function of one coin. -/
private theorem sum_lintegral_drop_coin (p : I) (φ : Bool → ℝ) (x : Unit → Bool) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max (φ (x ()) - φ (update x i y ())) 0 ^ 2) ∂Ber(true, false, p) =
      ENNReal.ofReal (p * max (φ (x ()) - φ true) 0 ^ 2 +
        (1 - p) * max (φ (x ()) - φ false) 0 ^ 2) := by
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, update_self]
  rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ fun y ↦ sq_nonneg _),
    integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]

/-- **The random factor has to be nonnegative.** For a fair coin there are functions `f ≥ 0` and `W`
such that the mean squared drop of `f` is at most `W f`, and
`log E exp (t √f) > t E √f + t² / (a - t²) log E exp (a W)` for `t = 1 / 2` and `a = 1`. So Theorem
6.29 of Boucheron, Lugosi and Massart needs `W ≥ 0`; here `λ = θ = 1 / 2`. -/
theorem exists_lt_cgf_sqrt_of_drop_le_mul :
    ∃ (p : I) (f W : (Unit → Bool) → ℝ), (∀ x, 0 ≤ f x) ∧
      (∀ x, ∑ i, ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂Ber(true, false, p) ≤
        ENNReal.ofReal (W x * f x)) ∧
      1 / 2 * ∫ x, √(f x) ∂Measure.pi (fun _ ↦ Ber(true, false, p)) +
          (1 / 2) ^ 2 / (1 - (1 / 2) ^ 2) * cgf W (Measure.pi fun _ ↦ Ber(true, false, p)) 1 <
        cgf (fun x ↦ √(f x)) (Measure.pi fun _ ↦ Ber(true, false, p)) (1 / 2) := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, fun x ↦ if x () then 1 else 0,
    fun x ↦ if x () then 1 / 2 else -4, fun x ↦ by dsimp only; split_ifs <;> norm_num,
    fun x ↦ ?_, ?_⟩
  · refine (sum_lintegral_drop_coin _ (fun b ↦ if b then 1 else 0) x).trans_le
      (ENNReal.ofReal_le_ofReal ?_)
    cases h : x () <;> norm_num [h]
  have h1 := integral_pi_unit_coin ⟨1 / 2, by norm_num, by norm_num⟩ fun b ↦ √(if b then 1 else 0)
  have h2 := integral_pi_unit_coin ⟨1 / 2, by norm_num, by norm_num⟩
    fun b ↦ exp (1 * if b then 1 / 2 else -4)
  have h3 := integral_pi_unit_coin ⟨1 / 2, by norm_num, by norm_num⟩
    fun b ↦ exp (1 / 2 * √(if b then 1 else 0))
  simp only [cgf, mgf]
  rw [h1, h2, h3]
  simp only [ite_true, Bool.false_eq_true, ite_false, sqrt_one, sqrt_zero, mul_zero, exp_zero,
    one_mul, mul_one, add_zero]
  -- The left-hand side is less than `1 / 4`, and the right-hand side is at least `1 / 4`.
  have he : exp (1 / 2) < 1.7 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [← exp_natCast_mul]
    norm_num
    linarith [exp_one_lt_d9]
  have he4 : exp (-4) < 0.2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_lt_exp (x := 4) (by norm_num)]
  have hneg : log (1 / 2 * exp (1 / 2) + (1 - 1 / 2) * exp (-4)) < 0 :=
    log_neg (by positivity) (by linarith)
  have hpos : 1 / 4 ≤ log (1 / 2 * exp (1 / 2) + (1 - 1 / 2)) := by
    rw [le_log_iff_exp_le (by positivity)]
    have h4 : exp (1 / 2) = exp (1 / 4) ^ 2 := by rw [← exp_natCast_mul]; norm_num
    rw [h4]
    nlinarith only [sq_nonneg (exp (1 / 4) - 1)]
  linarith

/-- **The range of the rates for the lower tail.** There are a function `f` of one coin and a
nondecreasing function `g` such that the mean squared drop of `f` is at most `g (f)` and the drops
are at most `1`, but `log E exp (-t f) > -t E f + (exp K - 1) / K * t² E g (f)` for `K = 1 / 20`
and `t = 10`. So the range `t < 1 / K` in Theorem 6.28 of Boucheron, Lugosi and Massart is too
large. -/
theorem exists_lt_cgf_neg_of_drop_le_monotone :
    ∃ (p : I) (f : (Unit → Bool) → ℝ) (g : ℝ → ℝ), Monotone g ∧ (∀ x y, |f x - f y| ≤ 1) ∧
      (∀ x, ∑ i, ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂Ber(true, false, p) ≤
        ENNReal.ofReal (g (f x))) ∧
      -10 * ∫ x, f x ∂Measure.pi (fun _ ↦ Ber(true, false, p)) + (exp (1 / 20) - 1) / (1 / 20) *
          10 ^ 2 * ∫ x, g (f x) ∂Measure.pi (fun _ ↦ Ber(true, false, p)) <
        cgf f (Measure.pi fun _ ↦ Ber(true, false, p)) (-10) := by
  refine ⟨⟨999 / 1000, by norm_num, by norm_num⟩, fun x ↦ if x () then 1 else 0,
    fun r ↦ 1 / 1000 * r, monotone_id.const_mul (by norm_num),
    fun x y ↦ by dsimp only; split_ifs <;> norm_num, fun x ↦ ?_, ?_⟩
  · refine (sum_lintegral_drop_coin _ (fun b ↦ if b then 1 else 0) x).trans_le
      (ENNReal.ofReal_le_ofReal ?_)
    cases h : x () <;> norm_num [h]
  have h1 := integral_pi_unit_coin ⟨999 / 1000, by norm_num, by norm_num⟩
    fun b ↦ if b then 1 else 0
  have h2 := integral_pi_unit_coin ⟨999 / 1000, by norm_num, by norm_num⟩
    fun b ↦ exp (-10 * if b then 1 else 0)
  simp only [cgf, mgf, integral_const_mul]
  rw [h1, h2]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_zero, exp_zero, mul_one, add_zero]
  -- The left-hand side is less than `-9`, and the right-hand side is at least `-9`.
  have he : exp (1 / 20) < 1.1 := by
    refine lt_of_pow_lt_pow_left₀ 20 (by norm_num) ?_
    rw [← exp_natCast_mul]
    norm_num
    linarith [exp_one_lt_d9]
  have he9 : exp (-9) ≤ 1 / 1000 := by
    have h : (2.7 : ℝ) ^ 9 ≤ exp 1 ^ 9 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 9
    rw [← exp_natCast_mul] at h
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num at h ⊢
    linarith
  have hlog : -9 ≤ log (999 / 1000 * exp (-10) + (1 - 999 / 1000)) := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_pos (-10)]
  linarith

end ProbabilityTheory
