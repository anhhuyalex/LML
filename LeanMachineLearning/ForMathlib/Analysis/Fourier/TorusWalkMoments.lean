/-
Copyright (c) 2027 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moments of trigonometric sums count closed walks

For a finite family of steps `f : α → ι → ℤ` the `n`-th moment over the unit cube of
`∑ a, exp (2 π i ⟨f a, θ⟩)` is the number of words `w : Fin n → α` with `∑ j, f (w j) = 0`, that
is, the number of closed walks of length `n`.

## Main results

* `integral_exp_two_pi_I_sum`: the orthogonality of the characters of the torus.
* `integral_sum_exp_pow`: the moments count closed words.
-/

public section

open MeasureTheory Complex Finset

variable {ι α : Type*} [Fintype ι] [Fintype α]

set_option quotPrecheck false in
/-- Lebesgue measure on the unit cube `(0, 1] ^ ι`. -/
local notation "μ□" =>
  Measure.pi fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1)

/-- The character of frequency `k` integrates to `1` if `k = 0` and to `0` otherwise. -/
private lemma integral_Ioc_exp_two_pi_I (k : ℤ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, exp (2 * Real.pi * I * k * x) = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · simp [hk]
  have hc : 2 * (Real.pi : ℂ) * I * k ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero, hk]
  rw [integral_exp_mul_complex hc]
  rw [ofReal_one, mul_one, ofReal_zero, mul_zero, exp_zero,
    show 2 * (Real.pi : ℂ) * I * k = k * (2 * Real.pi * I) by ring, exp_int_mul_two_pi_mul_I,
    sub_self, zero_div]

/-- **Orthogonality of the characters of the torus.** -/
theorem integral_exp_two_pi_I_sum [DecidableEq (ι → ℤ)] (k : ι → ℤ) :
    ∫ θ, exp (2 * Real.pi * I * ∑ i, (k i : ℂ) * θ i) ∂μ□ = if k = 0 then 1 else 0 := by
  have h (θ : ι → ℝ) : exp (2 * Real.pi * I * ∑ i, (k i : ℂ) * θ i) =
      ∏ i, exp (2 * Real.pi * I * k i * θ i) := by
    rw [mul_sum, exp_sum]
    simp only [mul_assoc]
  simp only [h]
  rw [integral_fintype_prod_eq_prod fun i (x : ℝ) ↦ exp (2 * Real.pi * I * k i * x)]
  simp only [integral_Ioc_exp_two_pi_I, prod_boole, mem_univ, true_implies, funext_iff,
    Pi.zero_apply]

/-- **The moments of a trigonometric sum count closed words** of its steps. -/
theorem integral_sum_exp_pow [DecidableEq (ι → ℤ)] (f : α → ι → ℤ) (n : ℕ) :
    ∫ θ, (∑ a, exp (2 * Real.pi * I * ∑ i, (f a i : ℂ) * θ i)) ^ n ∂μ□ =
      #{w : Fin n → α | ∑ j, f (w j) = 0} := by
  classical
  have h (θ : ι → ℝ) : (∑ a, exp (2 * Real.pi * I * ∑ i, (f a i : ℂ) * θ i)) ^ n =
      ∑ w : Fin n → α, exp (2 * Real.pi * I * ∑ i, ((∑ j, f (w j)) i : ℂ) * θ i) := by
    rw [sum_pow', Fintype.piFinset_univ]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [← exp_sum, ← mul_sum, sum_comm]
    simp only [Finset.sum_apply, Int.cast_sum, sum_mul]
  have hint (k : ι → ℤ) :
      Integrable (fun θ : ι → ℝ ↦ exp (2 * Real.pi * I * ∑ i, (k i : ℂ) * θ i)) μ□ := by
    refine .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun θ ↦ le_of_eq ?_)
    rw [show 2 * (Real.pi : ℂ) * I * ∑ i, (k i : ℂ) * θ i =
      ((2 * Real.pi * ∑ i, (k i : ℝ) * θ i : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  simp only [h]
  rw [integral_finsetSum _ fun w _ ↦ hint _]
  simp only [integral_exp_two_pi_I_sum, sum_boole]
