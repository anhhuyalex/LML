/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates

/-!
# A moment recursion from the removal of one term

Let `X` be a normalized sum, `T` its last term, and `Y` the sum without this term, so that
`|X - Y| ≤ d` is small. If the sum is symmetric, then `𝔼 X ^ (2 k + 2) ≤ 𝔼 [T X ^ (2 k + 1)]`, and
a cavity argument bounds `𝔼 [T Y ^ (2 k + 1)]` by half of `𝔼 Y ^ (2 k + 2)` and small terms.
`MeasureTheory.integral_even_pow_le_of_removed_term` puts the two together and bounds the moment
of order `2 k + 2` by the moments of order `2 k`. This is the induction step of Talagrand,
*Mean Field Models for Spin Glasses*, Vol. I, Theorem 2.5.2.
-/

public section

namespace MeasureTheory

/-- **Moment recursion from the removal of one term.** -/
theorem integral_even_pow_le_of_removed_term {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsFiniteMeasure Q] {T X Y : α → ℝ} (hT : AEStronglyMeasurable T Q)
    (hX : AEStronglyMeasurable X Q) (hY : AEStronglyMeasurable Y Q) {b d : ℝ} (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hTb : ∀ᵐ a ∂Q, |T a| ≤ b) (hXb : ∀ᵐ a ∂Q, |X a| ≤ b)
    (hYb : ∀ᵐ a ∂Q, |Y a| ≤ b) (hXY : ∀ᵐ a ∂Q, |X a - Y a| ≤ d) {k : ℕ} {A c W : ℝ} (hc : 0 ≤ c)
    (hsymm : ∫ a, X a ^ (2 * k + 2) ∂Q ≤ ∫ a, T a * X a ^ (2 * k + 1) ∂Q)
    (hcav : |∫ a, T a * Y a ^ (2 * k + 1) ∂Q| ≤
      1 / 2 * ∫ a, Y a ^ (2 * k + 2) ∂Q + A + c * ∫ a, |Y a| ^ (2 * k + 1) ∂Q)
    (hWX : ∫ a, X a ^ (2 * k) ∂Q ≤ W) (hWY : ∫ a, Y a ^ (2 * k) ∂Q ≤ W) :
    ∫ a, X a ^ (2 * k + 2) ∂Q ≤ 2 * A + ((12 * k + 8) * (b * d) + 2 * c * b) * W := by
  have hpow {f : α → ℝ} (hf : AEStronglyMeasurable f Q) (hfb : ∀ᵐ a ∂Q, |f a| ≤ b) (n : ℕ) :
      Integrable (fun a => f a ^ n) Q :=
    .of_bound (hf.pow n) (b ^ n) (hfb.mono fun a ha => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ha n)
  have hTpow {f : α → ℝ} (hf : AEStronglyMeasurable f Q) (hfb : ∀ᵐ a ∂Q, |f a| ≤ b) (n : ℕ) :
      Integrable (fun a => T a * f a ^ n) Q := (hpow hf hfb n).bdd_mul hT hTb
  have heven (x : ℝ) : 0 ≤ x ^ (2 * k) := (even_two_mul k).pow_nonneg x
  have hodd {x : ℝ} (hx : |x| ≤ b) : |x| ^ (2 * k + 1) ≤ b * x ^ (2 * k) := by
    rw [pow_succ', (even_two_mul k).pow_abs]
    exact mul_le_mul_of_nonneg_right hx (heven x)
  have hsum := (hpow hX hXb (2 * k)).add (hpow hY hYb (2 * k))
  have hsumle : ∫ a, ((fun a => X a ^ (2 * k)) + fun a => Y a ^ (2 * k)) a ∂Q ≤ 2 * W := by
    rw [integral_add' (hpow hX hXb _) (hpow hY hYb _)]
    linarith
  -- the two comparisons between `X` and `Y`
  have h1 : ∫ a, T a * X a ^ (2 * k + 1) ∂Q ≤
      ∫ a, T a * Y a ^ (2 * k + 1) ∂Q + b * ((2 * k + 1) * d) * (2 * W) := by
    refine (integral_mono_ae (hTpow hX hXb _) ((hTpow hY hYb (2 * k + 1)).add
      (hsum.const_mul (b * ((2 * k + 1) * d)))) ?_).trans ?_
    · filter_upwards [hTb, hXY] with a ha hxy
      have h := (le_abs_self _).trans (abs_mul_le_mul_of_abs_le ha
        ((abs_pow_odd_sub_pow_odd_le k (X a) (Y a)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by positivity))
            (add_nonneg (heven _) (heven _)))))
      simp only [Pi.add_apply]
      linarith
    · rw [integral_add' (hTpow hY hYb _) (hsum.const_mul _), integral_const_mul]
      gcongr
  have h2 : ∫ a, Y a ^ (2 * k + 2) ∂Q ≤
      ∫ a, X a ^ (2 * k + 2) ∂Q + (2 * k + 2) * d * b * (2 * W) := by
    refine (integral_mono_ae (hpow hY hYb _) ((hpow hX hXb (2 * k + 2)).add
      (hsum.const_mul ((2 * k + 2) * d * b))) ?_).trans ?_
    · filter_upwards [hXb, hYb, hXY] with a hx hy hxy
      have h := (le_abs_self _).trans ((abs_pow_even_sub_pow_even_le k (Y a) (X a)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_sub_comm _ _).trans_le hxy)
          (by positivity)) (add_le_add (hodd hy) (hodd hx)) (by positivity) (by positivity)))
      simp only [Pi.add_apply]
      linarith
    · rw [integral_add' (hpow hX hXb _) (hsum.const_mul _), integral_const_mul]
      gcongr
  have h3 : ∫ a, |Y a| ^ (2 * k + 1) ∂Q ≤ b * W := by
    refine (integral_mono_ae (hpow (f := fun a => |Y a|) hY.norm (by simpa using hYb) _)
      ((hpow hY hYb _).const_mul b) (hYb.mono fun a ha => hodd ha)).trans ?_
    rw [integral_const_mul]
    gcongr
  have h4 := (le_abs_self _).trans hcav
  have h5 := mul_le_mul_of_nonneg_left h3 hc
  linarith

end MeasureTheory
