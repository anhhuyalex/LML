/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.MeasureTheory.Measure.Bool

/-!
# The covariance of two nonnegative functions and the entropy of their product

For nonnegative functions `X` and `Y` on a probability space,
`E[X Y] - E X E Y ≤ Ent (X Y)`. For `X = Y = Z` this is `Var Z ≤ Ent (Z²)`. So a logarithmic Sobolev
inequality, which bounds `Ent (f²)`, implies a Poincaré inequality for nonnegative functions
directly, but with twice the optimal constant.

The proof uses `log r ≥ 1 - 1 / r` for the ratios of `X` and `Y` to constants with the product
`E[X Y]`, and integrates.

## Main results

* `MeasureTheory.integral_mul_sub_integral_mul_integral_le_entropy`: the bound for the covariance.
* `MeasureTheory.variance_le_entropy_sq_of_nonneg`: the bound for the variance.
* `MeasureTheory.variance_abs_le_entropy_sq`: the variance of the absolute value.
* `MeasureTheory.entropy_sq_lt_variance_of_fair_sign`: the bound fails for a fair sign.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.1.
-/

public section

open ProbabilityTheory
open Real (log)

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y Z : Ω → ℝ}

/-- The tangent bound `log r ≥ 1 - 1 / r` for the two ratios `x / m` and `y / (u / m)`. -/
private theorem mul_log_add_sub_le_mul_log {x y m u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m)
    (hu : 0 < u) :
    x * y * log u + 2 * (x * y) - u / m * x - m * y ≤ x * y * log (x * y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [mul_nonneg hm.le hy]
  rcases hy.eq_or_lt with rfl | hy
  · simpa using mul_nonneg (div_nonneg hu.le hm.le) hx.le
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx hm)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hy (div_pos hu hm))
  have h3 : log (x * y) = log u + log (x / m) + log (y / (u / m)) := by
    rw [Real.log_mul hx.ne' hy.ne', Real.log_div hx.ne' hm.ne',
      Real.log_div hy.ne' (div_pos hu hm).ne', Real.log_div hu.ne' hm.ne']
    ring
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_pos hx hy).le
  have h5 : x * y * (1 - (x / m)⁻¹ + (1 - (y / (u / m))⁻¹)) =
      2 * (x * y) - u / m * x - m * y := by
    field_simp
    ring
  rw [h3]
  linarith

/-- **The covariance is at most the entropy of the product:** if `X, Y ≥ 0` are integrable and
`X Y log (X Y)` is integrable, then `E[X Y] - E X E Y ≤ Ent (X Y)`. -/
theorem integral_mul_sub_integral_mul_integral_le_entropy (hX : Integrable X μ)
    (hY : Integrable Y μ) (hX0 : 0 ≤ᵐ[μ] X) (hY0 : 0 ≤ᵐ[μ] Y)
    (hXY : Integrable (fun x ↦ X x * Y x * log (X x * Y x)) μ) :
    ∫ x, X x * Y x ∂μ - (∫ x, X x ∂μ) * ∫ x, Y x ∂μ ≤ μ.entropy fun x ↦ X x * Y x := by
  have hi : Integrable (fun x ↦ X x * Y x) μ :=
    (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable).integrable_of_integrable_mul_log hXY
  set m := ∫ x, X x ∂μ
  set n := ∫ x, Y x ∂μ
  set u := ∫ x, X x * Y x ∂μ with hu
  have hm : 0 ≤ m := integral_nonneg_of_ae hX0
  have hn : 0 ≤ n := integral_nonneg_of_ae hY0
  have hg0 : 0 ≤ᵐ[μ] fun x ↦ X x * Y x := by
    filter_upwards [hX0, hY0] with x h1 h2 using mul_nonneg h1 h2
  rcases (integral_nonneg_of_ae hg0).eq_or_lt with h0 | hu0
  · have h1 := (integral_eq_zero_iff_of_nonneg_ae hg0 hi).1 h0.symm
    rw [Measure.entropy_congr_ae μ h1]
    have h2 : u = 0 := h0.symm
    have h3 : μ.entropy (0 : Ω → ℝ) = 0 := μ.entropy_zero
    rw [h2, h3]
    linarith [mul_nonneg hm hn]
  have hm0 : 0 < m := by
    refine hm.lt_of_ne' fun h ↦ hu0.ne' ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hX0 hX).1 h] with x hx
    simp [hx]
  have hpt : ∀ᵐ x ∂μ, X x * Y x * log u + 2 * (X x * Y x) - u / m * X x - m * Y x ≤
      X x * Y x * log (X x * Y x) := by
    filter_upwards [hX0, hY0] with x hx hy using mul_log_add_sub_le_mul_log hx hy hm0 hu0
  have hi1 : Integrable (fun x ↦ X x * Y x * log u + 2 * (X x * Y x)) μ :=
    (hi.mul_const _).add (hi.const_mul 2)
  have hi2 : Integrable (fun x ↦ X x * Y x * log u + 2 * (X x * Y x) - u / m * X x) μ :=
    hi1.sub (hX.const_mul (u / m))
  have h1 := integral_mono_ae (hi2.sub (hY.const_mul m)) hXY hpt
  have h2 : ∫ x, (X x * Y x * log u + 2 * (X x * Y x) - u / m * X x - m * Y x) ∂μ =
      u * log u + 2 * u - u / m * m - m * n := by
    rw [integral_sub hi2 (hY.const_mul m), integral_sub hi1 (hX.const_mul (u / m)),
      integral_add (hi.mul_const _) (hi.const_mul 2)]
    simp only [integral_mul_const, integral_const_mul, m, n, u]
  have h3 := h2.symm.le.trans h1
  rw [div_mul_cancel₀ _ hm0.ne'] at h3
  rw [Measure.entropy_def]
  linarith

/-- **The variance is at most the entropy of the square:** `Var Z ≤ Ent (Z²)` for `Z ≥ 0`. -/
theorem variance_le_entropy_sq_of_nonneg (hZ : AEStronglyMeasurable Z μ) (hZ0 : 0 ≤ᵐ[μ] Z)
    (hi : Integrable (fun x ↦ Z x ^ 2 * log (Z x ^ 2)) μ) :
    Var[Z; μ] ≤ μ.entropy fun x ↦ Z x ^ 2 := by
  have h2 : MemLp Z 2 μ :=
    (memLp_two_iff_integrable_sq hZ).2 ((hZ.pow 2).integrable_of_integrable_mul_log hi)
  have h1 := h2.integrable one_le_two
  have h := integral_mul_sub_integral_mul_integral_le_entropy h1 h1 hZ0 hZ0
    (by simpa only [← sq] using hi)
  rw [variance_eq_sub h2]
  simpa only [← sq, Pi.pow_apply] using h

/-- `Var |Z| ≤ Ent (Z²)`, without a condition on the sign of `Z`. -/
theorem variance_abs_le_entropy_sq (hZ : AEStronglyMeasurable Z μ)
    (hi : Integrable (fun x ↦ Z x ^ 2 * log (Z x ^ 2)) μ) :
    Var[fun x ↦ |Z x|; μ] ≤ μ.entropy fun x ↦ Z x ^ 2 := by
  have h := variance_le_entropy_sq_of_nonneg (μ := μ) hZ.norm (.of_forall fun x ↦ norm_nonneg (Z x))
    (by simpa using hi)
  simpa using h

/-- The bound `Var Z ≤ Ent (Z²)` fails for a fair sign: its variance is `1`, but `Z² = 1` has
entropy `0`. So the condition `Z ≥ 0` cannot be omitted. -/
theorem entropy_sq_lt_variance_of_fair_sign (π : Measure Bool) [IsProbabilityMeasure π]
    (hπ : π.real {true} = 1 / 2) :
    π.entropy (fun b ↦ (if b then (1 : ℝ) else -1) ^ 2) <
      Var[fun b ↦ if b then (1 : ℝ) else -1; π] := by
  have h1 : (fun b : Bool ↦ (if b then (1 : ℝ) else -1) ^ 2) = fun _ ↦ 1 := by
    ext b; cases b <;> simp
  have h2 : π.real {false} = 1 / 2 := by
    linarith [probReal_singleton_true_eq_one_sub (μ := π)]
  rw [h1, variance_eq_sub .of_discrete]
  simp [integral_fintype, hπ, h2, Measure.entropy_const_of_isProbabilityMeasure]
end MeasureTheory
