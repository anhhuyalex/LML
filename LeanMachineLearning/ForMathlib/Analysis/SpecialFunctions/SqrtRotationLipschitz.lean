/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# Functions of `r z + √(1 - r²) x` are Lipschitz in the correlation `r`

If `z` and `x` are independent standard Gaussian variables, then `r z + √(1 - r²) x` is a standard
Gaussian variable with the correlation `r` with `z`. This file bounds the change of a function of
`r z + √(1 - r²) x` if `r` changes near a number `s ∈ (-1, 1)`. For a Lipschitz function with
bounded support the bound does not depend on `x`.

This is another statement than the expansion in `RotationExpansion.lean`, which is an expansion of
second order for small angles.

## Main results

* `exists_forall_abs_comp_correlation_sub_le`: the Lipschitz bound, uniform in `x`.
-/

public section

/-- If `|t| ≤ 1 - κ`, then `√(1 - t²)` is at least `κ`. -/
private theorem le_sqrt_one_sub_sq {κ t : ℝ} (hκ : 0 ≤ κ) (ht : |t| ≤ 1 - κ) :
    κ ≤ √(1 - t ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : t ^ 2 ≤ (1 - κ) ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  linarith [mul_nonneg hκ ((abs_nonneg t).trans ht)]

/-- A bound for `t z + √(1 - t²) x` and a bound for `z` give a bound for `x`, if `|t| ≤ 1 - κ`. -/
private theorem abs_le_div_of_abs_correlation_le {κ t z x R Z : ℝ} (hκ : 0 < κ)
    (ht : |t| ≤ 1 - κ) (hz : |z| ≤ Z) (h : |t * z + √(1 - t ^ 2) * x| ≤ R) :
    |x| ≤ (R + Z) / κ := by
  rw [le_div_iff₀' hκ]
  have h1 : |t * z| ≤ Z := (abs_mul _ _).trans_le
    ((mul_le_of_le_one_left (abs_nonneg z) (by linarith)).trans hz)
  have h2 : √(1 - t ^ 2) * |x| ≤ R + Z := by
    rw [← abs_of_nonneg (Real.sqrt_nonneg (1 - t ^ 2)), ← abs_mul]
    calc _ = |(t * z + √(1 - t ^ 2) * x) - t * z| := by ring_nf
      _ ≤ R + Z := (abs_sub _ _).trans (add_le_add h h1)
  exact (mul_le_mul_of_nonneg_right (le_sqrt_one_sub_sq hκ.le ht) (abs_nonneg x)).trans h2

/-- The point `r z + √(1 - r²) x` is Lipschitz in `r ∈ [-(1 - κ), 1 - κ]`, for bounded `z` and
`x`. -/
private theorem abs_correlation_sub_le {κ r s z x Z X : ℝ} (hκ : 0 < κ) (hr : |r| ≤ 1 - κ)
    (hs : |s| ≤ 1 - κ) (hz : |z| ≤ Z) (hx : |x| ≤ X) :
    |r * z + √(1 - r ^ 2) * x - (s * z + √(1 - s ^ 2) * x)| ≤ (Z + X / κ) * |r - s| := by
  have hroot : |√(1 - r ^ 2) - √(1 - s ^ 2)| ≤ |r - s| / κ := by
    have hsq {t : ℝ} (ht : |t| ≤ 1 - κ) : 0 ≤ 1 - t ^ 2 :=
      sub_nonneg.2 ((sq_le_one_iff_abs_le_one t).2 (by linarith))
    have h1 := Real.abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt _ _ (hsq hr) (hsq hs)
    rw [show 1 - r ^ 2 - (1 - s ^ 2) = -((r - s) * (r + s)) by ring, abs_neg, abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (add_le_add (le_sqrt_one_sub_sq hκ.le hr) (le_sqrt_one_sub_sq hκ.le hs))
      (abs_nonneg (√(1 - r ^ 2) - √(1 - s ^ 2)))
    have h3 := mul_le_mul_of_nonneg_left (by linarith [abs_add_le r s] : |r + s| ≤ 2)
      (abs_nonneg (r - s))
    rw [le_div_iff₀ hκ]
    linarith
  calc |r * z + √(1 - r ^ 2) * x - (s * z + √(1 - s ^ 2) * x)|
      = |(r - s) * z + (√(1 - r ^ 2) - √(1 - s ^ 2)) * x| := by ring_nf
    _ ≤ |r - s| * Z + |r - s| / κ * X := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
    _ = (Z + X / κ) * |r - s| := by ring

/-- **A function of `r z + √(1 - r²) x` is Lipschitz in `r` at an interior point,** uniformly in
`x`. Let `|s| < 1`. The functions `g` are bounded by `K`, Lipschitz with the constant `L` and zero
outside `[-R, R]`, and `|z| ≤ Z`. The constant `C` does not depend on `g`, `z`, `x` or `r`. The
reason is that a value `r z + √(1 - r²) x` in `[-R, R]` bounds `x`, if `r` is close to `s`. -/
theorem exists_forall_abs_comp_correlation_sub_le (K L R Z : ℝ) {s : ℝ} (hs : |s| < 1) :
    ∃ C, 0 ≤ C ∧ ∀ g : ℝ → ℝ, (∀ y, |g y| ≤ K) → (∀ y y', |g y - g y'| ≤ L * |y - y'|) →
      (∀ y, R < |y| → g y = 0) → ∀ z, |z| ≤ Z → ∀ r x,
        |g (r * z + √(1 - r ^ 2) * x) - g (s * z + √(1 - s ^ 2) * x)| ≤ C * |r - s| := by
  obtain ⟨κ, hκ, hκs⟩ : ∃ κ, 0 < κ ∧ |s| + κ + κ = 1 := ⟨(1 - |s|) / 2, by linarith, by ring⟩
  refine ⟨|L * (Z + (R + Z) / κ / κ)| + |2 * K / κ|, by positivity, fun g hK hL hR z hz r x => ?_⟩
  have hs' : |s| ≤ 1 - κ := by linarith
  rcases le_or_gt |r - s| κ with hrs | hrs
  · have hr' : |r| ≤ 1 - κ := by linarith [abs_sub_abs_le_abs_sub r s]
    by_cases hin : |r * z + √(1 - r ^ 2) * x| ≤ R ∨ |s * z + √(1 - s ^ 2) * x| ≤ R
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg (2 * K / κ)))) (abs_nonneg _))
      have hxb : |x| ≤ (R + Z) / κ := hin.elim (abs_le_div_of_abs_correlation_le hκ hr' hz)
        (abs_le_div_of_abs_correlation_le hκ hs' hz)
      have hL0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (hL 0 1)
      rw [mul_assoc]
      exact (hL _ _).trans
        (mul_le_mul_of_nonneg_left (abs_correlation_sub_le hκ hr' hs' hz hxb) hL0)
    · push Not at hin
      rw [hR _ hin.1, hR _ hin.2, sub_zero, abs_zero]
      positivity
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_abs_self (2 * K / κ)).trans (le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg _))
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    calc _ ≤ K + K := (abs_sub _ _).trans (add_le_add (hK _) (hK _))
      _ = 2 * K / κ * κ := by field_simp; ring
      _ ≤ _ := by gcongr
