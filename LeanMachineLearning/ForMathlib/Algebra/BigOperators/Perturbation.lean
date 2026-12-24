/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NoncommRing

/-!
# Finset sums under coordinatewise perturbations

If every coordinate of `x` lies within `d` of the corresponding coordinate of `y`, then sums of
products and of powers of `x` are close to the same sums for `y`. These bounds turn an
approximation `|x_k − y_k| ≤ d` of each coordinate into a bound on a whole sum over `k`, with the
error expressed through moments of `y` only. The arithmetic-geometric mean versions avoid the
Cauchy–Schwarz inequality, so that the moments of `y` enter linearly.

## Main declarations

* `norm_sum_mul_sub_sum_mul_le`: `‖∑ x_k x'_k − ∑ y_k y'_k‖ ≤ ∑ (d (‖y_k‖ + ‖y'_k‖) + d²)` in any
  normed ring.
* `norm_sum_mul_sub_sum_mul_le_sum_sq`: the same error is at most
  `ε/2 ∑ (‖y_k‖² + ‖y'_k‖²) + card s (d²/ε + d²)` for every `ε > 0`.
* `pow_four_le_of_abs_sub_le`, `sum_pow_four_le_of_abs_sub_le`: in any linearly ordered field,
  `x⁴ ≤ ε y² + 16/ε y⁶ + ε d² + 16/ε d⁶`, from `2 ε x⁴ ≤ ε² x² + x⁶`.
* `abs_sum_mul_le_div`: `|∑ w_k x_k| ≤ (∑ |w_k| C_k) / D` if `|x_k| ≤ C_k / D`.
-/

@[expose] public section

open Finset

variable {κ : Type*}

/-- **Moving each coordinate by at most `d` moves `∑ x_k x'_k` by at most
`∑ (d (‖y_k‖ + ‖y'_k‖) + d²)`**, in any normed ring (commutativity is not needed). -/
theorem norm_sum_mul_sub_sum_mul_le {R : Type*} [NonUnitalSeminormedRing R] (s : Finset κ)
    {x x' y y' : κ → R} {d : ℝ} (hx : ∀ k, ‖x k - y k‖ ≤ d) (hx' : ∀ k, ‖x' k - y' k‖ ≤ d) :
    ‖∑ k ∈ s, x k * x' k - ∑ k ∈ s, y k * y' k‖ ≤ ∑ k ∈ s, (d * (‖y k‖ + ‖y' k‖) + d ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hd : 0 ≤ d := (norm_nonneg _).trans (hx k)
  calc ‖x k * x' k - y k * y' k‖
      = ‖(x k - y k) * (x' k - y' k) + (x k - y k) * y' k + y k * (x' k - y' k)‖ := by
        congr 1
        noncomm_ring
    _ ≤ ‖x k - y k‖ * ‖x' k - y' k‖ + ‖x k - y k‖ * ‖y' k‖ + ‖y k‖ * ‖x' k - y' k‖ :=
        (norm_add₃_le).trans (add_le_add_three (norm_mul_le _ _) (norm_mul_le _ _)
          (norm_mul_le _ _))
    _ ≤ d * d + d * ‖y' k‖ + ‖y k‖ * d := by gcongr <;> simp [hx, hx']
    _ = d * (‖y k‖ + ‖y' k‖) + d ^ 2 := by ring

/-- **Arithmetic-geometric mean form of `norm_sum_mul_sub_sum_mul_le`.** If each coordinate moves
by at most `d`, then for every `ε > 0`,
`‖∑ x_k x'_k − ∑ y_k y'_k‖ ≤ ε/2 ∑ (‖y_k‖² + ‖y'_k‖²) + card s (d²/ε + d²)`, using
`d ‖y‖ ≤ ε ‖y‖² / 2 + d² / (2 ε)`. -/
theorem norm_sum_mul_sub_sum_mul_le_sum_sq {R : Type*} [NonUnitalSeminormedRing R]
    (s : Finset κ) {x x' y y' : κ → R} {d ε : ℝ} (hε : 0 < ε) (hx : ∀ k, ‖x k - y k‖ ≤ d)
    (hx' : ∀ k, ‖x' k - y' k‖ ≤ d) :
    ‖∑ k ∈ s, x k * x' k - ∑ k ∈ s, y k * y' k‖ ≤
      ε / 2 * ∑ k ∈ s, (‖y k‖ ^ 2 + ‖y' k‖ ^ 2) + s.card * (d ^ 2 / ε + d ^ 2) := by
  refine (norm_sum_mul_sub_sum_mul_le s hx hx').trans ?_
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h : ε / 2 * (‖y k‖ ^ 2 + ‖y' k‖ ^ 2) + (d ^ 2 / ε + d ^ 2) -
      (d * (‖y k‖ + ‖y' k‖) + d ^ 2) = ((ε * ‖y k‖ - d) ^ 2 + (ε * ‖y' k‖ - d) ^ 2) / (2 * ε) := by
    field_simp
    ring
  linarith [show 0 ≤ ((ε * ‖y k‖ - d) ^ 2 + (ε * ‖y' k‖ - d) ^ 2) / (2 * ε) by positivity]

/-- **A fourth power controlled by a nearby second and sixth power.** If `|x − y| ≤ d` and
`ε > 0`, then `x⁴ ≤ ε y² + 16/ε y⁶ + (ε d² + 16/ε d⁶)`. The proof combines
`2 ε x⁴ ≤ ε² x² + x⁶` with `x² ≤ 2 y² + 2 d²` and `x⁶ ≤ 32 y⁶ + 32 d⁶`. Valid in any linearly
ordered field. -/
theorem pow_four_le_of_abs_sub_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y d ε : K} (hε : 0 < ε) (hxy : |x - y| ≤ d) :
    x ^ 4 ≤ ε * y ^ 2 + 16 / ε * y ^ 6 + (ε * d ^ 2 + 16 / ε * d ^ 6) := by
  have h2 : (x - y) ^ 2 ≤ d ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxy 2
  have h6 : (x - y) ^ 6 ≤ d ^ 6 := by
    simpa only [Even.pow_abs ⟨3, rfl⟩] using pow_le_pow_left₀ (abs_nonneg _) hxy 6
  have hx2 : x ^ 2 ≤ 2 * y ^ 2 + 2 * d ^ 2 := by nlinarith [sq_nonneg (x - 2 * y)]
  have hx6 : x ^ 6 ≤ 32 * y ^ 6 + 32 * d ^ 6 := by
    have := Even.add_pow_le (a := y) (b := x - y) (show Even 6 by decide)
    rw [add_sub_cancel] at this
    norm_num at this
    linarith
  have hq : 2 * ε * x ^ 4 ≤ ε ^ 2 * x ^ 2 + x ^ 6 := by nlinarith [sq_nonneg (ε * x - x ^ 3)]
  have : x ^ 4 ≤ (ε ^ 2 * (2 * y ^ 2 + 2 * d ^ 2) + (32 * y ^ 6 + 32 * d ^ 6)) / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg ε)]
  calc x ^ 4 ≤ _ := this
    _ = _ := by field_simp; ring

/-- **Sum of fourth powers under coordinatewise perturbation.** If `|x_k − y_k| ≤ d` for every
`k` and `ε > 0`, then
`∑ x_k⁴ ≤ ε ∑ y_k² + 16/ε ∑ y_k⁶ + card s (ε d² + 16/ε d⁶)`, in any linearly ordered field. -/
theorem sum_pow_four_le_of_abs_sub_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset κ) {x y : κ → K} {d ε : K} (hε : 0 < ε)
    (hxy : ∀ k, |x k - y k| ≤ d) :
    ∑ k ∈ s, x k ^ 4 ≤ ε * ∑ k ∈ s, y k ^ 2 + 16 / ε * ∑ k ∈ s, y k ^ 6 +
      s.card * (ε * d ^ 2 + 16 / ε * d ^ 6) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => pow_four_le_of_abs_sub_le hε (hxy k)

/-- **A weighted sum of errors with a common denominator.** If `|x k| ≤ C k / D` for every `k ∈ s`,
then `|∑ w_k x_k| ≤ (∑ |w_k| C_k) / D`. -/
theorem abs_sum_mul_le_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset κ) (w x C : κ → K) {D : K} (h : ∀ k ∈ s, |x k| ≤ C k / D) :
    |∑ k ∈ s, w k * x k| ≤ (∑ k ∈ s, |w k| * C k) / D := by
  rw [sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h k hk) (abs_nonneg _)
