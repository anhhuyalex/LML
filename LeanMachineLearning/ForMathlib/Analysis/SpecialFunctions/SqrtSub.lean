/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Analysis.Real.Sqrt

/-!
# Estimates for differences of square roots

* `Real.sqrt_add_le_add_sqrt`: `√(a + b) ≤ √a + √b` for all `a, b`.
* `Real.sq_sqrt_sub_le_abs_sub`: `(√a - √b)² ≤ |a - b|` for all `a, b`.
* `Real.abs_sqrt_sub_sqrt_le_div`: `|√a - √b| ≤ |a - b| / √b` for `b > 0` and all `a`.
* `Real.sq_sqrt_sub_le`: `(√q - a)² ≤ (q - a²)² / q` for `q > 0`, `a ≥ 0`.
* `Real.sqrt_div_two_mul_mul_self`, `Real.sqrt_two_mul_mul_le`: the tangent of `x ↦ √(2 v x)` at
  `a > 0` is `x ↦ √(2 v a) / 2 + √(v / (2 a)) x`, and it lies above the function.
* `Real.sq_sqrt_add_one_sub_sqrt_le`: `(√(x + 1) - √x)² ≤ 1 / (4 x + 1)` for `x ≥ 0`.
* `Real.inv_sqrt_mul_self`: `(√n)⁻¹ * (√n)⁻¹ = n⁻¹` for `n ≥ 0`.
* `Real.abs_one_div_two_mul_sqrt_le`: `|1 / (2 √v)| ≤ 1 / (2 √δ)` when `0 < δ ≤ v`.
* `Real.hasDerivAt_comp_mul_sqrt`: if `F' (β √x) = β √x J` then `(d/dx) F (β √x) = (β² / 2) J`.
* `Real.hasDerivAt_sqrt_and_sqrt_one_sub`: the coefficients `√s` and `√(1 - s)` near `t ∈ (0, 1)`.
* `hasDerivAt_sqrt_smul_add_sqrt_one_sub_smul` (real case
  `hasDerivAt_sqrt_mul_add_sqrt_one_sub_mul`): derivative of `s ↦ √s a + √(1 - s) b` at
  `t ∉ {0, 1}`, for `a, b` in a normed space.
* `norm_one_div_two_sqrt_smul_sub_le` (real case `abs_div_two_sqrt_sub_le`): that derivative has
  norm at most `(‖a‖ + ‖b‖) / (2 √δ)` when `δ ≤ t ≤ 1 - δ`.
-/

@[expose] public section

namespace Real

/-- `(√n)⁻¹ * (√n)⁻¹ = n⁻¹` for `n ≥ 0`. -/
theorem inv_sqrt_mul_self {n : ℝ} (hn : 0 ≤ n) :
    (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = n⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hn]

/-- `1 - √(n/(n+1)) ≤ 1/(n+1)`. -/
theorem one_sub_sqrt_div_add_one_le (n : ℕ) :
    1 - √((n : ℝ) / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
  have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ √((n : ℝ) / ((n : ℝ) + 1)) :=
    Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by linarith)) two_ne_zero)
  have h2 : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by field_simp; ring
  linarith

/-- The singular factor `1 / (2 √v)` of a square-root path is bounded away from `0`. -/
theorem abs_one_div_two_mul_sqrt_le {δ v : ℝ} (hδ : 0 < δ) (h : δ ≤ v) :
    |1 / (2 * Real.sqrt v)| ≤ 1 / (2 * Real.sqrt δ) := by
  rw [abs_of_nonneg (by positivity)]
  gcongr


/-- `(√a - √b)² ≤ |a - b|` for all real `a, b`, the square of `Real.abs_sqrt_sub_sqrt_le`. -/
theorem sq_sqrt_sub_le_abs_sub (a b : ℝ) : (√a - √b) ^ 2 ≤ |a - b| :=
  (sq_le (abs_nonneg _)).2 (abs_le.1 (abs_sqrt_sub_sqrt_le a b))

/-- **The square root is Lipschitz at a positive point `b`:** `|√a - √b| ≤ |a - b| / √b` for all
real `a`. -/
theorem abs_sqrt_sub_sqrt_le_div (a : ℝ) {b : ℝ} (hb : 0 < b) : |√a - √b| ≤ |a - b| / √b := by
  rw [le_div_iff₀ (sqrt_pos.2 hb)]
  rcases le_total 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg a))
      (abs_nonneg _)).trans_eq (abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt a b ha hb.le)
  · calc |√a - √b| * √b = b := by
          simp [sqrt_eq_zero_of_nonpos ha, abs_of_nonneg (sqrt_nonneg b), mul_self_sqrt hb.le]
      _ ≤ |a - b| := by linarith [neg_le_abs (a - b)]

/-- `(√q - a)² ≤ (q - a²)² / q` for `q > 0`, `a ≥ 0`, because
`(q - a²)² = (√q - a)² (√q + a)²` and `(√q + a)² ≥ q`. -/
theorem sq_sqrt_sub_le {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) :
    (Real.sqrt q - a) ^ 2 ≤ (q - a ^ 2) ^ 2 / q := by
  have key : ∀ s : ℝ, 0 < s → (s - a) ^ 2 ≤ (s ^ 2 - a ^ 2) ^ 2 / s ^ 2 := fun s hs => by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ (s - a) ^ 2 * (a * (2 * s + a)) := by positivity
    linarith
  have := key (Real.sqrt q) (Real.sqrt_pos.mpr hq)
  rwa [Real.sq_sqrt hq.le] at this

/-- The linear part of the tangent of `x ↦ √(2 v x)` at `a > 0` has the value `√(2 v a) / 2` at the
point `a` itself. -/
theorem sqrt_div_two_mul_mul_self {v a : ℝ} (ha : 0 < a) :
    √(v / (2 * a)) * a = √(2 * v * a) / 2 := by
  have h : 2 * v * a = v / (2 * a) * (2 * a) ^ 2 := by field_simp
  rw [h, sqrt_mul' _ (sq_nonneg _), sqrt_sq (by positivity)]
  ring

/-- **The tangent of `x ↦ √(2 v x)` at `a > 0` lies above the function.** -/
theorem sqrt_two_mul_mul_le {v a x : ℝ} (hv : 0 ≤ v) (ha : 0 < a) (hx : 0 ≤ x) :
    √(2 * v * x) ≤ √(2 * v * a) / 2 + √(v / (2 * a)) * x := by
  rw [← sqrt_div_two_mul_mul_self ha]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : √(v / (2 * a)) ^ 2 * (4 * a) = 2 * v := by
    rw [sq_sqrt (by positivity)]
    field_simp
    norm_num
  rw [← h]
  linarith [mul_nonneg (sq_nonneg √(v / (2 * a))) (sq_nonneg (a - x))]

/-- `(√(x + 1) - √x)² ≤ 1 / (4 x + 1)` for `x ≥ 0`, because `(√(x + 1) + √x)² ≥ 4 x + 1`. -/
theorem sq_sqrt_add_one_sub_sqrt_le {x : ℝ} (hx : 0 ≤ x) :
    (√(x + 1) - √x) ^ 2 ≤ 1 / (4 * x + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 := sq_sqrt hx
  have h2 := sq_sqrt (by linarith : 0 ≤ x + 1)
  have h3 : (√(x + 1) - √x) * (√(x + 1) + √x) = 1 := by linear_combination h2 - h1
  have h4 : √x ≤ √(x + 1) := sqrt_le_sqrt (by linarith)
  have h5 : 4 * x + 1 ≤ (√(x + 1) + √x) ^ 2 := by
    nlinarith [mul_nonneg (sqrt_nonneg x) (sub_nonneg.2 h4)]
  calc _ ≤ (√(x + 1) - √x) ^ 2 * (√(x + 1) + √x) ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    _ = 1 := by rw [← mul_pow, h3, one_pow]

/-- Derivative of `s ↦ √(s / L)` for `0 ≤ L` and `z ≠ 0`. -/
theorem hasDerivAt_sqrt_div_const {L z : ℝ} (hL : 0 ≤ L) (hz : z ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sqrt (s / L)) (1 / (2 * Real.sqrt z) / Real.sqrt L) z := by
  have e : (fun s : ℝ => Real.sqrt (s / L)) = fun s => Real.sqrt s / Real.sqrt L :=
    funext fun s => Real.sqrt_div' s hL
  rw [e]
  exact (Real.hasDerivAt_sqrt hz).div_const (Real.sqrt L)

/-- **Chain rule for the square-root parametrization:** if `F' (w) = w J` at `w = β √x` then
`(d/dx) F (β √x) = (β² / 2) J` for `x > 0`. -/
theorem hasDerivAt_comp_mul_sqrt {F : ℝ → ℝ} {β J x : ℝ} (hx : 0 < x)
    (hF : HasDerivAt F ((β * sqrt x) * J) (β * sqrt x)) :
    HasDerivAt (fun y => F (β * sqrt y)) (β ^ 2 / 2 * J) x := by
  refine (hF.comp x ((hasDerivAt_sqrt hx.ne').const_mul β)).congr_deriv ?_
  have hs : sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  field_simp

open Topology in
/-- The two coefficients `√s` and `√(1 - s)` of a square-root interpolation are differentiable
near every `t ∈ (0, 1)`, with derivatives that are continuous at `t`. -/
theorem hasDerivAt_sqrt_and_sqrt_one_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((∀ᶠ s in 𝓝 t, HasDerivAt sqrt (1 / (2 * √s)) s) ∧
        ContinuousAt (fun s => 1 / (2 * √s)) t) ∧
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun s => √(1 - s)) (-(1 / (2 * √(1 - s)))) s) ∧
        ContinuousAt (fun s => -(1 / (2 * √(1 - s)))) t := by
  have hc {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f t) :
      ContinuousAt (fun s => 1 / (2 * √(f s))) t :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero two_ne_zero (sqrt_pos.2 h).ne')
  refine ⟨⟨(lt_mem_nhds ht0).mono fun s hs => hasDerivAt_sqrt hs.ne', hc continuous_id ht0⟩,
    (gt_mem_nhds ht1).mono fun s hs => ?_, (hc (by fun_prop) (sub_pos.2 ht1)).neg⟩
  exact (((hasDerivAt_id s).const_sub 1).sqrt (sub_pos.2 hs).ne').congr_deriv (neg_div _ _)

end Real

/-- Derivative of `s ↦ √s • a + √(1 - s) • b` at `t ∉ {0, 1}`. -/
theorem hasDerivAt_sqrt_smul_add_sqrt_one_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (a b : E) :
    HasDerivAt (fun s : ℝ => Real.sqrt s • a + Real.sqrt (1 - s) • b)
      ((1 / (2 * Real.sqrt t)) • a - (1 / (2 * Real.sqrt (1 - t))) • b) t := by
  have h1 := (Real.hasDerivAt_sqrt ht0).smul_const a
  have h2 := (((hasDerivAt_id t).const_sub 1).sqrt (sub_ne_zero.2 ht1.symm)).smul_const b
  exact (h1.add h2).congr_deriv (by rw [neg_div, neg_smul, ← sub_eq_add_neg]; rfl)

/-- Derivative of `s ↦ √s * a + √(1 - s) * b` at `t ∉ {0, 1}`. -/
theorem hasDerivAt_sqrt_mul_add_sqrt_one_sub_mul {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (a b : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt s * a + Real.sqrt (1 - s) * b)
      (a / (2 * Real.sqrt t) - b / (2 * Real.sqrt (1 - t))) t :=
  (hasDerivAt_sqrt_smul_add_sqrt_one_sub_smul ht0 ht1 a b).congr_deriv
    (by simp only [smul_eq_mul, one_div_mul_eq_div])

/-- Uniform inverse-square-root bound on `‖(1 / (2 √t)) • a - (1 / (2 √(1 - t))) • b‖` when
`δ ≤ t` and `δ ≤ 1 - t` (`δ > 0`). -/
theorem norm_one_div_two_sqrt_smul_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {δ t : ℝ} (hδ : 0 < δ) (h1 : δ ≤ t) (h2 : δ ≤ 1 - t) (a b : E) :
    ‖(1 / (2 * Real.sqrt t)) • a - (1 / (2 * Real.sqrt (1 - t))) • b‖ ≤
      (‖a‖ + ‖b‖) / (2 * Real.sqrt δ) := by
  have h : ∀ v, δ ≤ v → ∀ x : E, ‖(1 / (2 * Real.sqrt v)) • x‖ ≤ ‖x‖ / (2 * Real.sqrt δ) :=
    fun v hv x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (Real.abs_one_div_two_mul_sqrt_le hδ hv)
        (norm_nonneg x)).trans_eq (one_div_mul_eq_div _ _)
  rw [add_div]
  exact (norm_sub_le _ _).trans (add_le_add (h t h1 a) (h _ h2 b))

/-- Uniform inverse-square-root bound on `|a / (2 √t) - b / (2 √(1 - t))|` when `δ ≤ t` and
`δ ≤ 1 - t` (`δ > 0`). -/
theorem abs_div_two_sqrt_sub_le {δ t a b : ℝ} (hδ : 0 < δ) (h1 : δ ≤ t) (h2 : δ ≤ 1 - t) :
    |a / (2 * Real.sqrt t) - b / (2 * Real.sqrt (1 - t))| ≤ (|a| + |b|) / (2 * Real.sqrt δ) := by
  simpa only [smul_eq_mul, one_div_mul_eq_div, Real.norm_eq_abs] using
    norm_one_div_two_sqrt_smul_sub_le hδ h1 h2 a b
