/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.AffineAverageLipschitz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian averages of `tanh` and `tanh²`

Estimates for `𝔼 tanh (t z + a)` and `𝔼 tanh² (t z + a)`, with `z` a standard Gaussian variable, as
functions of the mean `a` and the standard deviation `t`. These averages are the right-hand sides of
the replica-symmetric equations of mean-field spin models with an external field.

## Main results

* `ProbabilityTheory.abs_integral_tanh_mul_add_gaussianReal_sub_le` and
  `ProbabilityTheory.abs_integral_tanh_sq_mul_add_gaussianReal_sub_le`: Lipschitz estimates on a
  rectangle of parameters `(a, t)`.
* `ProbabilityTheory.abs_integral_tanh_sq_mul_add_gaussianReal_sub_sq_le`: the distance from
  `𝔼 tanh² (t z + a)` to `tanh² b`.
* `ProbabilityTheory.strictMonoOn_integral_tanh_sq_sqrt`: `𝔼 tanh² (z √r)` is strictly increasing
  in `r`.
* `ProbabilityTheory.integral_one_sub_tanh_sq_mul_add_gaussianReal_le`: `𝔼 cosh⁻² (t z + a)` is
  exponentially small if `a` is large and `t` is small compared with `a`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- The function `tanh (t z + a) ^ n` is integrable against a real Gaussian. -/
theorem integrable_tanh_pow_mul_add_gaussianReal (n : ℕ) (t a : ℝ) :
    Integrable (fun z => Real.tanh (t * z + a) ^ n) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((Real.continuous_tanh.comp (by fun_prop :
      Continuous fun z : ℝ => t * z + a)).pow n).aestronglyMeasurable
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (Real.abs_tanh_lt_one _).le

/-- **The mean `𝔼 A (z √r)` is strictly increasing** in `r ≥ 0` if `A x` is a strictly increasing
function of `|x|`. -/
theorem strictMonoOn_integral_comp_mul_sqrt_gaussianReal {A : ℝ → ℝ}
    (hA : ∀ x y, |x| < |y| → A x < A y)
    (hi : ∀ r, Integrable (fun z => A (z * √r)) (gaussianReal 0 1)) :
    StrictMonoOn (fun r : ℝ => ∫ z, A (z * √r) ∂gaussianReal 0 1) (Ici 0) := fun r hr s _ hrs =>
  integral_lt_integral_of_ae_lt (hi r) (hi s) <| by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    filter_upwards [Measure.ae_ne (gaussianReal 0 1) 0] with z hz
    refine hA _ _ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hr hrs) (abs_pos.2 hz)

/-- **The mean `𝔼 tanh² (z √r)` is strictly increasing** in `r ≥ 0`. -/
theorem strictMonoOn_integral_tanh_sq_sqrt :
    StrictMonoOn (fun r : ℝ => ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) (Ici 0) :=
  strictMonoOn_integral_comp_mul_sqrt_gaussianReal (A := fun x => Real.tanh x ^ 2)
    (fun _ _ h => sq_lt_sq.2 (Real.abs_tanh_lt_abs_tanh.2 h)) fun r => by
      simpa [mul_comm] using integrable_tanh_pow_mul_add_gaussianReal 2 (√r) 0

/-- `𝔼 cosh⁻² (t z + a) = 1 - 𝔼 tanh² (t z + a)`. -/
theorem integral_one_sub_tanh_sq_mul_add_gaussianReal (t a : ℝ) :
    ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 =
      1 - ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 := by
  rw [integral_sub (integrable_const _) (integrable_tanh_pow_mul_add_gaussianReal 2 t a)]
  simp

/-- The segment between two points of a rectangle stays in the rectangle. -/
private theorem add_mul_sub_mem_Icc {x y l u s : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (hs : s ∈ Icc (0 : ℝ) 1) : x + s * (y - x) ∈ Icc l u := by
  have h := (convex_Icc l u).add_smul_sub_mem hx hy hs
  simpa using h

/-- **Lipschitz estimate for `𝔼 tanh (t z + a)`** on a rectangle `[l, u] × [0, τ]` of parameters
`(a, t)` on which `𝔼 cosh⁻² ≤ K₀` and `𝔼 |tanh| cosh⁻² ≤ K₁`. -/
theorem abs_integral_tanh_mul_add_gaussianReal_sub_le {l u τ K₀ K₁ : ℝ}
    (h₀ : ∀ a ∈ Icc l u, ∀ t ∈ Icc 0 τ,
      ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ K₀)
    (h₁ : ∀ a ∈ Icc l u, ∀ t ∈ Icc 0 τ,
      ∫ z, |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ K₁)
    {a a' t t' : ℝ} (ha : a ∈ Icc l u) (ha' : a' ∈ Icc l u) (ht : t ∈ Icc 0 τ)
    (ht' : t' ∈ Icc 0 τ) :
    |∫ z, Real.tanh (t' * z + a') ∂gaussianReal 0 1 -
      ∫ z, Real.tanh (t * z + a) ∂gaussianReal 0 1| ≤ K₀ * |a' - a| + 2 * τ * K₁ * |t' - t| := by
  have hnn (y : ℝ) : 0 ≤ 1 - Real.tanh y ^ 2 := by
    linarith [(abs_le.1 (Real.abs_tanh_sq_le_one y)).2]
  have hd (y : ℝ) := Real.hasDerivAt_deriv_tanh y
  rw [Real.deriv_tanh_eq] at hd
  refine norm_integral_comp_mul_add_gaussianReal_sub_le (k := 0) (C := 2)
    Real.hasDerivAt_tanh_one_sub_sq hd (fun y => ?_) (fun s hs => ?_) fun s hs => ?_
  · simpa [mul_assoc] using Real.abs_deriv_tanh_sq_le y
  · rw [Real.norm_of_nonneg (integral_nonneg fun z => hnn _)]
    exact h₀ _ (add_mul_sub_mem_Icc ha ha' hs) _ (add_mul_sub_mem_Icc ht ht' hs)
  · have hts := add_mul_sub_mem_Icc ht ht' hs
    set T := t + s * (t' - t)
    set A := a + s * (a' - a)
    have hK := h₁ A (add_mul_sub_mem_Icc ha ha' hs) T hts
    have hI : ‖∫ z, -(2 * Real.tanh (T * z + A) * (1 - Real.tanh (T * z + A) ^ 2))
        ∂gaussianReal 0 1‖ ≤ 2 * K₁ := by
      refine (norm_integral_le_integral_norm _).trans ((le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_left hK zero_le_two))
      rw [← integral_const_mul]
      congr 1
      funext z
      simp only [norm_neg, norm_mul, Real.norm_of_nonneg (hnn _), Real.norm_eq_abs, abs_two,
        mul_assoc]
    rw [norm_smul, Real.norm_of_nonneg hts.1]
    calc T * _ ≤ τ * (2 * K₁) := mul_le_mul hts.2 hI (norm_nonneg _) (hts.1.trans hts.2)
      _ = 2 * τ * K₁ := by ring

/-- **Lipschitz estimate for `𝔼 tanh² (t z + a)`** on a rectangle `[l, u] × [0, τ]` of parameters
`(a, t)` on which `𝔼 |tanh| cosh⁻² ≤ K₁` and `|𝔼 (tanh²)''| ≤ K₂`. -/
theorem abs_integral_tanh_sq_mul_add_gaussianReal_sub_le {l u τ K₁ K₂ : ℝ}
    (h₁ : ∀ a ∈ Icc l u, ∀ t ∈ Icc 0 τ,
      ∫ z, |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ K₁)
    (h₂ : ∀ a ∈ Icc l u, ∀ t ∈ Icc 0 τ, |∫ z, 2 * (1 - Real.tanh (t * z + a) ^ 2) *
      (1 - 3 * Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1| ≤ K₂)
    {a a' t t' : ℝ} (ha : a ∈ Icc l u) (ha' : a' ∈ Icc l u) (ht : t ∈ Icc 0 τ)
    (ht' : t' ∈ Icc 0 τ) :
    |∫ z, Real.tanh (t' * z + a') ^ 2 ∂gaussianReal 0 1 -
      ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1| ≤
      2 * K₁ * |a' - a| + τ * K₂ * |t' - t| := by
  have hnn (y : ℝ) : 0 ≤ 1 - Real.tanh y ^ 2 := by
    linarith [(abs_le.1 (Real.abs_tanh_sq_le_one y)).2]
  refine norm_integral_comp_mul_add_gaussianReal_sub_le (f := fun y => Real.tanh y ^ 2)
    (k := 0) (C := 2) Real.hasDerivAt_tanh_sq Real.hasDerivAt_tanh_sq_deriv (fun y => ?_)
    (fun s hs => ?_) fun s hs => ?_
  · simpa using Real.abs_tanh_sq_second_deriv_le y
  · have hK := h₁ _ (add_mul_sub_mem_Icc ha ha' hs) _ (add_mul_sub_mem_Icc ht ht' hs)
    refine (norm_integral_le_integral_norm _).trans ((le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_left hK zero_le_two))
    rw [← integral_const_mul]
    congr 1
    funext z
    simp only [norm_mul, Real.norm_of_nonneg (hnn _), Real.norm_eq_abs, abs_two, mul_assoc]
  · have hts := add_mul_sub_mem_Icc ht ht' hs
    rw [norm_smul, Real.norm_of_nonneg hts.1]
    exact mul_le_mul hts.2 (h₂ _ (add_mul_sub_mem_Icc ha ha' hs) _ hts) (norm_nonneg _)
      (hts.1.trans hts.2)

/-- The second derivative of `tanh²` averages to at most `4 𝔼 cosh⁻²`. -/
theorem abs_integral_tanh_sq_second_deriv_gaussianReal_le (t a : ℝ) :
    |∫ z, 2 * (1 - Real.tanh (t * z + a) ^ 2) * (1 - 3 * Real.tanh (t * z + a) ^ 2)
      ∂gaussianReal 0 1| ≤ 4 * ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).sub
    (integrable_tanh_pow_mul_add_gaussianReal 2 t a)).const_mul 4) (ae_of_all _ fun z => ?_)
  have h1 := (abs_le.1 (Real.abs_tanh_sq_le_one (t * z + a))).2
  have h0 := sq_nonneg (Real.tanh (t * z + a))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - Real.tanh _ ^ 2))]
  have h3 : |1 - 3 * Real.tanh (t * z + a) ^ 2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * (1 - Real.tanh (t * z + a) ^ 2))]

/-- The second derivative of `tanh²` averages to at most `2`. -/
theorem abs_integral_tanh_sq_second_deriv_gaussianReal_le_two (t a : ℝ) :
    |∫ z, 2 * (1 - Real.tanh (t * z + a) ^ 2) * (1 - 3 * Real.tanh (t * z + a) ^ 2)
      ∂gaussianReal 0 1| ≤ 2 := by
  have hp (z : ℝ) : ‖2 * (1 - Real.tanh (t * z + a) ^ 2) *
      (1 - 3 * Real.tanh (t * z + a) ^ 2)‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    exact Real.abs_tanh_sq_second_deriv_le (t * z + a)
  have h := norm_integral_le_of_ae_norm_le (μ := gaussianReal 0 1) (ae_of_all _ hp)
  rwa [Real.norm_eq_abs] at h

/-- `𝔼 |tanh| cosh⁻² ≤ 𝔼 cosh⁻²`. -/
theorem integral_abs_tanh_mul_one_sub_tanh_sq_gaussianReal_le_integral (t a : ℝ) :
    ∫ z, |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤
      ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 := by
  have h0 (z : ℝ) : 0 ≤ 1 - Real.tanh (t * z + a) ^ 2 :=
    sub_nonneg.2 (abs_le.1 (Real.abs_tanh_sq_le_one _)).2
  exact integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (h0 z))
    ((integrable_const _).sub (integrable_tanh_pow_mul_add_gaussianReal 2 t a))
    (ae_of_all _ fun z => mul_le_of_le_one_left (h0 z) (Real.abs_tanh_lt_one _).le)

/-- **Global Lipschitz estimates**: for standard deviations in `[0, τ]`, `𝔼 tanh (t z + a)` is
Lipschitz with constants `1` in `a` and `2 τ` in `t`, and `𝔼 tanh² (t z + a)` with constants `2`
and `2 τ`. -/
theorem abs_integral_tanh_pow_mul_add_gaussianReal_sub_le {τ a a' t t' : ℝ} (ht : t ∈ Icc 0 τ)
    (ht' : t' ∈ Icc 0 τ) :
    |∫ z, Real.tanh (t' * z + a') ∂gaussianReal 0 1 -
      ∫ z, Real.tanh (t * z + a) ∂gaussianReal 0 1| ≤ |a' - a| + 2 * τ * |t' - t| ∧
    |∫ z, Real.tanh (t' * z + a') ^ 2 ∂gaussianReal 0 1 -
      ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1| ≤ 2 * |a' - a| + 2 * τ * |t' - t| := by
  have h0 (b s : ℝ) : ∫ z, (1 - Real.tanh (s * z + b) ^ 2) ∂gaussianReal 0 1 ≤ 1 := by
    rw [integral_one_sub_tanh_sq_mul_add_gaussianReal]
    linarith [integral_nonneg (μ := gaussianReal 0 1) fun z => sq_nonneg (Real.tanh (s * z + b))]
  have h1 (b s : ℝ) := (integral_abs_tanh_mul_one_sub_tanh_sq_gaussianReal_le_integral s b).trans
    (h0 b s)
  have ha : a ∈ Icc (min a a') (max a a') := ⟨min_le_left _ _, le_max_left _ _⟩
  have ha' : a' ∈ Icc (min a a') (max a a') := ⟨min_le_right _ _, le_max_right _ _⟩
  have e1 := abs_integral_tanh_mul_add_gaussianReal_sub_le (fun b _ s _ => h0 b s)
    (fun b _ s _ => h1 b s) ha ha' ht ht'
  have e2 := abs_integral_tanh_sq_mul_add_gaussianReal_sub_le (fun b _ s _ => h1 b s)
    (fun b _ s _ => abs_integral_tanh_sq_second_deriv_gaussianReal_le_two s b) ha ha' ht ht'
  exact ⟨by linarith, by linarith⟩

/-- `𝔼 |tanh| cosh⁻² ≤ 𝔼 |tanh| ≤ 𝔼 tanh² / (2 m) + m / 2` for every `m > 0`. -/
theorem integral_abs_tanh_mul_one_sub_tanh_sq_gaussianReal_le {m : ℝ} (hm : 0 < m) (t a : ℝ) :
    ∫ z, |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤
      (∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1) / (2 * m) + m / 2 := by
  have hi := integrable_tanh_pow_mul_add_gaussianReal 2 t a
  have hp (z : ℝ) : |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ≤
      Real.tanh (t * z + a) ^ 2 / (2 * m) + m / 2 := by
    refine (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (sq_nonneg _))).trans ?_
    rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
    linarith [sq_abs (Real.tanh (t * z + a)), sq_nonneg (|Real.tanh (t * z + a)| - m)]
  calc _ ≤ ∫ z, (Real.tanh (t * z + a) ^ 2 / (2 * m) + m / 2) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (abs_nonneg _)
          (sub_nonneg.2 (abs_le.1 (Real.abs_tanh_sq_le_one _)).2))
          ((hi.div_const _).add (integrable_const _)) (ae_of_all _ hp)
    _ = _ := by
        rw [integral_add (hi.div_const _) (integrable_const _), integral_div]
        simp

/-- **`𝔼 tanh² (t z + a)` near the noiseless value**: its distance to `tanh² b` is at most
`2 |tanh b| |a - b| + t² + (a - b)²`. -/
theorem abs_integral_tanh_sq_mul_add_gaussianReal_sub_sq_le (t a b : ℝ) :
    |∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 - Real.tanh b ^ 2| ≤
      2 * |Real.tanh b| * |a - b| + (t ^ 2 + (a - b) ^ 2) := by
  have h := norm_integral_comp_mul_add_gaussianReal_sub_sub_smul_le Real.hasDerivAt_tanh_sq
    Real.hasDerivAt_tanh_sq_deriv Real.abs_tanh_sq_second_deriv_le t a b
  rw [Real.norm_eq_abs, smul_eq_mul, div_self two_ne_zero, one_mul] at h
  have h1 : |(a - b) * (2 * Real.tanh b * (1 - Real.tanh b ^ 2))| ≤
      2 * |Real.tanh b| * |a - b| := by
    rw [mul_comm]
    simp only [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (Real.abs_one_sub_tanh_sq_le b)) (abs_nonneg _)
  calc _ = |(∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 - Real.tanh b ^ 2 -
        (a - b) * (2 * Real.tanh b * (1 - Real.tanh b ^ 2))) +
        (a - b) * (2 * Real.tanh b * (1 - Real.tanh b ^ 2))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **Exponential smallness of `𝔼 cosh⁻² (t z + a)`.** If `0 ≤ x` and `t x ≤ a - c`, with
`0 ≤ t`, then the average is at most `4 e^{-2c} + e^{-x²/2}`: on `z ≥ -x` the argument is at least
`c`, and the event `z < -x` has probability at most `e^{-x²/2}`. -/
theorem integral_one_sub_tanh_sq_mul_add_gaussianReal_le {t a x c : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hc : t * x ≤ a - c) :
    ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤
      4 * Real.exp (-(2 * c)) + Real.exp (-(x ^ 2 / 2)) := by
  have hexp : Integrable (fun z => Real.exp (-x * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-x)
  have hp (z : ℝ) : 1 - Real.tanh (t * z + a) ^ 2 ≤
      4 * Real.exp (-(2 * c)) + Real.exp (-x ^ 2) * Real.exp (-x * z) := by
    rcases le_or_gt (-x) z with hz | hz
    · have hy : c ≤ t * z + a := by linarith [mul_le_mul_of_nonneg_left hz ht]
      have h1 : Real.exp (-(2 * (t * z + a))) ≤ Real.exp (-(2 * c)) :=
        Real.exp_le_exp.2 (by linarith)
      have h2 := (Real.one_sub_tanh_sq_le (t * z + a)).trans
        (by gcongr; exact le_abs_self _ : _ ≤ 4 * Real.exp (-(2 * (t * z + a))))
      have h3 : 0 ≤ Real.exp (-x ^ 2) * Real.exp (-x * z) := by positivity
      linarith
    · rw [← Real.exp_add]
      have h1 : (1 : ℝ) ≤ Real.exp (-x ^ 2 + -x * z) :=
        Real.one_le_exp (by nlinarith [mul_nonneg hx (by linarith : 0 ≤ -x - z)])
      have h2 := sq_nonneg (Real.tanh (t * z + a))
      have h3 := Real.exp_pos (-(2 * c))
      linarith
  calc _ ≤ ∫ z, (4 * Real.exp (-(2 * c)) + Real.exp (-x ^ 2) * Real.exp (-x * z))
        ∂gaussianReal 0 1 :=
        integral_mono ((integrable_const (1 : ℝ)).sub
          (integrable_tanh_pow_mul_add_gaussianReal 2 t a))
          ((integrable_const _).add (hexp.const_mul _)) hp
    _ = 4 * Real.exp (-(2 * c)) + Real.exp (-x ^ 2) * Real.exp ((-x) ^ 2 / 2) := by
        rw [integral_add (integrable_const _) (hexp.const_mul _),
          integral_const_mul (Real.exp (-x ^ 2)), integral_exp_mul_gaussianReal_zero_one]
        simp
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **The variance of `tanh (t z + a)` is positive** for `t ≠ 0`:
`(𝔼 tanh (t z + a))² < 𝔼 tanh² (t z + a)`. -/
theorem sq_integral_tanh_lt_integral_tanh_sq_gaussianReal {t : ℝ} (ht : t ≠ 0) (a : ℝ) :
    (∫ z, Real.tanh (t * z + a) ∂gaussianReal 0 1) ^ 2 <
      ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 := by
  set c := ∫ z, Real.tanh (t * z + a) ∂gaussianReal 0 1 with hc
  have h1 : Integrable (fun z => Real.tanh (t * z + a)) (gaussianReal 0 1) := by
    simpa using integrable_tanh_pow_mul_add_gaussianReal 1 t a
  have h2 := integrable_tanh_pow_mul_add_gaussianReal 2 t a
  have hsub : Integrable (fun z => Real.tanh (t * z + a) ^ 2 - 2 * c * Real.tanh (t * z + a))
      (gaussianReal 0 1) := h2.sub (h1.const_mul _)
  have hexp : (fun z => (Real.tanh (t * z + a) - c) ^ 2) =
      fun z => Real.tanh (t * z + a) ^ 2 - 2 * c * Real.tanh (t * z + a) + c ^ 2 := by
    funext z
    ring
  have hint : Integrable (fun z => (Real.tanh (t * z + a) - c) ^ 2) (gaussianReal 0 1) := by
    rw [hexp]
    exact hsub.add (integrable_const _)
  have hvar : ∫ z, (Real.tanh (t * z + a) - c) ^ 2 ∂gaussianReal 0 1 =
      ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 - c ^ 2 := by
    rw [hexp, integral_add hsub (integrable_const _), integral_sub h2 (h1.const_mul _)]
    simp only [integral_const_mul, ← hc, integral_const, probReal_univ, one_smul]
    ring
  have hcont : Continuous fun z => Real.tanh (t * z + a) :=
    Real.continuous_tanh.comp (by fun_prop)
  by_contra! hle
  have h0 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).1
    (le_antisymm (by linarith) (integral_nonneg fun z => sq_nonneg _))
  have h3 := (((hcont.sub continuous_const).pow 2).ae_eq_iff_eq (gaussianReal 0 1)
    continuous_const).1 h0
  have h4 (z : ℝ) : Real.tanh (t * z + a) = c := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (congrFun h3 z))
  have h5 := Real.tanh_strictMono.injective ((h4 0).trans (h4 1).symm)
  exact ht (by linarith)

end ProbabilityTheory
