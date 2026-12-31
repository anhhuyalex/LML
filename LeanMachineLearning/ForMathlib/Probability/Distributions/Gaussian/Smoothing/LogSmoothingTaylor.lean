/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAverageRatio
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Taylor estimates for the logarithm of a Gaussian average in the variances

For a positive function `f 0` whose derivatives `f 1, …, f 4` are bounded by a multiple of `f 0`,
let `A(q, v) = 𝔼_z log 𝔼_ξ f 0 (√q z + √v ξ)`. The function `A` has the gradient
`(½ (𝔼 a₂ - 𝔼 a₁²), ½ 𝔼 a₂)`, where `a_j` is the quotient of the Gaussian averages of `f j` and
`f 0` over `ξ`, and the remainder of the first order expansion is at most quadratic, with a
constant that depends only on the constant in the hypothesis. The points with `q = 0` or `v = 0`
are included.

## Main results

* `ProbabilityTheory.abs_integral_comp_sqrt_mul_gaussianReal_sub_le` and
  `ProbabilityTheory.abs_integral_comp_sqrt_mul_gaussianReal_sub_sub_le`: the expansion of
  `𝔼 F(√q z)` in `q` to order zero and one.
* `ProbabilityTheory.abs_integral_log_gaussian_average_sub_sub_le`: the expansion of `A`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-- If `|h' s| ≤ K s` between `√a` and `√b`, then `h` changes by at most `K |b - a| / 2`. -/
theorem abs_sub_le_of_abs_deriv_le_mul_sqrt {h h' : ℝ → ℝ} (hh : ∀ s, HasDerivAt h (h' s) s)
    {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : ∀ s ∈ uIcc (Real.sqrt a) (Real.sqrt b), |h' s| ≤ K * s) :
    |h (Real.sqrt b) - h (Real.sqrt a)| ≤ K / 2 * |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (by rwa [uIcc_comm]) (le_of_not_ge hab)
    rwa [abs_sub_comm, abs_sub_comm b]
  have hs := Real.sqrt_le_sqrt hab
  rw [uIcc_of_le hs] at hK
  have hsq (s : ℝ) : HasDerivAt (fun s : ℝ => K / 2 * s ^ 2) (K * s) s :=
    (((hasDerivAt_id s).pow 2).const_mul (K / 2)).congr_deriv (by simp; ring)
  have key (ε : ℝ) (hε : |ε| = 1) : K / 2 * a + ε * h (Real.sqrt a) ≤
      K / 2 * b + ε * h (Real.sqrt b) := by
    have hd (s : ℝ) : HasDerivAt (fun s => K / 2 * s ^ 2 + ε * h s) (K * s + ε * h' s) s :=
      (hsq s).add ((hh s).const_mul ε)
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc (Real.sqrt a) (Real.sqrt b))
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (fun s hs' => by
        rw [interior_Icc] at hs'
        have h1 := hK s (Ioo_subset_Icc_self hs')
        have h2 : |ε * h' s| ≤ K * s := by rwa [abs_mul, hε, one_mul]
        rw [(hd s).deriv]
        linarith only [neg_le_of_abs_le h2])
    simpa only [Real.sq_sqrt ha, Real.sq_sqrt hb] using
      hm (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hs
  have h1 := key 1 abs_one
  have h2 := key (-1) (by simp)
  rw [abs_of_nonneg (sub_nonneg.2 hab), abs_le]
  constructor <;> linarith only [h1, h2]

/-- If `h' s = s G(s)` and `G` changes by at most `K |s² - a|`, then the first order expansion of
`h (√b)` at `b = a` has the error `K / 2 (b - a)²`. -/
theorem abs_sub_sub_le_of_hasDerivAt_mul {h G : ℝ → ℝ} (hh : ∀ s, HasDerivAt h (s * G s) s)
    {K : ℝ} (hK0 : 0 ≤ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : ∀ s, 0 ≤ s → |G s - G (Real.sqrt a)| ≤ K * |s ^ 2 - a|) :
    |h (Real.sqrt b) - h (Real.sqrt a) - (b - a) / 2 * G (Real.sqrt a)| ≤
      K / 2 * (b - a) ^ 2 := by
  have hd (s : ℝ) : HasDerivAt (fun s => h s - s ^ 2 / 2 * G (Real.sqrt a))
      (s * G s - s * G (Real.sqrt a)) s :=
    (hh s).sub ((((hasDerivAt_id s).pow 2).div_const 2).mul_const _ |>.congr_deriv (by simp))
  have key := abs_sub_le_of_abs_deriv_le_mul_sqrt hd ha hb (K := K * |b - a|) fun s hs => by
    have hs0 : 0 ≤ s := (le_min (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)).trans hs.1
    have h2 : |s ^ 2 - a| ≤ |b - a| := by
      have h3 : s ^ 2 ∈ uIcc a b := by
        rcases le_total a b with hab | hab
        · rw [uIcc_of_le (Real.sqrt_le_sqrt hab)] at hs
          rw [uIcc_of_le hab]
          exact ⟨(Real.sqrt_le_left hs0).1 hs.1, (Real.le_sqrt hs0 hb).1 hs.2⟩
        · rw [uIcc_of_ge (Real.sqrt_le_sqrt hab)] at hs
          rw [uIcc_of_ge hab]
          exact ⟨(Real.sqrt_le_left hs0).1 hs.1, (Real.le_sqrt hs0 ha).1 hs.2⟩
      exact abs_sub_left_of_mem_uIcc h3
    rw [← mul_sub, abs_mul, abs_of_nonneg hs0, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hK s hs0).trans (mul_le_mul_of_nonneg_left h2 hK0)) hs0
  simp only [Real.sq_sqrt ha, Real.sq_sqrt hb] at key
  rw [show K / 2 * (b - a) ^ 2 = K * |b - a| / 2 * |b - a| by rw [← sq_abs]; ring]
  refine le_of_eq_of_le (congrArg _ ?_) key
  ring

/-- The mean of `F(√q z)` is Lipschitz in `q`, if `F''` is bounded. -/
theorem abs_integral_comp_sqrt_mul_gaussianReal_sub_le {F F' F'' : ℝ → ℝ} {C : ℝ}
    (hF : ∀ y, HasDerivAt F (F' y) y) (hF' : ∀ y, HasDerivAt F' (F'' y) y)
    (hC : ∀ y, |F'' y| ≤ C) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℝ) :
    |(∫ z, F (y + Real.sqrt b * z) ∂gaussianReal 0 1) -
      ∫ z, F (y + Real.sqrt a * z) ∂gaussianReal 0 1| ≤ C / 2 * |b - a| := by
  simp only [add_comm y]
  refine abs_sub_le_of_abs_deriv_le_mul_sqrt
    (hasDerivAt_integral_comp_affine_gaussianReal_of_bounded hF hF' hC y) ha hb fun s hs => ?_
  have hs0 : 0 ≤ s := (le_min (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)).trans hs.1
  rw [abs_mul, abs_of_nonneg hs0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hs0
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_ae_norm_le
    (μ := gaussianReal 0 1) (f := fun z => F'' (s * z + y)) (ae_of_all _ fun z => hC _)

/-- The first order expansion of the mean of `F(√q z)` in `q`, if `F''''` is bounded. -/
theorem abs_integral_comp_sqrt_mul_gaussianReal_sub_sub_le {F₀ F₁ F₂ F₃ F₄ : ℝ → ℝ} {B C : ℝ}
    (h₀ : ∀ y, HasDerivAt F₀ (F₁ y) y) (h₁ : ∀ y, HasDerivAt F₁ (F₂ y) y)
    (h₂ : ∀ y, HasDerivAt F₂ (F₃ y) y) (h₃ : ∀ y, HasDerivAt F₃ (F₄ y) y)
    (hB : ∀ y, |F₂ y| ≤ B) (hC : ∀ y, |F₄ y| ≤ C) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℝ) :
    |(∫ z, F₀ (y + Real.sqrt b * z) ∂gaussianReal 0 1) -
        (∫ z, F₀ (y + Real.sqrt a * z) ∂gaussianReal 0 1) -
        (b - a) / 2 * ∫ z, F₂ (y + Real.sqrt a * z) ∂gaussianReal 0 1| ≤ C / 4 * (b - a) ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h := abs_sub_sub_le_of_hasDerivAt_mul
    (hasDerivAt_integral_comp_affine_gaussianReal_of_bounded h₀ h₁ hB y) (K := C / 2)
    (by positivity) ha hb fun s hs0 => by
      have h1 := abs_integral_comp_sqrt_mul_gaussianReal_sub_le h₂ h₃ hC ha (sq_nonneg s) y
      simpa only [Real.sqrt_sq hs0, add_comm y] using h1
  simpa only [add_comm y, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using h

section LogAverage

/-- Bounds for the polynomials that occur as derivatives of the quotients `a 1`, `a 2`, …. -/
private theorem abs_ratio_polynomials_le {C x₁ x₂ x₃ x₄ : ℝ} (hC1 : 1 ≤ C) (h₁ : |x₁| ≤ C)
    (h₂ : |x₂| ≤ C) (h₃ : |x₃| ≤ C) (h₄ : |x₄| ≤ C) :
    |x₂ - x₁ ^ 2| ≤ 2 * C ^ 4 ∧
      |x₄ - 4 * (x₁ * x₃) - 3 * (x₂ * x₂) + 12 * (x₁ * x₁ * x₂) - 6 * (x₁ * x₁ * (x₁ * x₁))| ≤
        26 * C ^ 4 ∧
      |x₄ - 2 * (x₁ * x₃) - x₂ * x₂ + 2 * (x₁ * x₁ * x₂)| ≤ 6 * C ^ 4 ∧
      |2 * (x₂ * x₂) + 2 * (x₁ * x₃) - 10 * (x₁ * x₁ * x₂) + 6 * (x₁ * x₁ * (x₁ * x₁))| ≤
        20 * C ^ 4 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have p2 {x y : ℝ} {m n : ℕ} (hx : |x| ≤ C ^ m) (hy : |y| ≤ C ^ n) : |x * y| ≤ C ^ (m + n) := by
    rw [abs_mul, pow_add]
    exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have up {x : ℝ} {n : ℕ} (hn : n ≤ 4) (hx : |x| ≤ C ^ n) : -C ^ 4 ≤ x ∧ x ≤ C ^ 4 :=
    abs_le.1 (hx.trans (pow_le_pow_right₀ hC1 hn))
  rw [← pow_one C] at h₁ h₂ h₃ h₄
  have m1 := up (by norm_num) h₄
  have m2 := up (by norm_num) h₂
  have m3 := up (by norm_num) (p2 h₁ h₃)
  have m4 := up (by norm_num) (p2 h₂ h₂)
  have m5 := up (by norm_num) (p2 h₁ h₁)
  have m6 := up (by norm_num) (p2 (p2 h₁ h₁) h₂)
  have m7 := up le_rfl (p2 (p2 h₁ h₁) (p2 h₁ h₁))
  simp only [abs_le, pow_two x₁]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith only [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, m7.1,
      m7.2]

namespace IsLogBoundedDerivSeq

variable {f : ℕ → ℝ → ℝ} {B C : ℝ}

/-- The expansion of the mean of the logarithm in the variance of the point. -/
private theorem abs_integral_log_sub_sub_le (h : IsLogBoundedDerivSeq 4 f B C) (hC1 : 1 ≤ C)
    (s : ℝ) {q q' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    |(∫ z, Real.log (∫ ξ, f 0 (√q' * z + s * ξ) ∂gaussianReal 0 1) ∂gaussianReal 0 1) -
        (∫ z, Real.log (∫ ξ, f 0 (√q * z + s * ξ) ∂gaussianReal 0 1) ∂gaussianReal 0 1) -
        (q' - q) / 2 * ((∫ z, gaussianAverageRatio f 2 s (√q * z) ∂gaussianReal 0 1) -
          ∫ z, gaussianAverageRatio f 1 s (√q * z) ^ 2 ∂gaussianReal 0 1)| ≤
      26 * C ^ 4 / 4 * |q' - q| ^ 2 := by
  have d1 (y : ℝ) := h.hasDerivAt_ratio (j := 1) (by norm_num) s y
  have d2 (y : ℝ) := h.hasDerivAt_ratio (j := 2) (by norm_num) s y
  have d3 (y : ℝ) := h.hasDerivAt_ratio (j := 3) (by norm_num) s y
  have P (y : ℝ) := abs_ratio_polynomials_le hC1 (h.abs_ratio_le (j := 1) (by norm_num) s y)
    (h.abs_ratio_le (j := 2) (by norm_num) s y) (h.abs_ratio_le (j := 3) (by norm_num) s y)
    (h.abs_ratio_le (j := 4) le_rfl s y)
  rw [← integral_sub (h.integrable_ratio (by norm_num) _ _) (h.integrable_ratio_sq (by norm_num) _
    _), sq_abs]
  let a (j : ℕ) (y : ℝ) : ℝ := gaussianAverageRatio f j s y
  have e1 (y : ℝ) : HasDerivAt (a 1) (a 2 y - a 1 y ^ 2) y := (d1 y).congr_deriv (by ring)
  have e2 (y : ℝ) : HasDerivAt (fun y => a 2 y - a 1 y ^ 2)
      (a 3 y - 3 * (a 1 y * a 2 y) + 2 * a 1 y ^ 3) y :=
    ((d2 y).sub ((d1 y).pow 2)).congr_deriv (by simp only [a]; push_cast; ring)
  have e3 (y : ℝ) : HasDerivAt (fun y => a 3 y - 3 * (a 1 y * a 2 y) + 2 * a 1 y ^ 3)
      (a 4 y - 4 * (a 1 y * a 3 y) - 3 * (a 2 y * a 2 y) + 12 * (a 1 y * a 1 y * a 2 y) -
        6 * (a 1 y * a 1 y * (a 1 y * a 1 y))) y :=
    (((d3 y).sub (((d1 y).mul (d2 y)).const_mul 3)).add (((d1 y).pow 3).const_mul 2)).congr_deriv
      (by simp only [a]; push_cast; ring)
  simpa only [zero_add] using abs_integral_comp_sqrt_mul_gaussianReal_sub_sub_le
    (h.hasDerivAt_log s) e1 e2 e3 (fun y => (P y).1) (fun y => (P y).2.1) hq hq' 0

/-- The means of `a 2` and of `(a 1)²` are Lipschitz in the variance of the point. -/
private theorem abs_integral_ratio_sub_le (h : IsLogBoundedDerivSeq 4 f B C) (hC1 : 1 ≤ C)
    (s : ℝ) {q q' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    |(∫ z, gaussianAverageRatio f 2 s (√q' * z) ∂gaussianReal 0 1) -
        ∫ z, gaussianAverageRatio f 2 s (√q * z) ∂gaussianReal 0 1| ≤ 6 * C ^ 4 / 2 * |q' - q| ∧
      |(∫ z, gaussianAverageRatio f 1 s (√q' * z) ^ 2 ∂gaussianReal 0 1) -
        ∫ z, gaussianAverageRatio f 1 s (√q * z) ^ 2 ∂gaussianReal 0 1| ≤
          20 * C ^ 4 / 2 * |q' - q| := by
  have d1 (y : ℝ) := h.hasDerivAt_ratio (j := 1) (by norm_num) s y
  have d2 (y : ℝ) := h.hasDerivAt_ratio (j := 2) (by norm_num) s y
  have d3 (y : ℝ) := h.hasDerivAt_ratio (j := 3) (by norm_num) s y
  have P (y : ℝ) := abs_ratio_polynomials_le hC1 (h.abs_ratio_le (j := 1) (by norm_num) s y)
    (h.abs_ratio_le (j := 2) (by norm_num) s y) (h.abs_ratio_le (j := 3) (by norm_num) s y)
    (h.abs_ratio_le (j := 4) le_rfl s y)
  let a (j : ℕ) (y : ℝ) : ℝ := gaussianAverageRatio f j s y
  have f2 (y : ℝ) : HasDerivAt (fun y => a 3 y - a 2 y * a 1 y)
      (a 4 y - 2 * (a 1 y * a 3 y) - a 2 y * a 2 y + 2 * (a 1 y * a 1 y * a 2 y)) y :=
    ((d3 y).sub ((d2 y).mul (d1 y))).congr_deriv (by simp only [a]; ring)
  have g1 (y : ℝ) : HasDerivAt (fun y => a 1 y ^ 2) (2 * (a 1 y * a 2 y) - 2 * a 1 y ^ 3) y :=
    ((d1 y).pow 2).congr_deriv (by simp only [a]; push_cast; ring)
  have g2 (y : ℝ) : HasDerivAt (fun y => 2 * (a 1 y * a 2 y) - 2 * a 1 y ^ 3)
      (2 * (a 2 y * a 2 y) + 2 * (a 1 y * a 3 y) - 10 * (a 1 y * a 1 y * a 2 y) +
        6 * (a 1 y * a 1 y * (a 1 y * a 1 y))) y :=
    ((((d1 y).mul (d2 y)).const_mul 2).sub (((d1 y).pow 3).const_mul 2)).congr_deriv
      (by simp only [a]; push_cast; ring)
  constructor
  · simpa only [zero_add] using abs_integral_comp_sqrt_mul_gaussianReal_sub_le d2 f2
      (fun y => (P y).2.2.1) hq hq' 0
  · simpa only [zero_add] using abs_integral_comp_sqrt_mul_gaussianReal_sub_le g1 g2
      (fun y => (P y).2.2.2) hq hq' 0

/-- The quotient `a 2` is Lipschitz in the variance of the noise. -/
private theorem abs_ratio_two_sub_le (h : IsLogBoundedDerivSeq 4 f B C) (hC1 : 1 ≤ C) {v v' : ℝ}
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (y : ℝ) :
    |gaussianAverageRatio f 2 √v' y - gaussianAverageRatio f 2 √v y| ≤
      2 * C ^ 2 / 2 * |v' - v| := by
  refine abs_sub_le_of_abs_deriv_le_mul_sqrt (h := fun s => gaussianAverageRatio f 2 s y)
    (fun s => h.hasDerivAt_ratio_std (j := 2) le_rfl s y) hv hv' fun x hx => ?_
  have hx0 : 0 ≤ x := (le_min (Real.sqrt_nonneg v) (Real.sqrt_nonneg v')).trans hx.1
  have b2 := h.abs_ratio_le (j := 2) (by norm_num) x y
  have hC12 : C ≤ C ^ 2 := by simpa using pow_le_pow_right₀ hC1 (show 1 ≤ 2 by norm_num)
  rw [abs_mul, abs_of_nonneg hx0, mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) hx0
  have hb := mul_le_mul b2 b2 (abs_nonneg _) h.bound_nonneg
  rw [← abs_mul] at hb
  linarith only [h.abs_ratio_le (j := 4) le_rfl x y, hb, hC12]

/-- The square `(a 1)²` is Lipschitz in the variance of the noise. -/
private theorem abs_ratio_one_sq_sub_le (h : IsLogBoundedDerivSeq 4 f B C) (hC1 : 1 ≤ C)
    {v v' : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v') (y : ℝ) :
    |gaussianAverageRatio f 1 √v' y ^ 2 - gaussianAverageRatio f 1 √v y ^ 2| ≤
      4 * C ^ 3 / 2 * |v' - v| := by
  refine abs_sub_le_of_abs_deriv_le_mul_sqrt (h := fun s => gaussianAverageRatio f 1 s y ^ 2)
    (fun s => (h.hasDerivAt_ratio_std (j := 1) (by norm_num) s y).pow 2) hv hv' fun x hx => ?_
  have hx0 : 0 ≤ x := (le_min (Real.sqrt_nonneg v) (Real.sqrt_nonneg v')).trans hx.1
  have hC12 : C ≤ C ^ 2 := by simpa using pow_le_pow_right₀ hC1 (show 1 ≤ 2 by norm_num)
  have b1 := h.abs_ratio_le (j := 1) (by norm_num) x y
  have b2 := h.abs_ratio_le (j := 2) (by norm_num) x y
  have b3 := h.abs_ratio_le (j := 3) (by norm_num) x y
  have hb := mul_le_mul b1 b2 (abs_nonneg _) h.bound_nonneg
  rw [← abs_mul] at hb
  generalize gaussianAverageRatio f 1 x y = a₁ at *
  generalize gaussianAverageRatio f 2 x y = a₂ at *
  have h2 := mul_le_mul b1 ((abs_sub _ _).trans (add_le_add b3 hb)) (abs_nonneg _) h.bound_nonneg
  rw [← abs_mul] at h2
  have e : (2 : ℕ) * a₁ ^ (2 - 1) * (x * (gaussianAverageRatio f (1 + 2) x y - a₁ * a₂)) =
      2 * (a₁ * (gaussianAverageRatio f 3 x y - a₁ * a₂)) * x := by push_cast; ring
  rw [e, abs_mul, abs_of_nonneg hx0]
  refine mul_le_mul_of_nonneg_right ?_ hx0
  rw [abs_mul, abs_two]
  linarith only [h2, mul_le_mul_of_nonneg_left hC12 h.bound_nonneg]

/-- The expansion of the logarithm of the smoothed weight in the variance of the noise. -/
private theorem abs_log_sub_sub_le (h : IsLogBoundedDerivSeq 4 f B C) (hC1 : 1 ≤ C) {v v' : ℝ}
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (y : ℝ) :
    |Real.log (∫ ξ, f 0 (y + √v' * ξ) ∂gaussianReal 0 1) -
        Real.log (∫ ξ, f 0 (y + √v * ξ) ∂gaussianReal 0 1) -
        (v' - v) / 2 * gaussianAverageRatio f 2 √v y| ≤ C ^ 2 / 2 * (v' - v) ^ 2 :=
  abs_sub_sub_le_of_hasDerivAt_mul
    (h := fun s => Real.log (∫ ξ, f 0 (y + s * ξ) ∂gaussianReal 0 1))
    (G := fun s => gaussianAverageRatio f 2 s y) (fun s => h.hasDerivAt_log_std (by norm_num) s y)
    (by positivity) hv hv' fun s hs => by
      simpa only [Real.sqrt_sq hs, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using
        h.abs_ratio_two_sub_le hC1 hv (sq_nonneg s) y

end IsLogBoundedDerivSeq

/-- Two functions at distance at most `c` have integrals at distance at most `c`. -/
private theorem abs_integral_sub_integral_le_of_abs_sub_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {F G : ℝ → ℝ} {c : ℝ} (hF : Integrable F P) (hG : Integrable G P)
    (h : ∀ z, |F z - G z| ≤ c) : |(∫ z, F z ∂P) - ∫ z, G z ∂P| ≤ c := by
  simpa using norm_integral_sub_integral_le_of_norm_sub_le hF hG (integrable_const c)
    (ae_of_all _ h)

/-- The combination of the expansions in the two variances. Here `x = q' - q`, `y = v' - v`, the
values `A'`, `A₁`, `A` are taken at `(q', v')`, `(q', v)`, `(q, v)`, and `b'`, `b` are the values of
`RBar` at `(q', v)` and `(q, v)`. -/
private theorem abs_sub_sub_le_of_two_steps {A' A₁ A b' b r x y K K₂ : ℝ} (hK₂ : K₂ ≤ K)
    (hK : 0 ≤ K)
    (h₁ : |A₁ - A - x / 2 * (b - r)| ≤ 26 * K / 4 * |x| ^ 2) (h₂ : |b' - b| ≤ 6 * K / 2 * |x|)
    (h₃ : |A' - A₁ - y / 2 * b'| ≤ K₂ / 2 * y ^ 2) :
    |A' - A - (y / 2 * b + x / 2 * (b - r))| ≤ 30 * K * (|x| + |y|) ^ 2 := by
  have w1 : |y / 2 * (b' - b)| ≤ |y| / 2 * (6 * K / 2 * |x|) := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have w2 : K₂ / 2 * y ^ 2 ≤ K / 2 * |y| ^ 2 := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith only [hK₂]) (sq_nonneg _)
  have w4 : 0 ≤ K * (|x| * |y|) := by positivity
  have w5 : 0 ≤ K * |x| ^ 2 := by positivity
  have w6 : 0 ≤ K * |y| ^ 2 := by positivity
  have t1 := abs_le.1 (h₃.trans w2)
  have t2 := abs_le.1 w1
  have t3 := abs_le.1 h₁
  rw [abs_le]
  constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, w4, w5, w6]

/-- **First order expansion of `A(q, v) = 𝔼_z log 𝔼_ξ f 0 (√q z + √v ξ)`.** If `f 0 > 0` is bounded
and the derivatives `f 1, …, f 4` are at most `C f 0`, then with `R(q, v) = 𝔼 a₁²` and
`RBar(q, v) = 𝔼 a₂` the function `A` has the gradient `(½ (RBar - R), ½ RBar)`, the remainder is at
most `30 C⁴ (|q' - q| + |v' - v|)²`, and `R` and `RBar` are Lipschitz. The variances can be zero. -/
theorem abs_integral_log_gaussian_average_sub_sub_le {f : ℕ → ℝ → ℝ} {B C : ℝ} (hC1 : 1 ≤ C)
    (h : IsLogBoundedDerivSeq 4 f B C) {A R RBar : ℝ → ℝ → ℝ}
    (hA : ∀ q v, A q v = ∫ z, Real.log (∫ ξ, f 0 (√q * z + √v * ξ) ∂gaussianReal 0 1)
      ∂gaussianReal 0 1)
    (hR : ∀ q v, R q v = ∫ z, gaussianAverageRatio f 1 √v (√q * z) ^ 2 ∂gaussianReal 0 1)
    (hRBar : ∀ q v, RBar q v = ∫ z, gaussianAverageRatio f 2 √v (√q * z) ∂gaussianReal 0 1)
    {q q' v v' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (hv : 0 ≤ v) (hv' : 0 ≤ v') :
    |A q' v' - A q v - ((v' - v) / 2 * RBar q v + (q' - q) / 2 * (RBar q v - R q v))| ≤
        30 * C ^ 4 * (|q' - q| + |v' - v|) ^ 2 ∧
      |R q' v' - R q v| ≤ 30 * C ^ 4 * (|q' - q| + |v' - v|) ∧
      |RBar q' v' - RBar q v| ≤ 30 * C ^ 4 * (|q' - q| + |v' - v|) := by
  have hC2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by norm_num)
  have hC3 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by norm_num)
  have hC4 : 0 ≤ C ^ 4 := by positivity
  have z1 := h.abs_integral_log_sub_sub_le hC1 √v hq hq'
  obtain ⟨z2, z3⟩ := h.abs_integral_ratio_sub_le hC1 √v hq hq'
  have y1 := abs_integral_sub_integral_le_of_abs_sub_le (P := gaussianReal 0 1)
    ((h.integrable_log √v' √q').sub (h.integrable_log √v √q'))
    ((h.integrable_ratio (j := 2) (by norm_num) √v √q').const_mul ((v' - v) / 2))
    fun z => h.abs_log_sub_sub_le hC1 hv hv' (√q' * z)
  simp only [Pi.sub_apply] at y1
  rw [integral_sub (h.integrable_log _ _) (h.integrable_log _ _), integral_const_mul] at y1
  have y2 := abs_integral_sub_integral_le_of_abs_sub_le (P := gaussianReal 0 1)
    (h.integrable_ratio (j := 2) (by norm_num) √v' √q')
    (h.integrable_ratio (j := 2) (by norm_num) √v √q')
    fun z => h.abs_ratio_two_sub_le hC1 hv hv' (√q' * z)
  have y3 := abs_integral_sub_integral_le_of_abs_sub_le (P := gaussianReal 0 1)
    (h.integrable_ratio_sq (j := 1) (by norm_num) √v' √q')
    (h.integrable_ratio_sq (j := 1) (by norm_num) √v √q')
    fun z => h.abs_ratio_one_sq_sub_le hC1 hv hv' (√q' * z)
  have p1 := mul_nonneg hC4 (abs_nonneg (q' - q))
  have p2 := mul_nonneg hC4 (abs_nonneg (v' - v))
  simp only [hA, hR, hRBar]
  refine ⟨abs_sub_sub_le_of_two_steps hC2 hC4 z1 z2 y1, ?_, ?_⟩
  · refine (abs_sub_le _ _ _).trans ((add_le_add y3 z3).trans ?_)
    linarith only [p1, p2, mul_le_mul_of_nonneg_right hC3 (abs_nonneg (v' - v))]
  · refine (abs_sub_le _ _ _).trans ((add_le_add y2 z2).trans ?_)
    linarith only [p1, p2, mul_le_mul_of_nonneg_right hC2 (abs_nonneg (v' - v))]

end LogAverage

end ProbabilityTheory
