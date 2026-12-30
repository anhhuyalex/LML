/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Sines and cosines of Gaussian variables

The characteristic function of a Gaussian variable gives the means of its cosine and of its sine.
With the addition formulas, this gives the means of the products for two centered jointly Gaussian
variables: they are `exp (- v) cosh c` for the cosines and `exp (- v) sinh c` for the sines, where
`v` is the mean of the two variances and `c` is the covariance.

## Main results

* `ProbabilityTheory.HasGaussianLaw.integral_cos_and_integral_sin`
* `ProbabilityTheory.HasGaussianLaw.integral_cos_mul_cos_and_integral_sin_mul_sin`
* `ProbabilityTheory.integral_cos_and_integral_sin_add_mul_gaussianReal` and
  `ProbabilityTheory.integral_cos_mul_cos_and_sin_mul_sin_and_sin_mul_cos_gaussianReal`: the case of
  multiples of one standard Gaussian variable.
* `ProbabilityTheory.integral_cos_mul_cos_and_sin_mul_sin_gaussianReal_correlated`: the means of
  `cos (a X) cos (b Y)` and `sin (a X) sin (b Y)` for standard Gaussian variables with the
  covariance `r`.
* `ProbabilityTheory.integral_sin_add_cos_mul_sin_add_cos_gaussianReal`: the mean of
  `(sin (a X) + cos (a X)) (sin (a Y) + cos (a Y))` is `exp (a² (r - 1))` for standard Gaussian
  variables with the covariance `r`.
* `ProbabilityTheory.integral_sq_sin_add_cos_add_cos_gaussianReal`: the second moment of a sum of
  a sine and two cosines.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

/-- **Means of the cosine and the sine of a Gaussian variable:**
`𝔼 cos X = exp (- Var X / 2) cos 𝔼 X` and `𝔼 sin X = exp (- Var X / 2) sin 𝔼 X`. -/
theorem HasGaussianLaw.integral_cos_and_integral_sin (hX : HasGaussianLaw X P) :
    ∫ ω, Real.cos (X ω) ∂P = Real.exp (-Var[X; P] / 2) * Real.cos P[X] ∧
      ∫ ω, Real.sin (X ω) ∂P = Real.exp (-Var[X; P] / 2) * Real.sin P[X] := by
  have := hX.isProbabilityMeasure
  have h := hX.charFun_map_eq (1 : ℝ)
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)] at h
  simp only [Complex.ofReal_one, one_mul, RCLike.inner_apply, conj_trivial, mul_one] at h
  have hi : Integrable (fun ω => Complex.exp (X ω * Complex.I)) P :=
    .of_bound (by have := hX.aemeasurable; fun_prop) 1 (ae_of_all _ fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [← RCLike.re_eq_complex_re, ← integral_re hi] at hre
  rw [← RCLike.im_eq_complex_im, ← integral_im hi] at him
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at hre him
  rw [hre, him, Complex.exp_re, Complex.exp_im]
  constructor <;> simp [neg_div]

/-- **Products of sines and of cosines of two centered jointly Gaussian variables:** with
`v = (Var X + Var Y) / 2`, `𝔼 cos X cos Y = exp (- v) cosh cov(X, Y)` and
`𝔼 sin X sin Y = exp (- v) sinh cov(X, Y)`. -/
theorem HasGaussianLaw.integral_cos_mul_cos_and_integral_sin_mul_sin
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (hX : P[X] = 0) (hY : P[Y] = 0) :
    ∫ ω, Real.cos (X ω) * Real.cos (Y ω) ∂P =
        Real.exp (-(Var[X; P] + Var[Y; P]) / 2) * Real.cosh cov[X, Y; P] ∧
      ∫ ω, Real.sin (X ω) * Real.sin (Y ω) ∂P =
        Real.exp (-(Var[X; P] + Var[Y; P]) / 2) * Real.sinh cov[X, Y; P] := by
  have := hXY.isProbabilityMeasure
  have hXm := hXY.fst.memLp_two
  have hYm := hXY.snd.memLp_two
  have hadd : HasGaussianLaw (fun ω => X ω + Y ω) P := hXY.add
  have hsub : HasGaussianLaw (fun ω => X ω - Y ω) P := hXY.sub
  have h1 := hadd.integral_cos_and_integral_sin.1
  have h2 := hsub.integral_cos_and_integral_sin.1
  have hi {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) : Integrable (fun ω => Real.cos (Z ω)) P :=
    .of_bound (by have := hZ.aemeasurable; fun_prop) 1
      (ae_of_all _ fun ω => Real.abs_cos_le_one _)
  have h3 : P[fun ω => X ω + Y ω] = 0 := by
    rw [integral_add (hXm.integrable one_le_two) (hYm.integrable one_le_two), hX, hY, add_zero]
  have h4 : P[fun ω => X ω - Y ω] = 0 := by
    rw [integral_sub (hXm.integrable one_le_two) (hYm.integrable one_le_two), hX, hY, sub_zero]
  rw [h3, variance_fun_add hXm hYm, Real.cos_zero, mul_one] at h1
  rw [h4, variance_fun_sub hXm hYm, Real.cos_zero, mul_one] at h2
  have hc (ω : Ω) : Real.cos (X ω) * Real.cos (Y ω) =
      (Real.cos (X ω - Y ω) + Real.cos (X ω + Y ω)) / 2 := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hs (ω : Ω) : Real.sin (X ω) * Real.sin (Y ω) =
      (Real.cos (X ω - Y ω) - Real.cos (X ω + Y ω)) / 2 := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have e1 : Real.exp (-(Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P]) / 2) =
      Real.exp (-(Var[X; P] + Var[Y; P]) / 2) * Real.exp (-cov[X, Y; P]) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(Var[X; P] - 2 * cov[X, Y; P] + Var[Y; P]) / 2) =
      Real.exp (-(Var[X; P] + Var[Y; P]) / 2) * Real.exp cov[X, Y; P] := by
    rw [← Real.exp_add]; ring_nf
  simp only [hc, hs, integral_div]
  rw [integral_add (hi hsub) (hi hadd), integral_sub (hi hsub) (hi hadd)]
  simp only [h1, h2, e1, e2, Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

/-- **Means of the cosine and the sine of `a + b Z`** for a standard Gaussian variable `Z`. -/
theorem integral_cos_and_integral_sin_add_mul_gaussianReal (a b : ℝ) :
    ∫ z, Real.cos (a + b * z) ∂gaussianReal 0 1 = Real.exp (-b ^ 2 / 2) * Real.cos a ∧
      ∫ z, Real.sin (a + b * z) ∂gaussianReal 0 1 = Real.exp (-b ^ 2 / 2) * Real.sin a := by
  have h := gaussianReal_const_add (gaussianReal_const_mul (.id (μ := gaussianReal 0 1)) b) a
  have h1 := h.hasGaussianLaw.integral_cos_and_integral_sin
  rw [h.integral_eq, h.variance_eq] at h1
  simpa using h1

/-- **Means of the cosine and the sine of `a Z + b Z'`** for independent standard Gaussian variables
`Z` and `Z'`. -/
theorem integral_cos_and_integral_sin_mul_add_mul_gaussianReal (a b : ℝ) :
    ∫ z : ℝ × ℝ, Real.cos (a * z.1 + b * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        Real.exp (-(a ^ 2 + b ^ 2) / 2) ∧
      ∫ z : ℝ × ℝ, Real.sin (a * z.1 + b * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        0 := by
  have h1 (x : ℝ) := integral_cos_and_integral_sin_add_mul_gaussianReal (a * x) b
  have h2 := integral_cos_and_integral_sin_add_mul_gaussianReal 0 a
  simp only [zero_add, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h2
  rw [integral_prod _ (.of_bound (by fun_prop) 1 (ae_of_all _ fun z => Real.abs_cos_le_one _)),
    integral_prod _ (.of_bound (by fun_prop) 1 (ae_of_all _ fun z => Real.abs_sin_le_one _))]
  simp only [fun x => (h1 x).1, fun x => (h1 x).2, integral_const_mul, h2, mul_zero, and_true]
  rw [← Real.exp_add]
  ring_nf

/-- **Cosines and sines at two correlated Gaussian variables.** For standard Gaussian variables `X`
and `Y` with the covariance `r`, the mean of `cos (a X) cos (b Y)` is
`exp (- (a² + b²) / 2) cosh (a b r)`, and the mean of `sin (a X) sin (b Y)` is
`exp (- (a² + b²) / 2) sinh (a b r)`. -/
theorem integral_cos_mul_cos_and_sin_mul_sin_gaussianReal_correlated (a b : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ z : ℝ × ℝ, Real.cos (a * z.1) * Real.cos (b * (r * z.1 + √(1 - r ^ 2) * z.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
          Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.cosh (a * b * r) ∧
      ∫ z : ℝ × ℝ, Real.sin (a * z.1) * Real.sin (b * (r * z.1 + √(1 - r ^ 2) * z.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
          Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.sinh (a * b * r) := by
  have hs : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith [hr.1, hr.2])
  have h (b c : ℝ) := (integral_cos_and_integral_sin_mul_add_mul_gaussianReal b c).1
  have hi (b c : ℝ) : Integrable (fun z : ℝ × ℝ => Real.cos (b * z.1 + c * z.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun z => Real.abs_cos_le_one _)
  have h1 (z : ℝ × ℝ) : (a - b * r) * z.1 + -(b * √(1 - r ^ 2)) * z.2 =
      a * z.1 - b * (r * z.1 + √(1 - r ^ 2) * z.2) := by ring
  have h2 (z : ℝ × ℝ) : (a + b * r) * z.1 + b * √(1 - r ^ 2) * z.2 =
      a * z.1 + b * (r * z.1 + √(1 - r ^ 2) * z.2) := by ring
  have e1 : -((a - b * r) ^ 2 + (-(b * √(1 - r ^ 2))) ^ 2) / 2 =
      -(a ^ 2 + b ^ 2) / 2 + a * b * r := by
    linear_combination -(b ^ 2 / 2) * hs
  have e2 : -((a + b * r) ^ 2 + (b * √(1 - r ^ 2)) ^ 2) / 2 =
      -(a ^ 2 + b ^ 2) / 2 + -(a * b * r) := by
    linear_combination -(b ^ 2 / 2) * hs
  constructor
  · have e (z : ℝ × ℝ) : Real.cos (a * z.1) * Real.cos (b * (r * z.1 + √(1 - r ^ 2) * z.2)) =
        1 / 2 * (Real.cos ((a - b * r) * z.1 + -(b * √(1 - r ^ 2)) * z.2) +
          Real.cos ((a + b * r) * z.1 + b * √(1 - r ^ 2) * z.2)) := by
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    simp only [e]
    rw [integral_const_mul, integral_add (hi _ _) (hi _ _), h, h]
    simp only [e1, e2, Real.cosh_eq, Real.exp_add]
    ring
  · have e (z : ℝ × ℝ) : Real.sin (a * z.1) * Real.sin (b * (r * z.1 + √(1 - r ^ 2) * z.2)) =
        1 / 2 * (Real.cos ((a - b * r) * z.1 + -(b * √(1 - r ^ 2)) * z.2) -
          Real.cos ((a + b * r) * z.1 + b * √(1 - r ^ 2) * z.2)) := by
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    simp only [e]
    rw [integral_const_mul, integral_sub (hi _ _) (hi _ _), h, h]
    simp only [e1, e2, Real.sinh_eq, Real.exp_add]
    ring

/-- **The function `sin (a x) + cos (a x)` at two correlated Gaussian variables.** For standard
Gaussian variables `X` and `Y` with the covariance `r`, the mean of the product of the values is
`exp (a² (r - 1))`. -/
theorem integral_sin_add_cos_mul_sin_add_cos_gaussianReal (a : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ z : ℝ × ℝ, (Real.sin (a * z.1) + Real.cos (a * z.1)) *
        (Real.sin (a * (r * z.1 + √(1 - r ^ 2) * z.2)) +
          Real.cos (a * (r * z.1 + √(1 - r ^ 2) * z.2)))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = Real.exp (a ^ 2 * (r - 1)) := by
  have hs : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith [hr.1, hr.2])
  have e (z : ℝ × ℝ) : (Real.sin (a * z.1) + Real.cos (a * z.1)) *
      (Real.sin (a * (r * z.1 + √(1 - r ^ 2) * z.2)) +
        Real.cos (a * (r * z.1 + √(1 - r ^ 2) * z.2))) =
      Real.cos (a * (1 - r) * z.1 + -(a * √(1 - r ^ 2)) * z.2) +
        Real.sin (a * (1 + r) * z.1 + a * √(1 - r ^ 2) * z.2) := by
    rw [show a * (1 - r) * z.1 + -(a * √(1 - r ^ 2)) * z.2 =
        a * z.1 - a * (r * z.1 + √(1 - r ^ 2) * z.2) by ring,
      show a * (1 + r) * z.1 + a * √(1 - r ^ 2) * z.2 =
        a * z.1 + a * (r * z.1 + √(1 - r ^ 2) * z.2) by ring, Real.cos_sub, Real.sin_add]
    ring
  simp only [e]
  rw [integral_add (.of_bound (by fun_prop) 1 (ae_of_all _ fun z => Real.abs_cos_le_one _))
    (.of_bound (by fun_prop) 1 (ae_of_all _ fun z => Real.abs_sin_le_one _))]
  simp only [integral_cos_and_integral_sin_mul_add_mul_gaussianReal, add_zero, neg_sq, mul_pow, hs]
  ring_nf

/-- **Products of sines and cosines of two multiples of a standard Gaussian variable** `Z`:
`𝔼 cos (a Z) cos (b Z) = exp (-(a² + b²) / 2) cosh (a b)`,
`𝔼 sin (a Z) sin (b Z) = exp (-(a² + b²) / 2) sinh (a b)` and `𝔼 sin (a Z) cos (b Z) = 0`. -/
theorem integral_cos_mul_cos_and_sin_mul_sin_and_sin_mul_cos_gaussianReal (a b : ℝ) :
    ∫ z, Real.cos (a * z) * Real.cos (b * z) ∂gaussianReal 0 1 =
        Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.cosh (a * b) ∧
      ∫ z, Real.sin (a * z) * Real.sin (b * z) ∂gaussianReal 0 1 =
        Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.sinh (a * b) ∧
      ∫ z, Real.sin (a * z) * Real.cos (b * z) ∂gaussianReal 0 1 = 0 := by
  have hp : HasGaussianLaw (fun z : ℝ => (a * z, b * z)) (gaussianReal 0 1) := by
    have h : HasGaussianLaw (fun z : ℝ => z) (gaussianReal 0 1) :=
      (HasLaw.id (μ := gaussianReal 0 1)).hasGaussianLaw
    exact h.map_fun ((ContinuousLinearMap.lsmul ℝ ℝ a).prod (ContinuousLinearMap.lsmul ℝ ℝ b))
  have hm (c : ℝ) : ∫ z, c * z ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have h := hp.integral_cos_mul_cos_and_integral_sin_mul_sin (hm a) (hm b)
  have hv : Var[fun z : ℝ => z; gaussianReal 0 1] = 1 := by simp
  have hva (c : ℝ) : Var[fun z => c * z; gaussianReal 0 1] = c ^ 2 := by
    rw [variance_const_mul, hv, mul_one]
  have hc : cov[fun z => a * z, fun z => b * z; gaussianReal 0 1] = a * b := by
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self (by fun_prop)]
    rw [hv, mul_one]
  rw [hva, hva, hc] at h
  exact ⟨h.1, h.2, integral_eq_zero_of_odd (ae_of_all _ fun z => by
    simp only [mul_neg, Real.sin_neg, Real.cos_neg, neg_mul])⟩

/-- **The second moment of a trigonometric sum** `p sin (a Z) + q cos (a Z) + r cos (b Z)` of a
standard Gaussian variable `Z`. -/
theorem integral_sq_sin_add_cos_add_cos_gaussianReal (p q r a b : ℝ) :
    ∫ z, (p * Real.sin (a * z) + q * Real.cos (a * z) + r * Real.cos (b * z)) ^ 2
        ∂gaussianReal 0 1 =
      Real.exp (-a ^ 2) * (p ^ 2 * Real.sinh (a ^ 2) + q ^ 2 * Real.cosh (a ^ 2)) +
        2 * q * r * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.cosh (a * b)) +
        r ^ 2 * (Real.exp (-b ^ 2) * Real.cosh (b ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := integral_cos_mul_cos_and_sin_mul_sin_and_sin_mul_cos_gaussianReal a a
  obtain ⟨h4, -, h5⟩ := integral_cos_mul_cos_and_sin_mul_sin_and_sin_mul_cos_gaussianReal a b
  have h6 := (integral_cos_mul_cos_and_sin_mul_sin_and_sin_mul_cos_gaussianReal b b).1
  have e (c : ℝ) : -(c ^ 2 + c ^ 2) / 2 = -c ^ 2 := by ring
  rw [e, ← sq] at h1 h2 h6
  have hi {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h) (hg1 : ∀ z, |g z| ≤ 1)
      (hh1 : ∀ z, |h z| ≤ 1) (c : ℝ) : Integrable (fun z => c * (g z * h z)) (gaussianReal 0 1) :=
    .const_mul (.of_bound (hg.mul hh).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_mul (hg1 z) (hh1 z) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))) c
  have hs1 (c : ℝ) (z : ℝ) := Real.abs_sin_le_one (c * z)
  have hc1 (c : ℝ) (z : ℝ) := Real.abs_cos_le_one (c * z)
  have hsm (c : ℝ) : Measurable fun z => Real.sin (c * z) := by fun_prop
  have hcm (c : ℝ) : Measurable fun z => Real.cos (c * z) := by fun_prop
  have j1 := hi (hsm a) (hsm a) (hs1 a) (hs1 a) (p ^ 2)
  have j2 := hi (hcm a) (hcm a) (hc1 a) (hc1 a) (q ^ 2)
  have j3 := hi (hcm b) (hcm b) (hc1 b) (hc1 b) (r ^ 2)
  have j4 := hi (hsm a) (hcm a) (hs1 a) (hc1 a) (2 * p * q)
  have j5 := hi (hsm a) (hcm b) (hs1 a) (hc1 b) (2 * p * r)
  have j6 := hi (hcm a) (hcm b) (hc1 a) (hc1 b) (2 * q * r)
  have hsum : ∀ z, (p * Real.sin (a * z) + q * Real.cos (a * z) + r * Real.cos (b * z)) ^ 2 =
      p ^ 2 * (Real.sin (a * z) * Real.sin (a * z)) +
      (q ^ 2 * (Real.cos (a * z) * Real.cos (a * z)) +
      (r ^ 2 * (Real.cos (b * z) * Real.cos (b * z)) +
      (2 * p * q * (Real.sin (a * z) * Real.cos (a * z)) +
      (2 * p * r * (Real.sin (a * z) * Real.cos (b * z)) +
      2 * q * r * (Real.cos (a * z) * Real.cos (b * z)))))) := fun z => by ring
  simp only [hsum]
  have k5 := j5.fun_add j6
  have k4 := j4.fun_add k5
  have k3 := j3.fun_add k4
  simp only [integral_add j1 (j2.fun_add k3), integral_add j2 k3, integral_add j3 k4,
    integral_add j4 k5, integral_add j5 j6]
  simp only [integral_const_mul, h1, h2, h3, h4, h5, h6]
  ring

end ProbabilityTheory
