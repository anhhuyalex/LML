/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Sines and cosines of Gaussian variables

The characteristic function of a Gaussian variable gives the means of its cosine and of its sine.
With the addition formulas, this gives the means of the products for two centered jointly Gaussian
variables: they are `exp (- v) cosh c` for the cosines and `exp (- v) sinh c` for the sines, where
`v` is the mean of the two variances and `c` is the covariance.

## Main results

* `ProbabilityTheory.HasGaussianLaw.integral_cos_and_integral_sin`
* `ProbabilityTheory.HasGaussianLaw.integral_cos_mul_cos_and_integral_sin_mul_sin`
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

end ProbabilityTheory
