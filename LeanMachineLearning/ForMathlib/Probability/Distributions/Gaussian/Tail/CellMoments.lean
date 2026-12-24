/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The first moments of the standard Gaussian law on an interval

With `φ` and `Φ` the density and the distribution function of the standard Gaussian law, the mass,
the first and the second moment on `(u, v]` are `Φ v - Φ u`, `φ u - φ v` and
`Φ v - Φ u + u φ u - v φ v`. This file also gives the moments about a point `c`, and the first
moment on a half-line `(-∞, u]`.

## Main results

* `setIntegral_Ioc_sub_gaussianReal`, `setIntegral_Ioc_sub_sq_gaussianReal`: the moments about `c`.
* `setIntegral_Iic_sub_gaussianReal`: the first moment about the endpoint of a left half-line.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

private theorem setIntegral_Ioc_eq_sub {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) {u v : ℝ}
    (huv : u ≤ v) : ∫ z in Ioc u v, f z ∂gaussianReal 0 1 =
      ∫ z in Ici u, f z ∂gaussianReal 0 1 - ∫ z in Ici v, f z ∂gaussianReal 0 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi hf.integrableOn (Ioi_subset_Ioi huv)]

/-- The first moment of the standard Gaussian law on `(u, v]`, about the point `c`. -/
theorem setIntegral_Ioc_sub_gaussianReal {u v : ℝ} (huv : u ≤ v) (c : ℝ) :
    ∫ z in Ioc u v, (z - c) ∂gaussianReal 0 1 =
      gaussianPDFReal 0 1 u - gaussianPDFReal 0 1 v -
        c * (cdf (gaussianReal 0 1) v - cdf (gaussianReal 0 1) u) := by
  have h1 : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  rw [integral_sub h1.integrableOn (integrable_const c), setIntegral_const, smul_eq_mul,
    Measure.measureReal_Ioc_eq_cdf_sub _ huv, setIntegral_Ioc_eq_sub h1 huv,
    setIntegral_Ici_id_gaussianReal, setIntegral_Ici_id_gaussianReal, mul_comm c]

/-- The second moment of the standard Gaussian law on `(u, v]`, about the point `c`. -/
theorem setIntegral_Ioc_sub_sq_gaussianReal {u v : ℝ} (huv : u ≤ v) (c : ℝ) :
    ∫ z in Ioc u v, (z - c) ^ 2 ∂gaussianReal 0 1 =
      (1 + c ^ 2) * (cdf (gaussianReal 0 1) v - cdf (gaussianReal 0 1) u) +
        (u * gaussianPDFReal 0 1 u - v * gaussianPDFReal 0 1 v) -
        2 * c * (gaussianPDFReal 0 1 u - gaussianPDFReal 0 1 v) := by
  have h1 : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h2 : Integrable (fun z : ℝ => z ^ 2 - 1) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 2).sub (integrable_const 1)
  have e (z : ℝ) : (z - c) ^ 2 = (z ^ 2 - 1) - 2 * c * (z - c) + (1 - c ^ 2) := by ring
  have h3 : Integrable (fun z : ℝ => 2 * c * (z - c)) (gaussianReal 0 1) :=
    (h1.sub (integrable_const c)).const_mul _
  have h4 : Integrable (fun z : ℝ => (z ^ 2 - 1) - 2 * c * (z - c)) (gaussianReal 0 1) := h2.sub h3
  simp_rw [e]
  rw [integral_add h4.integrableOn (integrable_const _), integral_sub h2.integrableOn
    h3.integrableOn, integral_const_mul, setIntegral_Ioc_sub_gaussianReal huv, setIntegral_const,
    smul_eq_mul, Measure.measureReal_Ioc_eq_cdf_sub _ huv, setIntegral_Ioc_eq_sub h2 huv,
    setIntegral_Ici_sq_sub_one_gaussianReal, setIntegral_Ici_sq_sub_one_gaussianReal]
  ring

/-- The first moment of the standard Gaussian law on `(-∞, u]`, about the endpoint `u`. -/
theorem setIntegral_Iic_sub_gaussianReal (u : ℝ) :
    ∫ z in Iic u, (z - u) ∂gaussianReal 0 1 =
      -gaussianPDFReal 0 1 u - u * cdf (gaussianReal 0 1) u := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h := integral_add_compl (measurableSet_Iic (a := u)) h1
  rw [compl_Iic, ← integral_Ici_eq_integral_Ioi, setIntegral_Ici_id_gaussianReal,
    integral_id_gaussianReal] at h
  rw [integral_sub h1.integrableOn (integrable_const u), setIntegral_const, smul_eq_mul,
    ← cdf_eq_real]
  linarith

end ProbabilityTheory
