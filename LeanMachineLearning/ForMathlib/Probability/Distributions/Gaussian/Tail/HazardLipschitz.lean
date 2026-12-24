/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Cdf

/-!
# Lipschitz bounds for the hazard rate of the standard Gaussian law

The hazard rate `λ x = φ x / (1 - Φ x)` has its derivative in `(0, 1)`. Hence `λ` and `λ - id` are
both Lipschitz with constant `1`. The file also records the first two derivatives of `log Φ`:
they are `λ (-x)` and `-λ (-x) (λ (-x) + x)`.

## Main results

* `abs_gaussianHazard_sub_le`, `abs_gaussianHazard_sub_self_sub_le`: the two Lipschitz bounds.
* `hasDerivAt_log_cdf_affine`, `hasDerivAt_gaussianHazard_affine`: the derivatives along a line.
* `integrable_log_cdf_affine_gaussianReal`: `log Φ (a z + b)` is integrable for a standard Gaussian
  `z`.
-/

public section

open MeasureTheory Set TauCeti.Probability

namespace ProbabilityTheory

/-- The hazard rate of the standard Gaussian law is Lipschitz with constant `1`. -/
theorem abs_gaussianHazard_sub_le (x y : ℝ) :
    |gaussianHazard x - gaussianHazard y| ≤ |x - y| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun t _ => (hasDerivAt_gaussianHazard t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_of_nonneg (gaussianHazard_mul_sub_pos t).le]
      exact (gaussianHazard_mul_sub_lt_one t).le) (mem_univ y) (mem_univ x)

/-- The hazard rate of the standard Gaussian law minus the identity is Lipschitz with constant
`1`. -/
theorem abs_gaussianHazard_sub_self_sub_le (x y : ℝ) :
    |(gaussianHazard x - x) - (gaussianHazard y - y)| ≤ |x - y| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (f := fun t => gaussianHazard t - t)
    (fun t _ => ((hasDerivAt_gaussianHazard t).sub (hasDerivAt_id t)).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_of_nonpos (by linarith [gaussianHazard_mul_sub_lt_one t])]
      linarith [gaussianHazard_mul_sub_pos t]) (mem_univ y) (mem_univ x)

/-- The hazard rate at `-x` is the ratio of the density and the distribution function at `x`. -/
theorem gaussianHazard_neg (x : ℝ) :
    gaussianHazard (-x) = gaussianPDFReal 0 1 x / cdf (gaussianReal 0 1) x := by
  rw [gaussianHazard_def, gaussianPDFReal_zero_neg, cdf_gaussianReal_zero_one_neg, sub_sub_cancel]

/-- The derivative of `z ↦ log Φ (a z + b)` is `a λ (-(a z + b))`. -/
theorem hasDerivAt_log_cdf_affine (a b z : ℝ) :
    HasDerivAt (fun z => Real.log (cdf (gaussianReal 0 1) (a * z + b)))
      (a * gaussianHazard (-(a * z + b))) z := by
  have h := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (a * z + b)).comp z
    (((hasDerivAt_id z).const_mul a).add_const b)).log
    (cdf_gaussianReal_pos 0 one_ne_zero (a * z + b)).ne'
  exact h.congr_deriv (by rw [gaussianHazard_neg]; simp only [Function.comp_apply, id]; ring)

/-- The derivative of `z ↦ a λ (-(a z + b))` is `-a² λ (λ + a z + b)`, where `λ` is taken at
`-(a z + b)`. -/
theorem hasDerivAt_gaussianHazard_affine (a b z : ℝ) :
    HasDerivAt (fun z => a * gaussianHazard (-(a * z + b)))
      (-(a * (a * (gaussianHazard (-(a * z + b)) *
        (gaussianHazard (-(a * z + b)) + (a * z + b)))))) z := by
  have h := ((hasDerivAt_gaussianHazard (-(a * z + b))).comp z
    (((hasDerivAt_id z).const_mul a).add_const b).neg).const_mul a
  exact h.congr_deriv (by ring)

/-- The distribution function of the standard Gaussian law at `x` is the mass of `[-x, ∞)`. -/
theorem measureReal_gaussianReal_Ici_neg (x : ℝ) :
    (gaussianReal 0 1).real (Ici (-x)) = cdf (gaussianReal 0 1) x := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_gaussianReal_zero_one_neg, sub_sub_cancel]

/-- `log Φ (a z + b)` is integrable for a standard Gaussian `z`. -/
theorem integrable_log_cdf_affine_gaussianReal (a b : ℝ) :
    Integrable (fun z => Real.log (cdf (gaussianReal 0 1) (a * z + b))) (gaussianReal 0 1) := by
  obtain ⟨C, -, hC⟩ := exists_abs_log_measureReal_gaussianReal_Ici_le
  have h : MemLp (fun z : ℝ => 1 + |a * z + b|) 2 (gaussianReal 0 1) :=
    (memLp_const 1).add (((memLp_id_gaussianReal 2).const_mul a).add (memLp_const b)).abs
  refine (h.integrable_sq.const_mul C).mono' ?_ (.of_forall fun z => ?_)
  · exact (continuous_iff_continuousAt.2 fun z =>
      (hasDerivAt_log_cdf_affine a b z).continuousAt).aestronglyMeasurable
  · rw [Real.norm_eq_abs, ← measureReal_gaussianReal_Ici_neg]
    exact (hC _).trans_eq (by rw [abs_neg])

end ProbabilityTheory
