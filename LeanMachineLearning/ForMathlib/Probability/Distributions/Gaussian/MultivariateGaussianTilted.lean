/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GaussianIntegralPosDef
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The density of a nondegenerate multivariate Gaussian

`ProbabilityTheory.multivariateGaussian_eq_tilted_volume`: for a positive definite covariance `K`,
the multivariate Gaussian with mean `m` is Lebesgue measure tilted by
`-(z - m)ᵀ K⁻¹ (z - m) / 2`.
-/

public section

open MeasureTheory Matrix
open scoped MatrixOrder

namespace ProbabilityTheory

/-- A multivariate Gaussian with positive definite covariance `K` and mean `m` is Lebesgue measure
tilted by `-(z - m)ᵀ K⁻¹ (z - m) / 2`. -/
theorem multivariateGaussian_eq_tilted_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {K : Matrix ι ι ℝ} (hK : K.PosDef) :
    multivariateGaussian m K =
      (volume : Measure (EuclideanSpace ℝ ι)).tilted fun z =>
        -((1 / 2 : ℝ) * ((z - m).ofLp ⬝ᵥ K⁻¹ *ᵥ (z - m).ofLp)) := by
  have hdet : (CFC.sqrt K).det ≠ 0 := fun h => hK.det_pos.ne' <| by
    rw [← det_sqrt_sq K hK, h, zero_pow two_ne_zero]
  let T := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt K)
  have hmap : (volume : Measure (EuclideanSpace ℝ ι)).map (fun x => m + T x) =
      ENNReal.ofReal |((CFC.sqrt K).det)⁻¹| • volume := by
    have h := Measure.map_map (μ := volume) (measurable_const_add m) T.continuous.measurable
    rw [map_toEuclideanCLM_volume _ hdet, Measure.map_smul (hf := by fun_prop),
      map_add_left_eq_self] at h
    exact h.symm
  have hcomp (x : EuclideanSpace ℝ ι) : -(‖x‖ ^ 2 / 2) =
      -((1 / 2 : ℝ) * ((m + T x - m).ofLp ⬝ᵥ K⁻¹ *ᵥ (m + T x - m).ofLp)) := by
    have hx : toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt K)⁻¹ (T x) = x := by
      have h1 : toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt K)⁻¹ * T = 1 := by
        rw [← map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), map_one]
      exact DFunLike.congr_fun h1 x
    have h := normSq_sqrt_inv K hK (T x)
    rw [hx] at h
    simp only [add_sub_cancel_left, ← h]
    ring
  rw [multivariateGaussian, stdGaussian_eq_tilted_volume, funext hcomp]
  refine (Measure.map_tilted volume (f := fun x => m + T x) (g := fun z : EuclideanSpace ℝ ι =>
    -((1 / 2 : ℝ) * ((z - m).ofLp ⬝ᵥ K⁻¹ *ᵥ (z - m).ofLp))) (by fun_prop) (by fun_prop)).trans ?_
  rw [hmap, Measure.tilted_smul_measure _ _ (by simpa using hdet) ENNReal.ofReal_ne_top]

end ProbabilityTheory
