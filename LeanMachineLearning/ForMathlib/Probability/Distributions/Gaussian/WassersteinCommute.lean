/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

/-!
# The Wasserstein distance between centred Gaussians with commuting covariances

For commuting covariance matrices the Bures formula becomes
`W₂² = tr ((√S - √T)²)`, the squared Frobenius distance of the square roots. This gives the
distances (14.14) and (14.15) of Zavatone-Veth's thesis between the law of a Langevin sampler of a
Gaussian at time `t` and its target.

## Main results

* `TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two_of_commute`
-/

public section

open Matrix ProbabilityTheory
open scoped ENNReal MatrixOrder

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The quadratic Wasserstein distance of centred Gaussians with commuting covariances.** -/
theorem wassersteinEDist_two_multivariateGaussian_rpow_two_of_commute {S T : Matrix ι ι ℝ}
    (hS : S.PosDef) (hT : T.PosSemidef) (h : Commute S T) :
    wassersteinEDist 2 (multivariateGaussian 0 S) (multivariateGaussian 0 T) ^ (2 : ℝ) =
      ENNReal.ofReal (trace ((CFC.sqrt S - CFC.sqrt T) ^ 2)) := by
  rw [wassersteinEDist_two_multivariateGaussian_rpow_two hS hT, gaussianWassersteinSq_def]
  have hS0 : 0 ≤ S := hS.posSemidef.nonneg
  have hT0 : 0 ≤ T := hT.nonneg
  set a := CFC.sqrt S with ha
  set b := CFC.sqrt T with hb
  have haa : a * a = S := CFC.sqrt_mul_sqrt_self S hS0
  have hbb : b * b = T := CFC.sqrt_mul_sqrt_self T hT0
  have hab : Commute a b := by
    rw [ha, hb, CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc]
    exact (Commute.cfc_nnreal (Commute.cfc_nnreal h _).symm _).symm
  have hsq : CFC.sqrt (a * T * a) = a * b := by
    refine CFC.sqrt_unique ?_ (hab.mul_nonneg (CFC.sqrt_nonneg S) (CFC.sqrt_nonneg T))
    rw [← hbb]
    calc a * b * (a * b) = a * b * (b * a) := by rw [← hab.eq]
      _ = a * (b * b) * a := by simp only [Matrix.mul_assoc]
  rw [hsq, sub_self, norm_zero, sq (a - b), sub_mul, mul_sub, mul_sub, haa, hbb, ← hab.eq]
  simp only [trace_sub]
  congr 1
  ring

end TauCeti
