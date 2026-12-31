/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Scaling the coordinates of a standard Gaussian vector

The standard Gaussian vector lives on the Euclidean space, and the fields of a spin system often on
the space `I → ℝ` with the supremum norm. We define the continuous linear map between them that
multiplies the coordinates by numbers `c a`. It transports the standard Gaussian law to the law of
independent centred Gaussian variables with the variances `c a ^ 2`.

## Main definitions

* `ProbabilityTheory.diagonalScaling c`: the coordinates are multiplied by the numbers `c a`.
* `ProbabilityTheory.signIsometry s`: the coordinates are multiplied by the signs `s a`.

## Main results

* `ProbabilityTheory.integral_diagonalScaling_stdGaussian`: means of functions of the scaled vector.
* `ProbabilityTheory.integral_diagonalScaling_eq_zero`: the scaled vector has mean zero.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {I : Type*}

/-- The linear map that multiplies the coordinates by the numbers `c a`, from the Euclidean space
to the space with the supremum norm. -/
noncomputable def diagonalScaling (c : I → ℝ) : EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun a => c a • EuclideanSpace.proj a

theorem diagonalScaling_def (c : I → ℝ) :
    diagonalScaling c = ContinuousLinearMap.pi fun a => c a • EuclideanSpace.proj a := rfl

@[simp]
theorem diagonalScaling_apply (c : I → ℝ) (z : EuclideanSpace ℝ I) (a : I) :
    diagonalScaling c z a = c a * z a := by
  simp [diagonalScaling_def]

variable [Fintype I]

/-- The standard Gaussian vector with the coordinates multiplied by `c a` is a vector of independent
centred Gaussian variables with the standard deviations `|c a|`. -/
theorem integral_diagonalScaling_stdGaussian (c : I → ℝ) {f : (I → ℝ) → ℝ} (hf : Measurable f) :
    ∫ z, f (diagonalScaling c z) ∂stdGaussian (EuclideanSpace ℝ I) =
      ∫ z, f (fun a => c a * z a) ∂Measure.pi fun _ : I => gaussianReal 0 1 := by
  rw [← TauCeti.Probability.measurePreserving_ofLp_stdGaussian.map_eq, integral_map]
  · rfl
  · exact TauCeti.Probability.measurePreserving_ofLp_stdGaussian.aemeasurable
  · exact (hf.comp (by fun_prop)).aestronglyMeasurable

/-- A scaled Gaussian vector has mean zero. -/
theorem integral_diagonalScaling_eq_zero (c : I → ℝ) :
    ∫ z, diagonalScaling c z ∂stdGaussian (EuclideanSpace ℝ I) = 0 := by
  have h := (diagonalScaling c).integral_comp_comm (IsGaussian.integrable_id
    (μ := stdGaussian (EuclideanSpace ℝ I)))
  simpa [integral_id_stdGaussian] using h

/-- The isometry of the Euclidean space that multiplies the coordinates by the signs `s a`. -/
noncomputable def signIsometry (s : I → ℤˣ) : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I :=
  LinearIsometryEquiv.piLpCongrRight 2 fun a =>
    if s a = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem signIsometry_def (s : I → ℤˣ) :
    signIsometry s = LinearIsometryEquiv.piLpCongrRight 2 fun a =>
      if s a = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ := rfl

@[simp]
theorem signIsometry_apply (s : I → ℤˣ) (z : EuclideanSpace ℝ I) (a : I) :
    signIsometry s z a = ((s a : ℤ) : ℝ) * z a := by
  rcases Int.units_eq_one_or (s a) with h | h <;> simp [signIsometry_def, h]

end ProbabilityTheory
