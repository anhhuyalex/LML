/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian laws with a Kronecker product as covariance

The centred Gaussian law on `A × κ → ℝ` with covariance `C ⊗ₖ 1` is the joint law of independent
Gaussian vectors with covariance `C`, one for each element of `κ`.

## Main results

* `ProbabilityTheory.charFun_multivariateGaussian_kronecker_one`: its characteristic function.
-/

public section

open MeasureTheory
open scoped Kronecker

namespace ProbabilityTheory

variable {A κ : Type*} [Fintype A] [Fintype κ]

/-- **The characteristic function of the centred Gaussian law with covariance `C ⊗ₖ 1`.** This is
the law of independent Gaussian vectors with covariance `C`, one for each `j : κ`. -/
theorem charFun_multivariateGaussian_kronecker_one [DecidableEq A] [DecidableEq κ]
    {C : Matrix A A ℝ} (hC : (C ⊗ₖ (1 : Matrix κ κ ℝ)).PosSemidef) (t : EuclideanSpace ℝ (A × κ)) :
    charFun (((multivariateGaussian 0 (C ⊗ₖ (1 : Matrix κ κ ℝ))).map
        fun z (q : A × κ) => z q).map (WithLp.toLp 2)) t =
      (Real.exp (-((∑ j, ∑ a, ∑ b, t (a, j) * t (b, j) * C a b) / 2)) : ℝ) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  refine (congrArg (charFun · t) (Measure.map_id (μ := multivariateGaussian 0 _))).trans ?_
  rw [charFun_multivariateGaussian hC]
  have h : t.ofLp ⬝ᵥ (C ⊗ₖ (1 : Matrix κ κ ℝ)).mulVec t.ofLp =
      ∑ j, ∑ a, ∑ b, t (a, j) * t (b, j) * C a b := by
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  rw [h]
  simp

end ProbabilityTheory
