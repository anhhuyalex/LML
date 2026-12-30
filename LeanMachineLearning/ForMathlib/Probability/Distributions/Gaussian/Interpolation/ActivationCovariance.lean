/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The activation covariance map is Lipschitz

For an activation `φ` with `|φ|, |φ'|, |φ''| ≤ B`, the second moment `E φ(h_p) φ(h_q)` of a
centred Gaussian vector `h` with covariance `S` is Lipschitz in the entries `S_pq`, `S_pp` and
`S_qq` of `S`. This is `abs_integral_comp_mul_comp_sub_le` read on the covariance matrix, through
the square root.

## Main results

* `ProbabilityTheory.abs_integral_mul_comp_multivariateGaussian_sub_le`
-/

public section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

variable {A : Type*} [Fintype A] [DecidableEq A] {φ : ℝ → ℝ} {B : ℝ}

omit [DecidableEq A] in
/-- The rows of a symmetric square root of a matrix have that matrix as Gram matrix. -/
private lemma dotProduct_row_of_mul_self {M S : Matrix A A ℝ} (hsym : Mᵀ = M) (h : M * M = S)
    (l k : A) : M l ⬝ᵥ M k = S l k := by
  conv_rhs => rw [← h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  nth_rewrite 2 [← hsym]
  rfl

/-- A centred multivariate Gaussian with covariance `S` is the image of a standard Gaussian vector
under the rows of a matrix whose Gram matrix is `S`. -/
private lemma exists_rows_integral_multivariateGaussian {S : Matrix A A ℝ} (hS : S.PosSemidef) :
    ∃ a : A → A → ℝ, (∀ l k, a l ⬝ᵥ a k = S l k) ∧ ∀ F : (A → ℝ) → ℝ, Continuous F →
      ∫ h, F (fun l => h l) ∂multivariateGaussian 0 S
        = ∫ ξ, F (fun l => a l ⬝ᵥ ξ) ∂Measure.pi fun _ : A => gaussianReal 0 1 := by
  set M : Matrix A A ℝ := CFC.sqrt S with hM
  have hsym : Mᵀ = M := by
    have h : M.IsHermitian := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  refine ⟨fun l => M l,
    dotProduct_row_of_mul_self hsym (CFC.sqrt_mul_sqrt_self S hS.nonneg), fun F hF => ?_⟩
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  refine (integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (hF.comp (continuous_pi fun a => by fun_prop)))).trans ?_
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [Function.comp_apply, zero_add]
  rfl

/-- **The activation covariance map is Lipschitz**: for `|φ|, |φ'|, |φ''| ≤ B` and positive
semidefinite `S` and `T`, the change of `E φ(h_p) φ(h_q)` from `S` to `T` is at most
`B² (|T_pq - S_pq| + (|T_pp - S_pp| + |T_qq - S_qq|) / 2)`. -/
theorem abs_integral_mul_comp_multivariateGaussian_sub_le (hφ : ContDiff ℝ 2 φ)
    (h0 : ∀ x, |φ x| ≤ B) (h1 : ∀ x, |deriv φ x| ≤ B) (h2 : ∀ x, |deriv (deriv φ) x| ≤ B)
    {S T : Matrix A A ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) (p q : A) :
    |∫ h, φ (h p) * φ (h q) ∂multivariateGaussian 0 T
        - ∫ h, φ (h p) * φ (h q) ∂multivariateGaussian 0 S|
      ≤ B ^ 2 * (|T p q - S p q| + (|T p p - S p p| + |T q q - S q q|) / 2) := by
  have hF : Continuous fun y : A → ℝ => φ (y p) * φ (y q) := by
    have := hφ.continuous
    fun_prop
  obtain ⟨a, haS, hSint⟩ := exists_rows_integral_multivariateGaussian hS
  obtain ⟨a', haT, hTint⟩ := exists_rows_integral_multivariateGaussian hT
  rw [hTint _ hF, hSint _ hF]
  refine (abs_integral_comp_mul_comp_sub_le (a p) (a q) (a' p) (a' q) hφ h0 h1 h2).trans_eq ?_
  simp only [haS, haT]
  ring

end ProbabilityTheory
