/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.QuadraticFormMoments

/-!
# Quadratic forms of a linear image of a standard Gaussian vector

Let `w = M g` with `g` a standard Gaussian vector and `M` any real matrix, and let `S = M Mᵀ`. The
law of `w` satisfies the three conditions under which the deterministic equivalents of sample
covariance matrices are proved: `‖w‖²` is square integrable, `E wᵀ C w = tr (C S)`, and the
variance of `wᵀ C w` is at most `2 k ‖M‖⁴ ‖C‖²`, with `k` the dimension of `g`.

## Main results

* `ProbabilityTheory.memLp_dotProduct_self_map_mulVec`
* `ProbabilityTheory.integral_quadForm_map_mulVec`
* `ProbabilityTheory.integral_sq_quadForm_sub_trace_map_mulVec_le`
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {d e : Type*} [Fintype d] [Fintype e]

local notation "γ[" e "]" => Measure.pi fun _ : e => gaussianReal 0 1

omit [Fintype d] in
private lemma measurable_mulVec_const [Finite d] (M : Matrix d e ℝ) : Measurable fun g : e → ℝ =>
  M *ᵥ g :=
  (by fun_prop : Continuous fun g : e → ℝ => M *ᵥ g).measurable

/-- The squared norm of `M g` is square integrable. -/
theorem memLp_dotProduct_self_map_mulVec (M : Matrix d e ℝ) :
    MemLp (fun w : d → ℝ => w ⬝ᵥ w) 2 ((γ[e]).map fun g => M *ᵥ g) := by
  refine (memLp_map_measure_iff (by fun_prop) (measurable_mulVec_const M).aemeasurable).2 ?_
  have hg (j : e) : MemLp (fun g : e → ℝ => g j) 4 (γ[e]) :=
    (memLp_id_gaussianReal 4).comp_measurePreserving
      (measurePreserving_eval _ j)
  have hw (i : d) : MemLp (fun g : e → ℝ => (M *ᵥ g) i) 4 (γ[e]) :=
    memLp_finsetSum _ fun j _ => (hg j).const_mul (M i j)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]⟩
  exact memLp_finsetSum _ fun i _ => (hw i).fun_mul (hw i)

variable [DecidableEq d] [DecidableEq e]

omit [DecidableEq d] [DecidableEq e] in
private lemma quadForm_mulVec (M : Matrix d e ℝ) (C : Matrix d d ℝ) (g : e → ℝ) :
    (M *ᵥ g) ⬝ᵥ (C *ᵥ (M *ᵥ g)) = g ⬝ᵥ ((Mᵀ * C * M) *ᵥ g) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec g, vecMul_transpose]

omit [DecidableEq d] [DecidableEq e] in
/-- The mean of `wᵀ C w` for `w = M g` is `tr (C M Mᵀ)`. -/
theorem integral_quadForm_map_mulVec (M : Matrix d e ℝ) (C : Matrix d d ℝ) :
    ∫ w, w ⬝ᵥ (C *ᵥ w) ∂(γ[e]).map (fun g => M *ᵥ g) = (C * (M * Mᵀ)).trace := by
  rw [integral_map (measurable_mulVec_const M).aemeasurable
    (by fun_prop : Continuous fun w : d → ℝ => w ⬝ᵥ (C *ᵥ w)).aestronglyMeasurable]
  simp only [quadForm_mulVec]
  rw [integral_quadForm_pi_gaussianReal, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

/-- The variance of `wᵀ C w` for `w = M g` is at most `2 k ‖M‖⁴ ‖C‖²`. -/
theorem integral_sq_quadForm_sub_trace_map_mulVec_le (M : Matrix d e ℝ) (C : Matrix d d ℝ) :
    ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * (M * Mᵀ)).trace) ^ 2 ∂(γ[e]).map (fun g => M *ᵥ g) ≤
      2 * Fintype.card e * ‖M‖ ^ 4 * ‖C‖ ^ 2 := by
  set B := Mᵀ * C * M with hB
  have hmean : ∫ g, g ⬝ᵥ (B *ᵥ g) ∂γ[e] = (C * (M * Mᵀ)).trace := by
    rw [integral_quadForm_pi_gaussianReal, hB, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [integral_map (measurable_mulVec_const M).aemeasurable
    (by fun_prop : Continuous fun w : d → ℝ =>
      (w ⬝ᵥ (C *ᵥ w) - (C * (M * Mᵀ)).trace) ^ 2).aestronglyMeasurable]
  simp only [quadForm_mulVec, ← hB, ← hmean]
  rw [← variance_eq_integral
    (by fun_prop : Continuous fun g : e → ℝ => g ⬝ᵥ (B *ᵥ g)).aemeasurable,
    variance_quadForm_pi_gaussianReal]
  have hF : (open scoped Norms.Frobenius in ‖B + Bᵀ‖) ^ 2 =
      ∑ i, ∑ j, (B + Bᵀ) i j ^ 2 := by
    open scoped Norms.Frobenius in
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hnorm : ‖B + Bᵀ‖ ≤ 2 * (‖M‖ ^ 2 * ‖C‖) := by
    have hT : ‖Bᵀ‖ = ‖B‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    have hMT : ‖Mᵀ‖ = ‖M‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    have hBn : ‖B‖ ≤ ‖M‖ ^ 2 * ‖C‖ := by
      refine (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
        (norm_nonneg _)).trans_eq ?_)
      rw [hMT]
      ring
    exact (norm_add_le _ _).trans (by linarith)
  rw [hF, div_le_iff₀ two_pos]
  refine (sum_sq_apply_le_card_mul_sq_norm _).trans ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq ?_
  ring

end ProbabilityTheory
