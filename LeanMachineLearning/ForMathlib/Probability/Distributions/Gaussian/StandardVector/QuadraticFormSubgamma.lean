/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Pi

/-!
# Gaussian quadratic forms are sub-gamma

Let `x` have independent standard normal coordinates. For a real matrix `A`, the quadratic form
`xᵀ A x` has the mean `tr A`. This file bounds the exponential moments of `xᵀ A x - tr A` by the
Hilbert–Schmidt norm and the operator norm of `A`. This is the upper tail in the inequality of
Hanson and Wright, for Gaussian variables and with explicit constants. The lower tail is the upper
tail for `-A`.

## Main results

* `TauCeti.Probability.hasSubgammaMGF_dotProduct_mulVec_sub_trace_pi_gaussianReal`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 2.12, for symmetric matrices with zero diagonal.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace TauCeti.Probability

/-- The logarithmic moment generating function of `Z ^ 2 - 1` at `x`, for a standard normal `Z`, is
at most `x ^ 2 / (1 - 2 y)` for all `y ≥ max x 0`. -/
private theorem neg_log_one_sub_two_mul_le {x y : ℝ} (hxy : x ≤ y) (hy0 : 0 ≤ y)
    (hy : 2 * y < 1) : -log (1 - 2 * x) / 2 - x ≤ x ^ 2 / (1 - 2 * y) := by
  have hb : 0 < 1 - 2 * y := by linarith
  rcases le_or_gt 0 x with hx | hx
  · have hbx : 0 < 1 - 2 * x := by linarith
    have h2 : -log (1 - 2 * x) ≤ ((1 - 2 * x)⁻¹ - (1 - 2 * x)) / 2 := by
      have h := self_le_sinh_iff.2 (neg_nonneg.2 (log_nonpos hbx.le (by linarith)))
      rwa [← log_inv, sinh_log (inv_pos.2 hbx), inv_inv, log_inv] at h
    have h3 : ((1 - 2 * x)⁻¹ - (1 - 2 * x)) / 2 / 2 - x = x ^ 2 / (1 - 2 * x) := by field
    have h4 : x ^ 2 / (1 - 2 * x) ≤ x ^ 2 / (1 - 2 * y) := by gcongr
    linarith
  · have h2 := le_log_one_add_of_nonneg (x := -2 * x) (by linarith)
    have h3 : x ^ 2 ≤ x ^ 2 / (1 - 2 * y) := le_div_self (sq_nonneg x) hb (by linarith)
    have h4 : -2 * x - (-2 * x) ^ 2 / 2 ≤ 2 * (-2 * x) / (-2 * x + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_pos (neg_pos.2 hx) 3]
    have h5 : 1 + -2 * x = 1 - 2 * x := by ring
    rw [h5] at h2
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem abs_eigenvalues_le_norm {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (j : ι) :
    |hB.eigenvalues j| ≤ ‖B‖ := by
  rw [hB.l2_opNorm_eq_norm_eigenvalues]
  exact norm_le_pi_norm hB.eigenvalues j

private theorem sum_sq_eigenvalues {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    ∑ j, hB.eigenvalues j ^ 2 = ∑ i, ∑ j, B i j ^ 2 := by
  have h := hB.trace_pow_eq_sum_eigenvalues_pow 2
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  rw [← h, trace, pow_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : B j i = B i j := by simpa using hB.apply i j
  rw [hij, pow_two]

/-- The case of a symmetric matrix. -/
private theorem hasSubgammaMGF_of_isHermitian {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    TauCeti.HasSubgammaMGF (fun x : ι → ℝ ↦ x ⬝ᵥ (B *ᵥ x) - B.trace)
      (2 * ∑ i, ∑ j, ‖B i j‖₊ ^ 2) (2 * ‖B‖₊) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have key {t : ℝ} (ht : 0 ≤ t) (hct : ((2 * ‖B‖₊ : ℝ≥0) : ℝ) * t < 1) (j : ι) :
      t * hB.eigenvalues j ≤ t * ‖B‖ ∧ 2 * (t * ‖B‖) < 1 := by
    push_cast at hct
    exact ⟨mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_eigenvalues_le_norm hB j)) ht,
      by linarith⟩
  have hs (t : ℝ) (x : ι → ℝ) : exp (t * (x ⬝ᵥ (B *ᵥ x) - B.trace)) =
      exp (t * (x ⬝ᵥ (B *ᵥ x))) * exp (-(t * B.trace)) := by
    rw [← exp_add]; ring_nf
  refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
  · simp only [hs]
    refine Integrable.mul_const ?_ _
    exact (mem_integrableExpSet_dotProduct_mulVec_pi_gaussianReal_iff hB t).2 fun j ↦ by
      obtain ⟨h1, h2⟩ := key ht hct j
      linarith
  have hmgf := mgf_dotProduct_mulVec_pi_gaussianReal hB t
  rw [mgf] at hmgf ⊢
  simp only [hs, integral_mul_const]
  rw [hmgf]
  have hprod : ∏ j, (1 - 2 * t * hB.eigenvalues j) ^ (-1 / 2 : ℝ) =
      exp (∑ j, -log (1 - 2 * (t * hB.eigenvalues j)) / 2) := by
    rw [exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    obtain ⟨h1, h2⟩ := key ht hct j
    rw [rpow_def_of_pos (by linarith), ← mul_assoc]
    ring_nf
  have htr : B.trace = ∑ j, hB.eigenvalues j := by simpa using hB.trace_eq_sum_eigenvalues
  rw [hprod, ← exp_add, exp_le_exp, htr]
  rw [Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun j _ ↦ neg_log_one_sub_two_mul_le (key ht hct j).1
    (mul_nonneg ht (norm_nonneg B)) (key ht hct j).2).trans_eq ?_
  rw [← Finset.sum_div]
  simp only [mul_pow]
  rw [← Finset.mul_sum, sum_sq_eigenvalues hB]
  push_cast
  simp only [norm_eq_abs, sq_abs]
  rw [mul_assoc 2, mul_div_mul_left _ _ two_ne_zero]
  ring_nf

/-- **The upper tail of a Gaussian quadratic form** (Hanson and Wright; Boucheron, Lugosi and
Massart, Example 2.12). For independent standard normal coordinates and any real matrix `A`, the
variable `xᵀ A x - tr A` is sub-gamma with the variance factor `2 ‖A‖²` in the Hilbert–Schmidt norm
and the scale `2 ‖A‖` in the operator norm. -/
theorem hasSubgammaMGF_dotProduct_mulVec_sub_trace_pi_gaussianReal (A : Matrix ι ι ℝ) :
    TauCeti.HasSubgammaMGF (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x) - A.trace)
      (2 * ∑ i, ∑ j, ‖A i j‖₊ ^ 2) (2 * ‖A‖₊) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set B : Matrix ι ι ℝ := (2⁻¹ : ℝ) • (A + Aᵀ) with hBdef
  have hB : B.IsHermitian := by
    simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, hBdef, transpose_smul,
      transpose_add, transpose_transpose, add_comm Aᵀ A]
  have htr : B.trace = A.trace := by
    simp only [hBdef, trace_smul, trace_add, trace_transpose, smul_eq_mul]
    ring
  have hq (x : ι → ℝ) : x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    have h : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
      rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    simp only [hBdef, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
    ring
  have h := hasSubgammaMGF_of_isHermitian hB
  simp only [htr, hq] at h
  refine h.mono ?_ ?_
  · gcongr 2 * ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    simp only [norm_eq_abs, sq_abs]
    have hij (i j : ι) : B i j ^ 2 ≤ (A i j ^ 2 + A j i ^ 2) / 2 := by
      have : B i j = (A i j + A j i) / 2 := by simp [hBdef]; ring
      rw [this]
      linarith [sq_nonneg (A i j - A j i)]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j).trans_eq ?_
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ A j i ^ 2)]
    ring
  · gcongr 2 * ?_
    simp only [← NNReal.coe_le_coe, coe_nnNorm, hBdef, norm_smul]
    have h1 : ‖Aᵀ‖ = ‖A‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    have h2 := norm_add_le A Aᵀ
    rw [h1] at h2
    norm_num
    linarith

end TauCeti.Probability
