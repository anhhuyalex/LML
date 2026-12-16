/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SphericalEnvelope
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.DiagonalSums
public import LeanMachineLearning.ForMathlib.Probability.Distributions.MarchenkoPastur
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The replica symmetric computation for Wishart matrices

Krzakala–Zdeborová, Exercise 3.1. For `Σ = X Xᵀ / N` with `X` an `M × N` matrix of independent
standard Gaussians and `α = M / N`, the replica computation of the Stieltjes transform at
`λ < 0` has three exact ingredients:

* the disorder average `det (1 + Q)^(-N/2)`, with `Q_{ab} = x_a · x_b / N`
  (`ProbabilityTheory.integral_exp_neg_half_sum_sq_pi_gaussianReal` with `V = x / √N`);
* with the overlaps `q_{ab} = x_a · x_b / M`, so that `Q = α q`, the replica symmetric action
  `-(n/2) (log q̂ - q q̂ - λ q + α⁻¹ log (1 + α q))` (`replicaSymmetric_potential_wishart`);
* its saddle point `q̂ = 1/q`, `α λ q² + (λ + α - 1) q + 1 = 0`
  (`replicaSymmetric_wishart_stationary_iff`), whose root is the Stieltjes transform of the
  Marchenko–Pastur law and is minus the derivative of the extremal value
  (`hasDerivAt_extremum_marchenkoPastur_root`).

The exchange of `n → 0` with `N → ∞` and the saddle point evaluation are not justified here. The
conclusion is proved independently by the cavity method
(`ProbabilityTheory.tendsto_integral_norm_integral_eigenvalues_sub_marchenkoPastur`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

namespace SpinGlasses

variable {α lam q qh : ℝ}

/-- **The replica symmetric ansatz** `q_{ab} = δ_{ab} q`, `q̂_{ab} = -½ δ_{ab} q̂` in the replica
action of a Wishart matrix. -/
theorem replicaSymmetric_potential_wishart {n : ℕ} (α lam q qh : ℝ) :
    -∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
        (Matrix.diagonal fun _ : Fin n => -qh / 2) p.1 p.2 *
          (Matrix.diagonal fun _ : Fin n => q) p.1 p.2
      + lam / 2 * ∑ a : Fin n, (Matrix.diagonal fun _ : Fin n => q) a a
      - (2 * α)⁻¹ * log (1 + α • Matrix.diagonal fun _ : Fin n => q).det
      + -(n / 2) * log qh =
    -(n / 2) * (log qh - q * qh - lam * q + α⁻¹ * log (1 + α * q)) := by
  have hdet : (1 + α • Matrix.diagonal fun _ : Fin n => q).det = (1 + α * q) ^ n := by
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
    simp
  rw [sum_filter_le_diagonal_mul_diagonal, sum_diagonal_apply_self, hdet, log_pow]
  ring

/-- **The saddle point equations** are the self-consistency equation
`α λ q² + (λ + α - 1) q + 1 = 0` of Exercise 3.1. -/
theorem replicaSymmetric_wishart_stationary_iff (hq : q ≠ 0) (h : 1 + α * q ≠ 0) :
    (qh⁻¹ - q = 0 ∧ -qh - lam + (1 + α * q)⁻¹ = 0) ↔
      qh = q⁻¹ ∧ α * lam * q ^ 2 + (lam + α - 1) * q + 1 = 0 := by
  rw [Real.stationary_log_sub_mul_add_iff]
  refine and_congr_right fun _ => ?_
  have : α * lam * q ^ 2 + (lam + α - 1) * q + 1 =
      -(q * (1 + α * q)) * ((1 + α * q)⁻¹ - (q⁻¹ + lam)) := by
    linear_combination q * mul_inv_cancel₀ h - (1 + α * q) * mul_inv_cancel₀ hq
  rw [this, mul_eq_zero, neg_eq_zero, or_iff_right (mul_ne_zero hq h), sub_eq_zero]

/-- **The envelope theorem at the Marchenko–Pastur root**: for `λ < 0` the root
`q (λ) = (1 - α - λ - √((λ - α - 1)² - 4 α)) / (2 α λ)`, the Stieltjes transform of the law
(`resolventTransform_marchenkoPastur_of_neg`), is minus the derivative of the extremal value of
the replica symmetric functional. -/
theorem hasDerivAt_extremum_marchenkoPastur_root (hα : 0 < α) (hlam : lam < 0) :
    let q : ℝ → ℝ := fun l => (1 - α - l - √((l - α - 1) ^ 2 - 4 * α)) / (2 * α * l)
    HasDerivAt (fun l => log (q l)⁻¹ - q l * (q l)⁻¹ - l * q l + α⁻¹ * log (1 + α * q l))
      (-q lam) lam := by
  intro q
  have hD : 0 < (lam - α - 1) ^ 2 - 4 * α := by nlinarith [sq_nonneg (1 - α)]
  have hden : 2 * α * lam ≠ 0 := mul_ne_zero (by positivity) hlam.ne
  set r : ℝ := √((lam - α - 1) ^ 2 - 4 * α) with hr
  have hr2 : r ^ 2 = (lam - α - 1) ^ 2 - 4 * α := Real.sq_sqrt hD.le
  -- the root is positive
  have hgt : 1 - α - lam < r := by
    rcases le_or_gt (1 - α - lam) 0 with h | h
    · exact h.trans_lt (Real.sqrt_pos.2 hD)
    · exact Real.lt_sqrt_of_sq_lt (by nlinarith [mul_neg_of_pos_of_neg hα hlam])
  have hq0 : 0 < q lam :=
    div_pos_of_neg_of_neg (by simp only [← hr]; linarith)
      (mul_neg_of_pos_of_neg (by positivity) hlam)
  have h1q : 0 < 1 + α * q lam := by positivity
  have hquad : α * lam * q lam ^ 2 + (lam + α - 1) * q lam + 1 = 0 := by
    simp only [q, ← hr]
    have hl := hlam.ne
    have ha := hα.ne'
    field_simp
    linear_combination hr2
  have hdiff : DifferentiableAt ℝ q lam := by
    refine DifferentiableAt.div ?_ (by fun_prop) hden
    exact ((differentiableAt_const (1 - α)).sub differentiableAt_id).sub
      (DifferentiableAt.sqrt (by fun_prop) hD.ne')
  refine Real.hasDerivAt_log_inv_sub_mul_add_of_stationary (V := fun x => α⁻¹ * log (1 + α * x))
    hdiff.hasDerivAt hq0.ne' ?_
  have hV := (((hasDerivAt_id' (q lam)).const_mul α).const_add 1 |>.log h1q.ne').const_mul α⁻¹
  refine hV.congr_deriv ?_
  have hst := (replicaSymmetric_wishart_stationary_iff (qh := (q lam)⁻¹) hq0.ne' h1q.ne').2
    ⟨rfl, hquad⟩
  have h2 := hst.2
  have h3 : α⁻¹ * (α * 1 / (1 + α * q lam)) = (1 + α * q lam)⁻¹ := by
    field_simp
  rw [h3]
  linear_combination h2

end SpinGlasses
