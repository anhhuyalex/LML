/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.SphericalEnvelope
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.DiagonalSums
import LeanMachineLearning.ForMathlib.Probability.Distributions.MarchenkoPastur
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Combinatorics.Matroid.Init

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
  (`replicaSymmetric_wishart_stationary_iff`). Each root is minus the derivative of the extremal
  value (`hasDerivAt_extremum_marchenkoPastur_root`), and one of them is the Stieltjes transform
  of the Marchenko–Pastur law.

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
  simp only [Fintype.card_fin]
  ring

/-- **The saddle point equations** are the self-consistency equation
`α λ q² + (λ + α - 1) q + 1 = 0` of Exercise 3.1.  The hypotheses `q̂ ≠ 0` and `1 + α q ≠ 0` are
the domains of the two logarithms. -/
theorem replicaSymmetric_wishart_stationary_iff (hqh : qh ≠ 0) (h : 1 + α * q ≠ 0) :
    (qh⁻¹ - q = 0 ∧ -qh - lam + (1 + α * q)⁻¹ = 0) ↔
      qh = q⁻¹ ∧ α * lam * q ^ 2 + (lam + α - 1) * q + 1 = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [hqh]
  rw [Real.stationary_log_sub_mul_add_iff]
  refine and_congr_right fun _ => ?_
  have : α * lam * q ^ 2 + (lam + α - 1) * q + 1 =
      -(q * (1 + α * q)) * ((1 + α * q)⁻¹ - (q⁻¹ + lam)) := by
    linear_combination q * mul_inv_cancel₀ h - (1 + α * q) * mul_inv_cancel₀ hq
  rw [this, mul_eq_zero_iff_left (neg_ne_zero.2 (mul_ne_zero hq h)), sub_eq_zero]

/-- **The envelope theorem at either root**
`q (λ) = (1 - α - λ ± √((λ - α - 1)² - 4 α)) / (2 α λ)` of the self-consistency equation: the root
is minus the derivative of the extremal value of the replica symmetric functional.  For `λ < 0`
the Stieltjes transform of the Marchenko–Pastur law is the root with `σ = -1`
(`resolventTransform_marchenkoPastur_of_neg`). -/
theorem hasDerivAt_extremum_marchenkoPastur_root {σ : ℝ} (hα : α ≠ 0) (hlam : lam ≠ 0)
    (hD : 0 < (lam - α - 1) ^ 2 - 4 * α) (hσ : σ ^ 2 = 1)
    {q : ℝ → ℝ} (hq : ∀ l, q l =
      (1 - α - l + σ * √((l - α - 1) ^ 2 - 4 * α)) / (2 * α * l)) :
    HasDerivAt (fun l => log (q l)⁻¹ - q l * (q l)⁻¹ - l * q l + α⁻¹ * log (1 + α * q l))
      (-q lam) lam := by
  have hden : 2 * α * lam ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hα) hlam
  have hquad : α * lam * q lam ^ 2 + (lam + α - 1) * q lam + 1 = 0 := by
    set r : ℝ := √((lam - α - 1) ^ 2 - 4 * α) with hr
    have hr2 : r ^ 2 = (lam - α - 1) ^ 2 - 4 * α := Real.sq_sqrt hD.le
    simp only [hq, ← hr]
    field_simp
    linear_combination σ ^ 2 * hr2 + ((lam - α - 1) ^ 2 - 4 * α) * hσ
  have hq0 : q lam ≠ 0 := fun h => by simp [h] at hquad
  have h1q : 1 + α * q lam ≠ 0 := fun h => by
    have : (0 : ℝ) = -1 := by
      linear_combination α * hquad - (α * lam * q lam + α - 1) * h
    norm_num at this
  have hs : DifferentiableAt ℝ (fun l : ℝ => √((l - α - 1) ^ 2 - 4 * α)) lam :=
    DifferentiableAt.sqrt (by fun_prop) hD.ne'
  have hdiff : DifferentiableAt ℝ q lam := by
    rw [funext hq]
    fun_prop (disch := exact hden)
  refine Real.hasDerivAt_log_inv_sub_mul_add_of_stationary (V := fun x => α⁻¹ * log (1 + α * x))
    hdiff.hasDerivAt hq0 ?_
  have hV := (((hasDerivAt_id' (q lam)).const_mul α).const_add 1 |>.log h1q).const_mul α⁻¹
  refine hV.congr_deriv ?_
  have hst := (replicaSymmetric_wishart_stationary_iff (qh := (q lam)⁻¹) (inv_ne_zero hq0) h1q).2
    ⟨rfl, hquad⟩
  have h2 := hst.2
  have h3 : α⁻¹ * (α * 1 / (1 + α * q lam)) = (1 + α * q lam)⁻¹ := by
    field_simp
  rw [h3]
  linear_combination h2

end SpinGlasses
