/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.SemicircleResolvent
public import LeanMachineLearning.ForMathlib.Algebra.ReciprocalQuadratic
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SphericalEnvelope
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GaussianPiIntegral
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.DiagonalSums
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The replica symmetric ansatz for the Wigner matrix

Krzakala--Zdeborová, Section 3.2.2.  After averaging the replicas, the moment
`𝔼 det(A - λ)^{-n/2}` is the saddle point of `Φ(q, q̂) = -∑_{a≤b} q̂ᵃᵇ qᵃᵇ + (λ/2) ∑ₐ qᵃᵃ +
¼ ∑_{a,b} (qᵃᵇ)² + Ψ(q̂)` over `n × n` overlap matrices.  No name is introduced for the potential
or for the reduced functional `log q̂ - q q̂ - λ q - q²/2`: the lemmas are stated with the explicit
expressions.

* `replicaSymmetric_potential`: under the ansatz `qᵃᵇ = δᵃᵇ q`, `q̂ᵃᵇ = -½ δᵃᵇ q̂` the potential
  collapses to `-(n/2) (log q̂ - q q̂ - λ q - q²/2)`, by the sums
  `sum_filter_le_diagonal_mul_diagonal`, `sum_diagonal_apply_self`, `sum_sq_diagonal_apply`
  (`ForMathlib`).
* `log_integral_exp_neg_half_mul_sum_sq_div_sqrt_two_pi_pow` (`ForMathlib`): the Gaussian integral
  `Ψ(q̂) = -(n/2) log q̂`, i.e. `∫ ∏ₐ dxᵃ/√(2π) exp(-½ q̂ ∑ₐ (xᵃ)²) = q̂^{-n/2}`.
* `replicaSymmetric_functional_stationary_iff` (from `Real.stationary_log_sub_mul_add_iff`): the
  saddle point equations `q̂ = 1/q`,
  `q = -q̂ - λ` are equivalent to
  `1/q + q + λ = 0`, i.e. `q² + λ q + 1 = 0`.
* `sq_add_mul_add_one_eq_zero_iff` (`ForMathlib`): the roots `q = (-λ ± √(λ² - 4)) / 2`, real iff
  `|λ| ≥ 2`.
* `hasDerivAt_extremum_stieltjes_root` (from the envelope theorem
  `Real.hasDerivAt_log_inv_sub_mul_add_of_stationary`): the envelope theorem
  `g'(λ) = -q(λ)` for the extremal value `g`, hence `S(λ) = -g'(λ) = q(λ)` by `(3.2)`.
* `cpow_mul_cpow_ofReal_of_le_neg_two` (in `SemicircleResolvent.lean`) identifies this root with
  the Stieltjes transform of the semicircle law.

The passage `n → 0` and the saddle point evaluation are formal in the notes; we formalize the
algebra and the integrals that feed them.
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped Real

namespace SpinGlasses

section Potential

variable {n : ℕ}

/-- **The replica symmetric ansatz** `qᵃᵇ = δᵃᵇ q`, `q̂ᵃᵇ = -½ δᵃᵇ q̂` with `Ψ = -(n/2) log q̂`
turns the potential `-∑_{a≤b} q̂ᵃᵇ qᵃᵇ + (λ/2) ∑ₐ qᵃᵃ + ¼ ∑_{a,b} (qᵃᵇ)² + Ψ` into `-(n/2)` times
`log q̂ - q q̂ - λ q - q²/2`. -/
theorem replicaSymmetric_potential (lam q qh : ℝ) :
    -∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
        (Matrix.diagonal fun _ : Fin n => -qh / 2) p.1 p.2 *
          (Matrix.diagonal fun _ : Fin n => q) p.1 p.2
      + lam / 2 * ∑ a : Fin n, (Matrix.diagonal fun _ : Fin n => q) a a
      + 1 / 4 * ∑ a : Fin n, ∑ b : Fin n, (Matrix.diagonal fun _ : Fin n => q) a b ^ 2
      + -(n / 2) * log qh =
    -(n / 2) * (log qh - q * qh - lam * q - q ^ 2 / 2) := by
  rw [sum_filter_le_diagonal_mul_diagonal, sum_diagonal_apply_self, sum_sq_diagonal_apply]
  ring

end Potential

section Stationarity

/-- **The saddle point equations** `q̂ = 1/q`, `q = -q̂ - λ`, are the self-consistency equation
`1/q + q + λ = 0`, i.e. `q² + λ q + 1 = 0` (Section 3.2.2). -/
theorem replicaSymmetric_functional_stationary_iff (lam : ℝ) {q qh : ℝ} (hq : q ≠ 0) :
    (qh⁻¹ - q = 0 ∧ -qh - lam - q = 0) ↔ qh = q⁻¹ ∧ q ^ 2 + lam * q + 1 = 0 := by
  rw [sub_eq_add_neg (-qh - lam), Real.stationary_log_sub_mul_add_iff]
  refine and_congr_right fun _ => ?_
  have : q ^ 2 + lam * q + 1 = q * (q⁻¹ + lam - -q) := by
    field_simp
    ring
  rw [this, mul_eq_zero, or_iff_right hq, sub_eq_zero, eq_comm]

end Stationarity

section Envelope

/-- To the left of the spectrum the root `q(λ) = (-λ - √(λ² - 4)) / 2` of the self-consistency
equation, the Stieltjes transform, is positive and is differentiable, so the envelope theorem
applies: the extremal value has derivative `-q(λ)`. -/
theorem hasDerivAt_extremum_stieltjes_root {lam : ℝ} (hlam : lam < -2) :
    HasDerivAt (fun l : ℝ => log ((-l - √(l ^ 2 - 4)) / 2)⁻¹ -
        (-l - √(l ^ 2 - 4)) / 2 * ((-l - √(l ^ 2 - 4)) / 2)⁻¹ -
        l * ((-l - √(l ^ 2 - 4)) / 2) - ((-l - √(l ^ 2 - 4)) / 2) ^ 2 / 2)
      (-((-lam - √(lam ^ 2 - 4)) / 2)) lam := by
  have hd : lam ^ 2 - 4 ≠ 0 := by nlinarith
  have hs : HasDerivAt (fun l : ℝ => √(l ^ 2 - 4)) ((2 * lam) / (2 * √(lam ^ 2 - 4))) lam := by
    simpa using ((hasDerivAt_pow 2 lam).sub_const 4).sqrt hd
  have hq := ((hasDerivAt_neg' lam).sub hs).div_const 2
  have hlt : √(lam ^ 2 - 4) < -lam := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hq0 : (-lam - √(lam ^ 2 - 4)) / 2 ≠ 0 := by
    have : 0 < (-lam - √(lam ^ 2 - 4)) / 2 := by linarith
    exact this.ne'
  have h4 : 4 ≤ lam ^ 2 := by nlinarith
  have hroot := (sq_add_mul_add_one_eq_zero_iff h4 ((-lam - √(lam ^ 2 - 4)) / 2)).2 (Or.inr rfl)
  have hs2 : √(lam ^ 2 - 4) ^ 2 = lam ^ 2 - 4 := Real.sq_sqrt (by linarith)
  have hV : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2))
      (((-lam - √(lam ^ 2 - 4)) / 2)⁻¹ + lam) ((-lam - √(lam ^ 2 - 4)) / 2) := by
    refine ((hasDerivAt_pow 2 _).div_const 2).neg.congr_deriv ?_
    field_simp
    linear_combination (-2 : ℝ) * hroot + (-1 / 2 : ℝ) * hs2
  refine (Real.hasDerivAt_log_inv_sub_mul_add_of_stationary (V := fun x => -(x ^ 2 / 2)) hq hq0
    hV).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

end Envelope

end SpinGlasses
