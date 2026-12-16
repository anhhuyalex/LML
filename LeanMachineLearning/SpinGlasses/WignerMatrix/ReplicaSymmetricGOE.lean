/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.WignerMatrix.SemicircleResolvent
public import LeanMachineLearning.ForMathlib.Algebra.ReciprocalQuadratic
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
* `replicaSymmetric_functional_stationary_iff`: the saddle point equations `q̂ = 1/q`,
  `q = -q̂ - λ` are equivalent to
  `1/q + q + λ = 0`, i.e. `q² + λ q + 1 = 0`.
* `sq_add_mul_add_one_eq_zero_iff` (`ForMathlib`): the roots `q = (-λ ± √(λ² - 4)) / 2`, real iff
  `|λ| ≥ 2`.
* `hasDerivAt_extremum_of_stationary`, `hasDerivAt_extremum_stieltjes_root`: the envelope theorem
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
  rw [sum_filter_le_diagonal_mul_diagonal, sum_diagonal_apply_self, sum_sq_diagonal_apply,
    Fintype.card_fin]
  ring

end Potential

section Stationarity

theorem hasDerivAt_replicaSymmetric_functional_left (lam qh q : ℝ) :
    HasDerivAt (fun q => log qh - q * qh - lam * q - q ^ 2 / 2) (-qh - lam - q) q := by
  have := ((((hasDerivAt_id' q).mul_const qh).const_sub (log qh)).sub
    ((hasDerivAt_id' q).const_mul lam)).sub ((hasDerivAt_pow 2 q).div_const 2)
  refine this.congr_deriv ?_
  simp

theorem hasDerivAt_replicaSymmetric_functional_right (lam q : ℝ) {qh : ℝ} (hqh : qh ≠ 0) :
    HasDerivAt (fun qh => log qh - q * qh - lam * q - q ^ 2 / 2) (qh⁻¹ - q) qh := by
  have := (((Real.hasDerivAt_log hqh).sub ((hasDerivAt_id' qh).const_mul q)).sub_const
    (lam * q)).sub_const (q ^ 2 / 2)
  refine this.congr_deriv ?_
  simp

/-- **The saddle point equations** `q̂ = 1/q`, `q = -q̂ - λ`, are the self-consistency equation
`1/q + q + λ = 0`, i.e. `q² + λ q + 1 = 0` (Section 3.2.2). -/
theorem replicaSymmetric_functional_stationary_iff (lam : ℝ) {q qh : ℝ} (hq : q ≠ 0) :
    (qh⁻¹ - q = 0 ∧ -qh - lam - q = 0) ↔ qh = q⁻¹ ∧ q ^ 2 + lam * q + 1 = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hqh' : qh = q⁻¹ := by rw [← sub_eq_zero.1 h1, inv_inv]
    refine ⟨hqh', ?_⟩
    rw [hqh'] at h2
    field_simp at h2
    nlinarith [h2]
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1, inv_inv, sub_self], ?_⟩
    rw [h1]
    field_simp
    nlinarith [h2]

end Stationarity

section Envelope

/-- **Envelope theorem** (Section 3.2.2).  If `q` is a differentiable branch of the saddle point,
`1/q + q + λ = 0` (the stationarity of `log q̂ - q q̂ - λ q - q²/2` at `q̂ = 1/q`), then the
extremal value `g(λ) = log q̂ - q q̂ - λ q - q²/2` at `q = q(λ)`, `q̂ = 1/q(λ)` has
`g'(λ) = -q(λ)`; the
derivative of `q` drops out because the functional is stationary.  By `(3.2)` the Stieltjes
transform is then `-g'(λ) = q(λ)`. -/
theorem hasDerivAt_extremum_of_stationary {q : ℝ → ℝ} {q' lam : ℝ} (hq : HasDerivAt q q' lam)
    (hq0 : q lam ≠ 0) (hst : (q lam)⁻¹ + q lam + lam = 0) :
    HasDerivAt (fun l => log (q l)⁻¹ - q l * (q l)⁻¹ - l * q l - q l ^ 2 / 2) (-q lam) lam := by
  have := ((((hq.inv hq0).log (inv_ne_zero hq0)).sub (hq.mul (hq.inv hq0))).sub
    ((hasDerivAt_id' lam).mul hq)).sub ((hq.pow 2).div_const 2)
  refine this.congr_deriv ?_
  simp only [Pi.inv_apply]
  have : q' * ((q lam)⁻¹ + q lam + lam) = 0 := by rw [hst, mul_zero]
  field_simp at this ⊢
  linear_combination (-2 : ℝ) * this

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
  refine hasDerivAt_extremum_of_stationary hq hq0 ?_
  have hs2 : √(lam ^ 2 - 4) ^ 2 = lam ^ 2 - 4 := Real.sq_sqrt (by linarith)
  field_simp
  linear_combination hroot + (3 / 4 : ℝ) * hs2

end Envelope

end SpinGlasses
