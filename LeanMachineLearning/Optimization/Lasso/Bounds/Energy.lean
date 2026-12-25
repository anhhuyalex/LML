/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Definitions
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivZeroOfEventuallyZero
public import LeanMachineLearning.Optimization.Lasso.Bounds.Delta

/-!
# Energy bounds for positive Lasso dynamics

This file develops the differential and integral energy estimates used to control the positive
Lasso trajectory.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
variable {ι : Type*} [Fintype ι]

/--
Helper lemma for `positive_energy_differential_inequality`.
Bounds the first term of the product rule derivative.

Informal proof reference: `docs/Lasso.md`, Section 4.6 (text after Eq. (4.15)).
The derivative of `(1 / (1 + τ * lambda)) • w τ` is bounded in norm by `‖r‖_M†`
according to Lemma 4.11 (`ParametricLCPDualRegular`). By Cauchy-Schwarz, its inner
product with `zε τ - z τ` is bounded by `‖r‖_M† * sqrt(2 * Δᵋ(τ))`.
-/
lemma dual_path_derivative_inner_bound
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (w z zε : ℝ → EuclideanSpace ℝ ι)
    (hM_psd : M.PosSemidef)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w) (τ : ℝ)
    (hτ_nonneg : 0 ≤ τ) :
    inner ℝ (deriv (fun σ => (1 / (1 + σ * lambda)) • w σ) τ) (zε τ - z τ)
    ≤ pseudoInverseSeminorm Mdagger r * Real.sqrt (2 * pathDelta M zε z τ) := by
  obtain ⟨p, hp⟩ := hdual.scaled_derivative_in_span τ hτ_nonneg
  have hMp : 0 ≤ inner ℝ p (matVec M p) := inner_matVec_self_nonneg hM_psd p
  have hsemi : pseudoInverseSeminorm Mdagger (deriv (scaledDualPath lambda w) τ) =
      Real.sqrt (inner ℝ p (matVec M p)) := by
    rw [← hp, pseudoInverseSeminorm, pseudoInverse_inner_prop M Mdagger hM_psd.isHermitian.isSymm
      (matVec_matVec_matVec_eq hdual.inverse_spec) p, max_eq_right hMp]
  have hdelta : 2 * pathDelta M zε z τ = inner ℝ (zε τ - z τ) (matVec M (zε τ - z τ)) := by
    rw [pathDelta, matrixSeminormSq]
    ring
  calc
    inner ℝ (deriv (scaledDualPath lambda w) τ) (zε τ - z τ)
        = inner ℝ p (matVec M (zε τ - z τ)) := by
      rw [← hp, ← inner_matVec_comm_of_isSymm M hM_psd.isHermitian.isSymm]
    _ ≤ Real.sqrt (inner ℝ p (matVec M p)) * Real.sqrt (2 * pathDelta M zε z τ) := by
      rw [hdelta, ← Real.sqrt_mul hMp]
      exact (le_abs_self _).trans (Real.abs_le_sqrt (inner_matVec_sq_le_mul M hM_psd p _))
    _ ≤ pseudoInverseSeminorm Mdagger r * Real.sqrt (2 * pathDelta M zε z τ) := by
      rw [← hsemi]
      exact mul_le_mul_of_nonneg_right (hdual.scaled_derivative_bound τ hτ_nonneg)
        (Real.sqrt_nonneg _)

/--
Pure real-arithmetic core of `energy_complementarity_bound`, isolated from the
`EuclideanSpace`/`deriv`/`inner` machinery so that it type-checks quickly.

Given the three complementarity-defect bounds (`T1 ≤ C1/L`, `T3 ≤ C3*(Zu/L + Zd)`,
`T4b ≤ δ`), the sign information `dφτ ≤ 0 ≤ Δτ` and `0 < φτ ≤ 1`, and `Zu, Zd ≥ 0`,
`0 < L`, `C1 ≤ C`, `C3 ≤ C`, concludes the Eq. (789)/(806)-shaped bound
`dφτ * Δτ + φτ * (T1 + T3 + T4b) ≤ C * (Zu/L + Zd + 1/L) + δ`.
-/
private lemma energy_deriv_bound_algebra
    (C1 C3 C L Zu Zd δ φτ dφτ Δτ T1 T3 T4b : ℝ)
    (hC1_pos : 0 < C1) (hC3_pos : 0 < C3) (hC1_le_C : C1 ≤ C) (hC3_le_C : C3 ≤ C)
    (hδ_pos : 0 < δ)
    (hL_pos : 0 < L) (hZu : 0 ≤ Zu) (hZd : 0 ≤ Zd)
    (hφτ_pos : 0 < φτ) (hφτ_le_one : φτ ≤ 1)
    (hdφτ_nonpos : dφτ ≤ 0) (hΔτ_nonneg : 0 ≤ Δτ)
    (hT1 : T1 ≤ C1 / L) (hT3 : T3 ≤ C3 * (1 / L * Zu + Zd)) (hT4b : T4b ≤ δ) :
    dφτ * Δτ + φτ * (T1 + T3 + T4b) ≤ C * (1 / L * (1 + Zu) + Zd) + δ := by
  have h_bracket_nonneg : 0 ≤ C1 / L + C3 * (1 / L * Zu + Zd) + δ := by
    positivity
  have h_1L_Zu_Zd_nonneg : 0 ≤ 1 / L * Zu + Zd := by
    positivity
  have h_phi_mul_le : φτ * (T1 + T3 + T4b) ≤ C1 / L + C3 * (1 / L * Zu + Zd) + δ :=
    (mul_le_mul_of_nonneg_left (by linarith) hφτ_pos.le).trans
      (mul_le_of_le_one_left h_bracket_nonneg hφτ_le_one)
  have h1' : C1 / L ≤ C * (1 / L) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hC1_le_C hL_pos.le
  have h3' : C3 * (1 / L * Zu + Zd) ≤ C * (1 / L * Zu + Zd) :=
    mul_le_mul_of_nonneg_right hC3_le_C h_1L_Zu_Zd_nonneg
  have h_final : C1 / L + C3 * (1 / L * Zu + Zd) + δ ≤ C * (1 / L * (1 + Zu) + Zd) + δ := by
    have h_eq : C * (1 / L) + C * (1 / L * Zu + Zd) = C * (1 / L * (1 + Zu) + Zd) := by ring
    linarith
  nlinarith

private lemma posIntegratedTrajectoryRescaled_differentiableAt
    {ι : Type*} [Finite ι]
    (ε : ℝ) (u_eps : ℝ → EuclideanSpace ℝ ι)
    (hu_cont : Continuous u_eps)
    (τ : ℝ) (hlog_pos_ne : Real.log (1 / ε) ≠ 0) :
    DifferentiableAt ℝ (fun ρ => posIntegratedTrajectoryRescaled ε u_eps ρ) τ :=
  (posIntegratedTrajectoryRescaled_hasDerivAt ε u_eps τ hu_cont hlog_pos_ne).differentiableAt

private lemma parametricLCP_dual_differentiableAt
    {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (z : ℝ → EuclideanSpace ℝ ι) (w : ℝ → EuclideanSpace ℝ ι)
    (τ : ℝ) (hτ_pos : 0 < τ)
    (hw_explicit : ∀ σ : ℝ, 0 ≤ σ → w σ = matVec M (z σ) - σ • r + (1 + σ * lambda) • ones)
    (h_diff_z : DifferentiableAt ℝ z τ) :
    DifferentiableAt ℝ w τ := by
  have h_eq : w =ᶠ[𝓝 τ] fun σ => matVec M (z σ) - σ • r + (1 + σ * lambda) • ones := by
    filter_upwards [Ioi_mem_nhds hτ_pos] with σ hσ
    exact hw_explicit σ (le_of_lt hσ)
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h_eq
  have h_matVec : DifferentiableAt ℝ (fun σ => matVec M (z σ)) τ :=
    (LinearMap.toContinuousLinearMap (matVecLM M)).differentiableAt.comp τ h_diff_z
  have h_r : DifferentiableAt ℝ (fun σ => σ • r) τ :=
    DifferentiableAt.smul_const differentiableAt_id r
  have h_lambda : DifferentiableAt ℝ
      (fun σ => (1 + σ * lambda) • (ones : EuclideanSpace ℝ ι))
      τ := by
    apply DifferentiableAt.smul_const
    apply DifferentiableAt.add
    · exact differentiableAt_const 1
    · exact DifferentiableAt.mul_const differentiableAt_id lambda
  exact (h_matVec.sub h_r).add h_lambda

private lemma pathDelta_differentiableAt_and_deriv
    {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (hM_symm : M.IsSymm)
    (zε z : ℝ → EuclideanSpace ℝ ι) (τ : ℝ)
    (h_diff_zε : DifferentiableAt ℝ zε τ)
    (h_diff_z : DifferentiableAt ℝ z τ) :
    DifferentiableAt ℝ (pathDelta M zε z) τ ∧
    deriv (pathDelta M zε z) τ = inner ℝ (deriv zε τ - deriv z τ) (matVec M (zε τ - z τ)) := by
  have hzε_deriv : HasDerivAt zε (deriv zε τ) τ := by
    rw [hasDerivAt_deriv_iff]; exact h_diff_zε
  have hz_deriv : HasDerivAt z (deriv z τ) τ := by
    rw [hasDerivAt_deriv_iff]; exact h_diff_z
  have h_chain := pathDelta_hasDerivAt M hM_symm zε z (deriv zε τ) (deriv z τ) τ hzε_deriv hz_deriv
  exact ⟨h_chain.differentiableAt, h_chain.deriv⟩

private lemma posIntegratedTrajectoryRescaled_mirror_equation
    {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι) (ε : ℝ) (hε_pos : 0 < ε)
    (u_eps : ℝ → EuclideanSpace ℝ ι)
    (hu_flow : posDlnGradientFlow M r lambda ε β u_eps)
    (hM_symm : M.IsSymm) (hβ : NonzeroCoordinates β)
    (τ : ℝ) (hlog_pos_ne : Real.log (1 / ε) ≠ 0) :
    matVec M (posIntegratedTrajectoryRescaled ε u_eps τ) =
      posRescaledMirrorVariable ε u_eps τ - posRescaledMirrorVariable ε u_eps 0 +
      τ • r - (τ * lambda) • ones := by
  have hu_pos : ∀ t i, posEffectiveParameter u_eps t i ≠ 0 :=
    posEffectiveParameter_ne_zero M r lambda ε β u_eps hu_flow hε_pos hβ hM_symm
  have hmirror := positive_integrated_mirror_equation M r lambda ε β u_eps
    hu_flow hu_pos hM_symm τ hlog_pos_ne
  apply eq_of_sub_eq_zero
  calc
    matVec M (posIntegratedTrajectoryRescaled ε u_eps τ) -
        (posRescaledMirrorVariable ε u_eps τ - posRescaledMirrorVariable ε u_eps 0 +
          τ • r - (τ * lambda) • ones)
        = -(posRescaledMirrorVariable ε u_eps τ -
            (posRescaledMirrorVariable ε u_eps 0 - τ • r +
              matVec M (posIntegratedTrajectoryRescaled ε u_eps τ) + (τ * lambda) • ones)) := by
      abel
    _ = -(0 : EuclideanSpace ℝ ι) := by rw [← hmirror, sub_self]
    _ = 0 := by simp

private lemma parametricLCP_primal_equation
    {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (z : ℝ → EuclideanSpace ℝ ι) (w : ℝ → EuclideanSpace ℝ ι)
    (τ : ℝ) (hτ_nonneg : 0 ≤ τ)
    (hw_explicit : ∀ σ : ℝ, 0 ≤ σ → w σ = matVec M (z σ) - σ • r + (1 + σ * lambda) • ones) :
    matVec M (z τ) = w τ + τ • r - (1 + τ * lambda) • ones := by
  have hw_eq := hw_explicit τ hτ_nonneg
  calc
    matVec M (z τ) = (matVec M (z τ) - τ • r + (1 + τ * lambda) • ones) +
        τ • r - (1 + τ * lambda) • ones := by abel
    _ = w τ + τ • r - (1 + τ * lambda) • ones := by rw [← hw_eq]

private lemma parametricLCP_primal_difference
    {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (zε z : ℝ → EuclideanSpace ℝ ι) (wε w : ℝ → EuclideanSpace ℝ ι)
    (τ : ℝ)
    (hM_zε : matVec M (zε τ) = wε τ - wε 0 + τ • r - (τ * lambda) • ones)
    (hM_z : matVec M (z τ) = w τ + τ • r - (1 + τ * lambda) • ones) :
    matVec M (zε τ - z τ) = wε τ - w τ + (ones - wε 0) := by
  rw [matVec_sub, hM_zε, hM_z]
  ext i
  simp [euclideanOf, ones]
  ring

private lemma energy_core_cancellation
    {ι : Type*} [Fintype ι]
    (w wε_τ wε_0 dzε dz ones M_diff : EuclideanSpace ℝ ι)
    (hM_diff : M_diff = wε_τ - w + (ones - wε_0)) :
    inner ℝ w (dzε - dz) + inner ℝ (dzε - dz) M_diff =
      inner ℝ dzε wε_τ - inner ℝ dz wε_τ + inner ℝ (dzε - dz) (ones - wε_0) := by
  set D := dzε - dz
  calc
    inner ℝ w D + inner ℝ D M_diff
    = inner ℝ w D + inner ℝ D (wε_τ - w + (ones - wε_0)) := by rw [hM_diff]
    _ = inner ℝ w D + (inner ℝ D (wε_τ - w) + inner ℝ D (ones - wε_0)) := by
      rw [inner_add_right]
    _ = inner ℝ w D + ((inner ℝ D wε_τ - inner ℝ D w) + inner ℝ D (ones - wε_0)) := by
      simp [inner_sub_right]
    _ = (inner ℝ w D - inner ℝ D w) + inner ℝ D wε_τ + inner ℝ D (ones - wε_0) := by ring
    _ = 0 + inner ℝ D wε_τ + inner ℝ D (ones - wε_0) := by
      rw [real_inner_comm w D]
      ring
    _ = (inner ℝ dzε wε_τ - inner ℝ dz wε_τ) + inner ℝ D (ones - wε_0) := by
      dsimp [D]
      rw [inner_sub_left, zero_add]

private lemma energy_product_rule_identity
    {ι : Type*} [Fintype ι]
    (φ : ℝ → ℝ) (w zε z : ℝ → EuclideanSpace ℝ ι) (Δε : ℝ → ℝ) (τ : ℝ)
    (T1_plus_T3_plus_T4b : ℝ) (M_diff : EuclideanSpace ℝ ι)
    (h_diff_φ : DifferentiableAt ℝ φ τ)
    (h_diff_w : DifferentiableAt ℝ w τ)
    (h_diff_zε : DifferentiableAt ℝ zε τ)
    (h_diff_z : DifferentiableAt ℝ z τ)
    (h_diff_Δε : DifferentiableAt ℝ Δε τ)
    (h_deriv_Δε : deriv Δε τ = inner ℝ (deriv zε τ - deriv z τ) M_diff)
    (h_core : inner ℝ (w τ) (deriv zε τ - deriv z τ) +
      inner ℝ (deriv zε τ - deriv z τ) M_diff = T1_plus_T3_plus_T4b) :
    deriv (fun σ => φ σ * (inner ℝ (w σ) (zε σ - z σ) + Δε σ)) τ -
      inner ℝ (deriv (fun σ => φ σ • w σ) τ) (zε τ - z τ)
    = deriv φ τ * Δε τ + φ τ * T1_plus_T3_plus_T4b := by
  have h_diff_inner : DifferentiableAt ℝ (fun σ => inner ℝ (w σ) (zε σ - z σ)) τ :=
    h_diff_w.inner ℝ (h_diff_zε.sub h_diff_z)
  have h_diff_E : DifferentiableAt ℝ (fun σ => inner ℝ (w σ) (zε σ - z σ) + Δε σ) τ :=
    h_diff_inner.add h_diff_Δε
  have h_deriv_prod : deriv (fun σ => φ σ * (inner ℝ (w σ) (zε σ - z σ) + Δε σ)) τ =
      deriv φ τ * (inner ℝ (w τ) (zε τ - z τ) + Δε τ) +
      φ τ * deriv (fun σ => inner ℝ (w σ) (zε σ - z σ) + Δε σ) τ := by
    exact deriv_mul h_diff_φ h_diff_E
  have h_deriv_vec : deriv (fun σ => φ σ • w σ) τ = deriv φ τ • w τ + φ τ • deriv w τ :=
    (deriv_smul h_diff_φ h_diff_w).trans (add_comm _ _)
  have h_deriv_E_sum : deriv (fun σ => inner ℝ (w σ) (zε σ - z σ) + Δε σ) τ =
      deriv (fun σ => inner ℝ (w σ) (zε σ - z σ)) τ + deriv Δε τ := by
    exact deriv_add h_diff_inner h_diff_Δε
  have h_deriv_inner : deriv (fun σ => inner ℝ (w σ) (zε σ - z σ)) τ =
      inner ℝ (deriv w τ) (zε τ - z τ) + inner ℝ (w τ) (deriv zε τ - deriv z τ) := by
    have hw : HasDerivAt w (deriv w τ) τ := by rw [hasDerivAt_deriv_iff]; exact h_diff_w
    have hzε : HasDerivAt zε (deriv zε τ) τ := by rw [hasDerivAt_deriv_iff]; exact h_diff_zε
    have hz : HasDerivAt z (deriv z τ) τ := by rw [hasDerivAt_deriv_iff]; exact h_diff_z
    have h_inner := hw.inner ℝ (hzε.sub hz)
    simpa [add_comm] using h_inner.deriv
  calc
    deriv (fun σ => φ σ * (inner ℝ (w σ) (zε σ - z σ) + Δε σ)) τ -
      inner ℝ (deriv (fun σ => φ σ • w σ) τ) (zε τ - z τ)
    = (deriv φ τ * (inner ℝ (w τ) (zε τ - z τ) + Δε τ) +
        φ τ * deriv (fun σ => inner ℝ (w σ) (zε σ - z σ) + Δε σ) τ) -
      inner ℝ (deriv φ τ • w τ + φ τ • deriv w τ) (zε τ - z τ) := by
      rw [h_deriv_prod, h_deriv_vec]
    _ = (deriv φ τ * (inner ℝ (w τ) (zε τ - z τ) + Δε τ) +
        φ τ * (deriv (fun σ => inner ℝ (w σ) (zε σ - z σ)) τ + deriv Δε τ)) -
      (deriv φ τ * inner ℝ (w τ) (zε τ - z τ) + φ τ * inner ℝ (deriv w τ) (zε τ - z τ)) := by
      rw [h_deriv_E_sum]
      simp [inner_add_left, inner_smul_left]
    _ = deriv φ τ * Δε τ +
        φ τ * (deriv (fun σ => inner ℝ (w σ) (zε σ - z σ)) τ -
          inner ℝ (deriv w τ) (zε τ - z τ) + deriv Δε τ) := by ring
    _ = deriv φ τ * Δε τ +
        φ τ * (inner ℝ (w τ) (deriv zε τ - deriv z τ) + deriv Δε τ) := by
      rw [h_deriv_inner]; ring
    _ = deriv φ τ * Δε τ +
        φ τ * (inner ℝ (w τ) (deriv zε τ - deriv z τ) +
          inner ℝ (deriv zε τ - deriv z τ) M_diff) := by
      rw [h_deriv_Δε]
    _ = deriv φ τ * Δε τ + φ τ * T1_plus_T3_plus_T4b := by rw [h_core]

/-- The dual variable of the parametric problem, written out: `w = M z - τ r + (1 + τ λ) 𝟙`. -/
private lemma isParametricLCP_dual_eq {M : Matrix ι ι ℝ} {r z w : EuclideanSpace ℝ ι}
    {lambda τ : ℝ} (h : isParametricLCP M r lambda τ z w) :
    w = matVec M z - τ • r + (1 + τ * lambda) • ones := by
  rw [show w = _ from h.1]
  ext i
  simp [parametricLcpQ, ones, euclideanOf, matVec]
  ring

/-- The derivative of the energy weight `φ(σ) = 1 / (1 + σ λ)`. -/
private lemma hasDerivAt_one_div_one_add_mul {lambda τ : ℝ} (h : 1 + τ * lambda ≠ 0) :
    HasDerivAt (fun σ : ℝ => 1 / (1 + σ * lambda)) (-lambda / (1 + τ * lambda) ^ 2) τ := by
  simpa [one_div] using (((hasDerivAt_id τ).mul_const lambda).const_add 1).fun_inv h

/-- **The energy identity** (Section 4.6 of `docs/Lasso.md`, Eqs. (788)-(791)). At a point `τ > 0`
where the scaled primal path `z` is differentiable, the product rule, the integrated mirror
equation for `M zᵋ(τ)` and the defining equation of the linear complementarity problem for
`M z(τ)` give, with `φ(σ) = 1 / (1 + σ λ)`,
`(φ (⟨w, zᵋ - z⟩ + Δᵋ))' - ⟨(φ w)', zᵋ - z⟩
  = φ' Δᵋ + φ (⟨zᵋ', wᵋ⟩ - ⟨z', wᵋ⟩ + ⟨zᵋ' - z', 𝟙 - wᵋ(0)⟩)`. -/
private lemma deriv_energy_sub_inner_deriv_dual_eq
    {M : Matrix ι ι ℝ} {r β : EuclideanSpace ℝ ι} {lambda ε τ : ℝ}
    {u z w : ℝ → EuclideanSpace ℝ ι} (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : posDlnGradientFlow M r lambda ε β u) (hε : 0 < ε) (hlog : Real.log (1 / ε) ≠ 0)
    (hw : ∀ σ : ℝ, 0 ≤ σ → w σ = matVec M (z σ) - σ • r + (1 + σ * lambda) • ones)
    (hτ : 0 < τ) (hz : DifferentiableAt ℝ z τ) :
    deriv (fun σ => 1 / (1 + σ * lambda) *
        (inner ℝ (w σ) (posIntegratedTrajectoryRescaled ε u σ - z σ) +
          pathDelta M (posIntegratedTrajectoryRescaled ε u) z σ)) τ -
      inner ℝ (deriv (fun σ => (1 / (1 + σ * lambda)) • w σ) τ)
        (posIntegratedTrajectoryRescaled ε u τ - z τ) =
    deriv (fun σ => 1 / (1 + σ * lambda)) τ *
        pathDelta M (posIntegratedTrajectoryRescaled ε u) z τ +
      1 / (1 + τ * lambda) *
        (inner ℝ (deriv (posIntegratedTrajectoryRescaled ε u) τ) (posRescaledMirrorVariable ε u τ) +
          -inner ℝ (deriv z τ) (posRescaledMirrorVariable ε u τ) +
          inner ℝ (deriv (posIntegratedTrajectoryRescaled ε u) τ - deriv z τ)
            (ones - posRescaledMirrorVariable ε u 0)) := by
  have hden : 1 + τ * lambda ≠ 0 := by nlinarith [hdata.lambda_nonneg]
  have hzε : DifferentiableAt ℝ (posIntegratedTrajectoryRescaled ε u) τ :=
    posIntegratedTrajectoryRescaled_differentiableAt ε u hu.cont_diff.continuous τ hlog
  obtain ⟨hΔ, hΔ'⟩ := pathDelta_differentiableAt_and_deriv M
    hdata.psd.isHermitian.isSymm _ z τ hzε hz
  refine energy_product_rule_identity _ w _ z _ τ _ _
    (hasDerivAt_one_div_one_add_mul hden).differentiableAt
    (parametricLCP_dual_differentiableAt M r lambda z w τ hτ hw hz) hzε hz hΔ hΔ' ?_
  rw [energy_core_cancellation (w τ) _ _ _ _ ones _
    (parametricLCP_primal_difference M r lambda _ z (posRescaledMirrorVariable ε u) w τ
      (posIntegratedTrajectoryRescaled_mirror_equation M r lambda β ε hε u hu
        hdata.psd.isHermitian.isSymm hβ τ hlog)
      (parametricLCP_primal_equation M r lambda z w τ hτ.le hw)), sub_eq_add_neg]

/--
**Energy complementarity bound from an upper bound on `-⟪z'(τ), mirror variable⟫`.** The a.e.
bound behind `energy_complementarity_bound` and `energy_complementarity_bound_of_monotone`, with
the "Term 3" estimate `h3_bound` (the conclusion of
`pos_delta_bound_3` or `pos_delta_bound_3_of_monotone`) taken as a hypothesis.

Helper lemma for `positive_energy_differential_inequality`.
Shows that the algebraic sum of the remaining product rule terms is exactly bounded by
the complementarity bound from `positive_delta_differential_inequality`.
We also assert that `C` is at least `‖r‖_M†` so that it can bound both parts simultaneously.

Informal proof reference: `docs/Lasso.md`, Section 4.6, Eq. (4.14) and Eq. (789).
The product rule on `Eᵋ(τ)/(1+τ*λ)` yields terms involving `w(τ)` and `(zε - z)'`, and
the derivative of `Δᵋ(τ)`. Their sum algebraically simplifies to exactly the first four
complementarity defect terms analyzed in Eq. (4.14). These defect terms are uniformly
bounded by `C * [ 1/log(1/ε) * (1 + (z↑)') + (z↓)' ]` as established by the global bound
in `positive_delta_differential_inequality`.
-/
-- `hdual` documents the dual-regularity assumption on `w`; the proof only needs the
-- pointwise selection `hdual_selected`, so the linter flags it as unused.
private lemma energy_complementarity_bound_of_neg_inner_mirror_le
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h3_bound : ∃ C3 > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        - inner ℝ (deriv (scaledPrimalPath x_lasso) τ)
            (posRescaledMirrorVariable ε (u ε) τ)
        ≤ C3 * (1 / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
          deriv (positiveZDownward x_lasso) τ)) :
    ∃ C > 0, pseudoInverseSeminorm Mdagger r ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ -
        inner ℝ (deriv (fun σ => (1 / (1 + σ * lambda)) • w σ) τ)
          (posIntegratedTrajectoryRescaled ε (u ε) τ - scaledPrimalPath x_lasso τ)
        ≤ C *
          (1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  have hw_explicit : ∀ τ : ℝ, 0 ≤ τ →
      w τ = matVec M (scaledPrimalPath x_lasso τ) - τ • r + (1 + τ * lambda) • ones :=
    fun τ hτ => isParametricLCP_dual_eq (hdual_selected τ hτ)
  have h_comp_zero := complementary_slackness_derivative M r lambda x_lasso w hdual_selected
  obtain ⟨C1, hC1_pos, h1⟩ := pos_delta_bound_1 M r lambda β u hu
  obtain ⟨C3, hC3_pos, h3⟩ := h3_bound
  refine ⟨max (max C1 C3) (pseudoInverseSeminorm Mdagger r),
    lt_max_of_lt_left (lt_max_of_lt_left hC1_pos), le_max_right _ _, fun s hs δ hδ => ?_⟩
  filter_upwards [h1 s hs, h3 s hs, Ioo_mem_nhdsGT one_pos,
    pos_delta_bound_4 M r lambda β s hs u hdata hβ hu x_lasso hx_lasso h_lipschitz δ hδ]
    with ε h1ε h3ε hε h4ε
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε.1 hε.2)
  -- The identity holds where the scaled primal path is differentiable, hence almost everywhere;
  -- the point `τ = 0` is a null set.
  filter_upwards [scaledPrimalPath_ae_differentiable hs h_regular,
    (Set.countable_singleton (0 : ℝ)).ae_notMem volume] with τ hdiff hτ0 hτ
  have hτ_pos : 0 < τ := hτ.1.lt_of_ne' hτ0
  have hden : 1 ≤ 1 + τ * lambda :=
    le_add_of_nonneg_right (mul_nonneg hτ.1 hdata.lambda_nonneg)
  have hφ' : deriv (fun σ : ℝ => 1 / (1 + σ * lambda)) τ ≤ 0 := by
    rw [(hasDerivAt_one_div_one_add_mul (zero_lt_one.trans_le hden).ne').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hdata.lambda_nonneg) (sq_nonneg _)
  have hΔ : 0 ≤ pathDelta M (posIntegratedTrajectoryRescaled ε (u ε))
      (scaledPrimalPath x_lasso) τ :=
    mul_nonneg (by norm_num) (inner_matVec_self_nonneg hdata.psd _)
  have h4 : inner ℝ (deriv (posIntegratedTrajectoryRescaled ε (u ε)) τ -
      deriv (scaledPrimalPath x_lasso) τ) (ones - posRescaledMirrorVariable ε (u ε) 0) ≤ δ := by
    have h := h4ε τ hτ
    rw [← hw_explicit τ hτ.1, h_comp_zero τ hτ.1] at h
    linarith only [h]
  have hz' := positiveZ_deriv_nonneg x_lasso τ hτ.1 h_regular
  refine (deriv_energy_sub_inner_deriv_dual_eq hdata hβ (hu ε hε.1) hε.1 hlog.ne' hw_explicit
    hτ_pos (hdiff hτ)).trans_le ?_
  exact energy_deriv_bound_algebra C1 C3 _ _ _ _ δ _ _ _ _ _ _ hC1_pos hC3_pos
    ((le_max_left C1 C3).trans (le_max_left _ _)) ((le_max_right C1 C3).trans (le_max_left _ _))
    hδ hlog hz'.1 hz'.2 (by positivity) ((div_le_one (by positivity)).2 hden) hφ' hΔ
    (h1ε τ hτ) (h3ε τ hτ) h4

/--
Helper lemma for `positive_energy_differential_inequality`.
Shows that the algebraic sum of the remaining product rule terms is exactly bounded by
the complementarity bound from `positive_delta_differential_inequality`.
We also assert that `C` is at least `‖r‖_M†` so that it can bound both parts simultaneously.

Informal proof reference: `docs/Lasso.md`, Section 4.6, Eq. (4.14) and Eq. (789).
The product rule on `Eᵋ(τ)/(1+τ*λ)` yields terms involving `w(τ)` and `(zε - z)'`, and
the derivative of `Δᵋ(τ)`. Their sum algebraically simplifies to exactly the first four
complementarity defect terms analyzed in Eq. (4.14). These defect terms are uniformly
bounded by `C * [ 1/log(1/ε) * (1 + (z↑)') + (z↓)' ]` as established by the global bound
in `positive_delta_differential_inequality`.
-/
-- `hdual` documents the dual-regularity assumption on `w`; the proof only needs the
-- pointwise selection `hdual_selected`, so the linter flags it as unused.
lemma energy_complementarity_bound
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso) :
    ∃ C > 0, pseudoInverseSeminorm Mdagger r ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ -
        inner ℝ (deriv (fun σ => (1 / (1 + σ * lambda)) • w σ) τ)
          (posIntegratedTrajectoryRescaled ε (u ε) τ - scaledPrimalPath x_lasso τ)
        ≤ C *
          (1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  exact energy_complementarity_bound_of_neg_inner_mirror_le M Mdagger r lambda β u hdata hβ hu
    x_lasso hx_lasso w hdual_selected h_regular h_lipschitz
    (pos_delta_bound_3 M r lambda β u hdata hβ hu x_lasso h_regular
      fun τ' i' hτ' h_diff =>
        scaledPrimalPath_deriv_locally_constant x_lasso h_local_affine τ' i' hτ' h_diff)

/--
Monotone-case analogue of `energy_complementarity_bound`: the same a.e. bound on the energy
derivative, with `h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso`
replaced by coordinatewise monotonicity `h_mono` of `z = scaledPrimalPath x_lasso`.

Informal proof: identical to `energy_complementarity_bound`'s proof, except the internal
construction of `h_piecewise_deriv` from `h_local_affine` (via
`scaledPrimalPath_deriv_locally_constant`) and the subsequent call to `pos_delta_bound_3` are
replaced by a direct call to `pos_delta_bound_3_of_monotone` with `h_mono`. Citation:
`docs/Lasso.md`, Sec. 4.6, Eq. (4.14) and Eq. (789), and Sec. 3.1/4.7 for the monotone
specialization.
-/
-- `hdual` documents the dual-regularity assumption on `w`; the proof only needs the
-- pointwise selection `hdual_selected`, so the linter flags it as unused.
@[nolint unusedArguments]
lemma energy_complementarity_bound_of_monotone
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    ∃ C > 0, pseudoInverseSeminorm Mdagger r ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ -
        inner ℝ (deriv (fun σ => (1 / (1 + σ * lambda)) • w σ) τ)
          (posIntegratedTrajectoryRescaled ε (u ε) τ - scaledPrimalPath x_lasso τ)
        ≤ C *
          (1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  exact energy_complementarity_bound_of_neg_inner_mirror_le M Mdagger r lambda β u hdata hβ hu
    x_lasso hx_lasso w hdual_selected h_regular h_lipschitz
    (pos_delta_bound_3_of_monotone M r lambda β u hdata hβ hu x_lasso hx_lasso h_regular h_mono)

/-- **Energy differential inequality from the complementarity bound.** The inequality behind
`positive_energy_differential_inequality` and its monotone version, with the
complementarity bound `h_comp` (the conclusion of `energy_complementarity_bound` or its monotone
version) taken as a hypothesis. -/
private theorem positive_energy_differential_inequality_of_complementarity_bound
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (h_comp : ∃ C > 0, pseudoInverseSeminorm Mdagger r ≤ C ∧
      ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ -
        inner ℝ (deriv (fun σ => (1 / (1 + σ * lambda)) • w σ) τ)
          (posIntegratedTrajectoryRescaled ε (u ε) τ - scaledPrimalPath x_lasso τ)
        ≤ C *
          (1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ
        ≤ C *
          (Real.sqrt (2 * pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) τ) +
            1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  obtain ⟨C, hC_pos, hC_ge, h_bound⟩ := h_comp
  use C, hC_pos
  intro s hs δ hδ
  filter_upwards [h_bound s hs δ hδ] with ε hε
  filter_upwards [hε] with τ hτε
  intro hτ
  let Δ := pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
    (scaledPrimalPath x_lasso) τ
  have h_dual := dual_path_derivative_inner_bound M Mdagger r lambda w
    (scaledPrimalPath x_lasso) (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
    hdata.psd hdual τ hτ.1
  have h_sum := add_le_add
    (h_dual.trans (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)))
    (hτε hτ)
  calc
    deriv
      (fun σ =>
        (1 / (1 + σ * lambda)) *
          (inner ℝ (w σ)
              (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
            pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) σ)) τ
    = inner ℝ (deriv (fun σ => (1 / (1 + σ * lambda)) • w σ) τ)
        (posIntegratedTrajectoryRescaled ε (u ε) τ - scaledPrimalPath x_lasso τ) +
      (deriv
        (fun σ =>
          (1 / (1 + σ * lambda)) *
            (inner ℝ (w σ)
                (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
              pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                (scaledPrimalPath x_lasso) σ)) τ -
        inner ℝ (deriv (fun σ => (1 / (1 + σ * lambda)) • w σ) τ)
          (posIntegratedTrajectoryRescaled ε (u ε) τ - scaledPrimalPath x_lasso τ)) := by ring
    _ ≤ C * Real.sqrt (2 * Δ) +
        (C * (1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
          deriv (positiveZDownward x_lasso) τ) + δ) := h_sum
    _ = C * (Real.sqrt (2 * Δ) +
          1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
          deriv (positiveZDownward x_lasso) τ) + δ := by ring

/--
Section 4.6 energy differential inequality for
`Eᵋ(s)=<w(s),zᵋ(s)-z(s)>+Δᵋ(s)`.

Informal proof reference: `docs/Lasso.md`, Section 4.6, Eq. (806).
The derivative of the scaled energy expands by the product rule. The first term is
controlled by the dual-path derivative bound from Lemma 4.11 and the Cauchy-Schwarz
inequality (yielding `‖r‖_M† * ‖zᵋ(s) - z(s)‖_M = ‖r‖_M† * sqrt(2 * Δᵋ(s))`).
The remaining terms precisely match the complementarity defects analyzed in Eq. (4.14),
which are bounded globally by `positive_delta_differential_inequality`.
Summing these bounds gives the final total differential inequality.
-/
theorem positive_energy_differential_inequality
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ
        ≤ C *
          (Real.sqrt (2 * pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) τ) +
            1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  exact positive_energy_differential_inequality_of_complementarity_bound M Mdagger r lambda u hdata
    x_lasso w hdual
    (energy_complementarity_bound M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso w
      hdual_selected h_regular h_lipschitz h_local_affine)

/-- Monotone-case analogue of `positive_energy_differential_inequality`: identical statement
and proof, with `energy_complementarity_bound` replaced by
`energy_complementarity_bound_of_monotone` (the only ingredient sensitive to
`h_local_affine`/`h_mono`; `dual_path_derivative_inner_bound`'s Cauchy-Schwarz step is
unaffected by monotonicity). Citation: `docs/Lasso.md`, Sec. 4.6, Eq. (806)/(789), and
Sec. 3.1/4.7 for the monotone specialization. -/
theorem positive_energy_differential_inequality_of_monotone
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ
        ≤ C *
          (Real.sqrt (2 * pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) τ) +
            1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  exact positive_energy_differential_inequality_of_complementarity_bound M Mdagger r lambda u hdata
    x_lasso w hdual
    (energy_complementarity_bound_of_monotone M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso
      w hdual_selected h_regular h_lipschitz h_mono)

/--
Helper lemma: The initial positive energy $E^\varepsilon(0)$ is exactly zero.

Informal proof:
The energy is defined as $E^\varepsilon(s) =
\langle w(s), z^\varepsilon(s) - z(s) \rangle + \Delta^\varepsilon(s)$.
At $s=0$, the scaled trajectory $z^\varepsilon(0)$ is $0$ because the unscaled trajectory
$u^\varepsilon(t)$ has initial condition $u^\varepsilon(0) = \sqrt{\varepsilon}\alpha$,
which means $x^\varepsilon(0) = \varepsilon \alpha^2$.
When integrating $x^\varepsilon$ from $0$ to $0$, we get $0$. Thus $z^\varepsilon(0) = 0$.
Similarly, the lasso minimizer at $\mu=0$ is $x(0) = 0$, so $z(0) = 0$.
Since $z^\varepsilon(0) - z(0) = 0$, both the inner product and the $\Delta$ term
(which is $\frac{1}{2}\|0\|_M^2$) vanish.
Therefore, $E^\varepsilon(0) = 0$.
-/
lemma initial_positive_energy_zero
    (M : Matrix ι ι ℝ) (ε : ℝ) (u : ℝ → EuclideanSpace ℝ ι)
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (w : ℝ → EuclideanSpace ℝ ι) :
    inner ℝ (w 0) (posIntegratedTrajectoryRescaled ε u 0 - scaledPrimalPath x_lasso 0) +
      pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε u ρ)
        (scaledPrimalPath x_lasso) 0 = 0 := by
  have hz_int : posIntegratedTrajectory u 0 = 0 := by
    ext i; simp [posIntegratedTrajectory, euclideanOf]
  have h_diff_zero : posIntegratedTrajectoryRescaled ε u 0 - scaledPrimalPath x_lasso 0 = 0 := by
    have ht0 : posTimeFromRescaled ε 0 = 0 := by dsimp [posTimeFromRescaled]; ring
    simp [posIntegratedTrajectoryRescaled, scaledPrimalPath, ht0, hz_int]
  simp [h_diff_zero, pathDelta_zero M ε u x_lasso]

/--
Helper lemma: The positive lasso objective gap is exactly $1/s^2$ times
the energy $E^\varepsilon(s)$.

Informal proof reference: `docs/Lasso.md`, Eq. (782).
By the second-order Taylor expansion of the quadratic function $g_s(x) = \operatorname{Lasso}(x, s)$
over the non-negative orthant (where $\|x\|_1 = \langle \mathbb{1}, x \rangle$), we have:
$g_s(x) - g_s(y) = \langle \nabla g_s(y), x - y \rangle + \frac{1}{2}\|x - y\|_M^2$.
At the minimizer $y = x(s) = z(s)/s$, the gradient is $\nabla g_s(x(s)) = v(s) = w(s)/s$.
Substituting $x = \bar{x}^\varepsilon(s) = z^\varepsilon(s)/s$, the objective difference becomes:
$\frac{1}{s^2} \left[ \langle w(s), z^\varepsilon(s) - z(s) \rangle +
  \frac{1}{2}\|z^\varepsilon(s) - z(s)\|_M^2 \right]$,
which is exactly $\frac{1}{s^2} E^\varepsilon(s)$.
To formally prove this in Lean, apply `positiveLassoObjective_eq` to both $x$ and $y$,
subtract them, and use `quadratic_expansion` from `LCP.lean` to group the quadratic forms.
-/
lemma positiveLassoObjective_eq_energy
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (s : ℝ)
    (z zε : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (hx_nonneg : Nonnegative (s⁻¹ • z)) (hxE_nonneg : Nonnegative (s⁻¹ • zε))
    (hw_eq : matVec M (s⁻¹ • z) + lcpQ r lambda s = s⁻¹ • w)
    (hM_symm : M.IsSymm) :
    positiveLassoObjective M r lambda s (s⁻¹ • zε) - positiveLassoObjective M r lambda s (s⁻¹ • z) =
      s⁻¹ ^ 2 * (inner ℝ w (zε - z) + (1 / 2 : ℝ) * inner ℝ (zε - z) (matVec M (zε - z))) := by
  rw [positiveLassoObjective_eq M r lambda s (s⁻¹ • zε) hxE_nonneg,
    positiveLassoObjective_eq M r lambda s (s⁻¹ • z) hx_nonneg,
    quadratic_expansion M (lcpQ r lambda s) (s⁻¹ • z) (s⁻¹ • zε) hM_symm, hw_eq]
  rw [(smul_sub s⁻¹ zε z).symm, matVec_smul_eq, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right]
  ring

end Lasso
