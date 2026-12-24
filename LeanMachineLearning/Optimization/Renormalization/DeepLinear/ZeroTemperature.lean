/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Instances.Matrix

/-!
# Zero temperature limits of the infinite width predictor of deep linear networks

At inverse temperature `β`, with weight decay `λ(β) = β^ω`, the infinite width predictor of a depth
`L` linear network is the Gaussian process posterior with every prior variance divided by
`β λ(β)`. With train kernel `K`, train-test kernel `R`, test kernel `K'`, readout variance `σ` and
targets `Y`, its mean and covariance are `R_βᵀ Γ⁻¹ Y` and `σ_β (K'_β - R_βᵀ Γ⁻¹ R_β)`, where
`Γ = K_β + 1 / (β σ_β)`, `K_β = β^(-(L-1)(1+ω)) K` and `σ_β = β^(-(1+ω)) σ`.

J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), Eqs. (D.249)-(D.253).

## Main results

* `Matrix.tendsto_inv_add_smul_one_atTop`: `(K + t)⁻¹ → 0` as `t → ∞`, for any square `K`.
* `NeuralNetwork.DeepLinear.tendsto_predictorMean_zeroTemperature`: (D.252).
* `NeuralNetwork.DeepLinear.tendsto_predictorCov_zeroTemperature`: (D.253).
-/

public section

open Filter Real
open scoped Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The resolvent vanishes at infinity. No assumption on the matrix is needed. -/
theorem tendsto_inv_add_smul_one_atTop (K : Matrix n n ℝ) :
    Tendsto (fun t : ℝ => (K + t • 1)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t⁻¹ • K + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const K).add_const (1 : Matrix n n ℝ)
  have h2 : Tendsto (fun t : ℝ => (t⁻¹ • K + 1)⁻¹) atTop (𝓝 1) := by
    have hinv : ContinuousAt Inv.inv (1 : Matrix n n ℝ) := by
      refine continuousAt_matrix_inv _ ?_
      rw [det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    have h := hinv.tendsto.comp h1
    rw [inv_one] at h
    exact h
  have h3 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul h2
  rw [zero_smul] at h3
  refine h3.congr' ?_
  have hdet : ∀ᶠ t : ℝ in atTop, IsUnit (t⁻¹ • K + 1).det := by
    have h := (continuous_id.matrix_det.tendsto (1 : Matrix n n ℝ)).comp h1
    rw [id_eq, det_one] at h
    exact (h.eventually_ne one_ne_zero).mono fun t ht => isUnit_iff_ne_zero.mpr ht
  filter_upwards [hdet, eventually_gt_atTop 0] with t ht htpos
  refine (inv_eq_left_inv ?_).symm
  rw [show K + t • 1 = t • (t⁻¹ • K + 1) by
    rw [smul_add, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul],
    smul_mul_smul_comm, inv_mul_cancel₀ htpos.ne', one_smul, nonsing_inv_mul _ ht]

end Matrix

namespace NeuralNetwork.DeepLinear

open Matrix

variable {p q : Type*} [Fintype p] [DecidableEq p]

private lemma tendsto_inv_add_rpow {K : Matrix p p ℝ} (hK : K.PosDef) {c : ℝ} (hc : 0 < c)
    (e : ℝ) :
    Tendsto (fun β : ℝ => (K + (c * β ^ e) • 1)⁻¹) atTop
      (𝓝 (if 0 < e then 0 else if e = 0 then (K + c • 1)⁻¹ else K⁻¹)) := by
  have hcont : ∀ t : ℝ, (K + t • 1).det ≠ 0 →
      ContinuousAt (fun t : ℝ => (K + t • 1)⁻¹) t := fun t ht => by
    refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) (by fun_prop)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ht
  split_ifs with hpos h0
  · exact (tendsto_inv_add_smul_one_atTop K).comp
      ((tendsto_rpow_atTop hpos).const_mul_atTop hc)
  · simp [h0]
  · have he : e < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
    have ht : Tendsto (fun β : ℝ => c * β ^ e) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).const_mul c
    have h := (hcont 0 (by simpa using hK.det_pos.ne')).tendsto.comp ht
    simpa [Function.comp_def] using h

/-- The finite temperature predictor in terms of a single ridge `c β^(L(1+ω)-1)`. -/
private lemma inv_temperature_gamma {K : Matrix p p ℝ} {σ β ω : ℝ} (L : ℕ) (hβ : 0 < β) :
    (β ^ (-((L - 1) * (1 + ω))) • K + (β * (β ^ (-(1 + ω)) * σ))⁻¹ • 1)⁻¹ =
      (β ^ (-((L - 1) * (1 + ω))))⁻¹ • (K + (σ⁻¹ * β ^ (L * (1 + ω) - 1)) • 1)⁻¹ := by
  set t := β ^ (-((L - 1) * (1 + ω))) with ht
  have htpos : 0 < t := rpow_pos_of_pos hβ _
  have hridge : (β * (β ^ (-(1 + ω)) * σ))⁻¹ = t * (σ⁻¹ * β ^ (L * (1 + ω) - 1)) := by
    have h1 : β * β ^ (-(1 + ω)) = β ^ (-ω) := by
      conv_lhs => enter [1]; rw [← rpow_one β]
      rw [← rpow_add hβ]; ring_nf
    rw [← mul_assoc, h1, mul_inv, rpow_neg hβ.le, inv_inv, ht, mul_left_comm, ← rpow_add hβ,
      mul_comm]
    ring_nf
  rw [hridge, mul_smul, ← smul_add]
  generalize K + (σ⁻¹ * β ^ (L * (1 + ω) - 1)) • (1 : Matrix p p ℝ) = M
  by_cases hM : IsUnit M.det
  · refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ htpos.ne', one_smul, nonsing_inv_mul _ hM]
  · have htM : ¬IsUnit (t • M).det := by
      rwa [det_smul, IsUnit.mul_iff, and_iff_right ((isUnit_iff_ne_zero.mpr htpos.ne').pow _)]
    rw [nonsing_inv_apply_not_isUnit _ hM, nonsing_inv_apply_not_isUnit _ htM, smul_zero]

/-- **The test set mean at zero temperature** (D.252): it is zero, the ridge predictor or the
ridgeless (least norm) predictor according to the sign of `L (1 + ω) - 1`. -/
theorem tendsto_predictorMean_zeroTemperature {K : Matrix p p ℝ} (hK : K.PosDef)
    (R : Matrix p q ℝ) {o : Type*} (Y : Matrix p o ℝ) {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) (L : ℕ) :
    Tendsto (fun β : ℝ => (β ^ (-((L - 1) * (1 + ω))) • R)ᵀ
        * (β ^ (-((L - 1) * (1 + ω))) • K + (β * (β ^ (-(1 + ω)) * σ))⁻¹ • 1)⁻¹ * Y) atTop
      (𝓝 (Rᵀ * (if 0 < L * (1 + ω) - 1 then 0
        else if (L : ℝ) * (1 + ω) - 1 = 0 then (K + σ⁻¹ • 1)⁻¹ else K⁻¹) * Y)) := by
  have h := tendsto_inv_add_rpow hK (inv_pos.mpr hσ) (L * (1 + ω) - 1)
  have hF : Continuous fun M : Matrix p p ℝ => Rᵀ * M * Y := by fun_prop
  refine ((hF.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have ht : β ^ (-((L - 1) * (1 + ω))) ≠ 0 := (rpow_pos_of_pos hβ _).ne'
  rw [Function.comp_apply, inv_temperature_gamma L hβ, transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- **The test set covariance at zero temperature** (D.253): it vanishes for `ω > -1`, tends to the
Gaussian process covariance `σ (K' - Rᵀ K⁻¹ R)` at `ω = -1` (weight decay `1 / β`), and its
variances diverge for `ω < -1` wherever the latter covariance is positive. -/
theorem tendsto_predictorCov_zeroTemperature {K : Matrix p p ℝ} (hK : K.PosDef)
    (R : Matrix p q ℝ) (K' : Matrix q q ℝ) {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) {L : ℕ} (hL : 0 < L) :
    let C := fun β : ℝ => (β ^ (-(1 + ω)) * σ) • (β ^ (-((L - 1) * (1 + ω))) • K'
      - (β ^ (-((L - 1) * (1 + ω))) • R)ᵀ
        * (β ^ (-((L - 1) * (1 + ω))) • K + (β * (β ^ (-(1 + ω)) * σ))⁻¹ • 1)⁻¹
        * (β ^ (-((L - 1) * (1 + ω))) • R))
    let S := K' - Rᵀ * K⁻¹ * R
    (-1 < ω → Tendsto C atTop (𝓝 0)) ∧ (ω = -1 → Tendsto C atTop (𝓝 (σ • S))) ∧
      (ω < -1 → ∀ i, 0 < S i i → Tendsto (fun β => C β i i) atTop atTop) := by
  intro C S
  set M := fun β : ℝ => K' - Rᵀ * (K + (σ⁻¹ * β ^ (L * (1 + ω) - 1)) • 1)⁻¹ * R with hMdef
  have hC : C =ᶠ[atTop] fun β => (σ * β ^ (-(L * (1 + ω)))) • M β := by
    filter_upwards [eventually_gt_atTop 0] with β hβ
    have ht : β ^ (-((L - 1) * (1 + ω))) ≠ 0 := (rpow_pos_of_pos hβ _).ne'
    have hsplit : β ^ (-(1 + ω)) * β ^ (-((L - 1) * (1 + ω))) = β ^ (-(L * (1 + ω))) := by
      rw [← rpow_add hβ]; ring_nf
    simp only [C, hMdef]
    rw [inv_temperature_gamma L hβ, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
      mul_inv_cancel_right₀ ht, ← smul_sub, smul_smul, mul_right_comm, hsplit, mul_comm]
  have hF : Continuous fun N : Matrix p p ℝ => K' - Rᵀ * N * R := by fun_prop
  have hM : Tendsto M atTop (𝓝 (K' - Rᵀ * (if 0 < L * (1 + ω) - 1 then 0
      else if (L : ℝ) * (1 + ω) - 1 = 0 then (K + σ⁻¹ • 1)⁻¹ else K⁻¹) * R)) :=
    (hF.tendsto _).comp (tendsto_inv_add_rpow hK (inv_pos.mpr hσ) (L * (1 + ω) - 1))
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hS : ω ≤ -1 → Tendsto M atTop (𝓝 S) := fun hω => by
    have hneg : (L : ℝ) * (1 + ω) - 1 < 0 := by nlinarith
    rwa [ite_eq_right (by linarith), ite_eq_right hneg.ne] at hM
  refine ⟨fun hω => ?_, fun hω => ?_, fun hω i hi => ?_⟩
  · have h0 := (tendsto_rpow_neg_atTop (mul_pos hLpos (by linarith : 0 < 1 + ω))).const_mul σ
    have h := h0.smul hM
    rw [mul_zero, zero_smul] at h
    exact h.congr' hC.symm
  · refine ((hS hω.le).const_smul σ).congr' ?_
    filter_upwards [hC] with β hβ
    rw [hβ, hω]; simp
  · have h0 : Tendsto (fun β : ℝ => σ * β ^ (-(L * (1 + ω)))) atTop atTop :=
      (tendsto_rpow_atTop (by nlinarith)).const_mul_atTop hσ
    have hii : Tendsto (fun β => M β i i) atTop (𝓝 (S i i)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hS hω.le) i) i
    refine (h0.atTop_mul_pos hi hii).congr' ?_
    filter_upwards [hC] with β hβ
    rw [hβ]; rfl

end NeuralNetwork.DeepLinear
