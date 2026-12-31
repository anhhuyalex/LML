/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapSMulThreshold
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.HalfspacePartitionUniversality
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TruncatedLogPartitionConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalLowerBound

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintLowerBound
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdRealSection
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian

/-!
# Hard constraints with random patterns that are not Gaussian

Let `σ` be a Gaussian vector of `ℝ^N` with independent coordinates of variance `1 / (2 κ)`, and let
`Z` be the probability, given the patterns `x k`, that `τ k ≤ N ^ (-1/2) x k ⬝ᵥ σ` for all `k ≤ M`.
For `M ≤ α₀ N` with `α₀ < 2` and Gaussian patterns, `N⁻¹ log Z` is close to the replica-symmetric
value `v = F(q₀, ρ₀) + (1 + log (2 κ)) / 2` (`HardConstraintUpperBound`,
`HardConstraintLowerBound`). This file proves the same for patterns whose entries are independent
with mean `0`, variance `1` and bounded third absolute moments, for example random signs. There is
no external field.

The proof uses the results for Gaussian patterns and the universality of the general theory
(`HalfspacePartitionUniversality`), which compares two families of laws of the entries. The variance
`1 / (2 κ)` is moved to the thresholds, so that the constants do not depend on `κ`.

## Main results

* `SpinGlasses.exists_forall_integral_log_max_hardPartition_mem_Icc`: the bounds in mean.
* `SpinGlasses.exists_forall_measureReal_hardPartition_le_of_moments`: the bounds in probability.
* `SpinGlasses.exists_measureReal_hardPartition_le_exp_of_hasSubgaussianMGF`: the bounds outside
  events of exponentially small probability, for sub-Gaussian entries.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real NNReal RealInnerProductSpace Matrix ContDiff SpinGlasses.ConstraintOverlaps
  SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- The Gaussian measure of variance `1 / (2 κ)` of the points that satisfy the constraints is a
standard Gaussian measure with the thresholds `√(2 κ) τ k`. -/
private theorem measureReal_map_setOf_forall_le_eq {N M : ℕ} {κ : ℝ} (hκ : 0 < κ) (τ : Fin M → ℝ)
    (x : Fin M → Fin N → ℝ) :
    ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
        {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ∑ i, x k i * σ i} =
      (Measure.pi fun _ : Fin N => gaussianReal 0 1).real
        {z | ∀ k, √(2 * κ) * τ k ≤ (√(Fintype.card (Fin N)))⁻¹ * (z ⬝ᵥ x k)} := by
  have hm : MeasurableSet {σ : ℝ^N | ∀ k, √(2 * κ) * τ k ≤ (√N)⁻¹ * ∑ i, x k i * σ i} := by
    rw [ofPred_forall]
    exact .iInter fun k => measurableSet_le measurable_const (by fun_prop)
  rw [measureReal_map_inv_smul_setOf_forall_le _ (Real.sqrt_pos.2 (by positivity)) fun k σ => by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm _ (√(2 * κ))⁻¹, ← Finset.mul_sum],
    ← map_pi_eq_stdGaussian, map_measureReal_apply (by fun_prop) hm]
  simp only [preimage_ofPred_eq, dotProduct, Fintype.card_fin, mul_comm]

/-- The free energy of penalties `u` without external field, for a standard Gaussian vector. -/
private theorem log_integral_exp_neg_hamiltonian_eq {N M : ℕ} {κ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    (hu : Continuous u) (hu0 : ∀ y, u y ≤ 0) (x : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ 0 (fun _ => u) x g₀ σ)) =
      N * (Real.log (π / κ) / 2) + Real.log (∫ z, Real.exp (∑ k, u ((√(2 * κ))⁻¹ *
        ((√(Fintype.card (Fin N)))⁻¹ * (z ⬝ᵥ x k)))) ∂Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) := by
  have h1 := integral_map_inv_sqrt_smul_stdGaussian (E := ℝ^N) (s := 2 * κ) (by positivity)
    fun σ => Real.exp (∑ k, u ((√N)⁻¹ * ∑ i, x k i * σ i))
  have hZ := integral_exp_pos (integrable_exp_neg_shcherbinaTirozziHamiltonian (h := 0) hκ
    (u := fun _ : Fin M => u) (fun _ => hu.measurable) (fun _ => hu0) x g₀)
  have h2 : ∫ σ : ℝ^N, Real.exp (∑ k, u ((√N)⁻¹ * ∑ i, x k i * σ i))
      ∂((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y) =
        ∫ z, Real.exp (∑ k, u ((√(2 * κ))⁻¹ * ((√(Fintype.card (Fin N)))⁻¹ * (z ⬝ᵥ x k))))
          ∂Measure.pi fun _ : Fin N => gaussianReal 0 1 := by
    have hc : Continuous fun σ : ℝ^N => Real.exp (∑ k, u ((√N)⁻¹ * ∑ i, x k i * σ i)) := by
      fun_prop
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) hc.aestronglyMeasurable, Fintype.card_fin]
    refine integral_congr_ae (.of_forall fun z => congrArg Real.exp
      (Finset.sum_congr rfl fun k _ => congrArg u ?_))
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∫ z : ℝ^N, Real.exp (-(2 * κ * ‖z‖ ^ 2 / 2)) *
      Real.exp (∑ k, u ((√N)⁻¹ * ∑ i, x k i * z i)) =
        ∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ 0 (fun _ => u) x g₀ σ) := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [shcherbinaTirozziHamiltonian, ← Real.exp_add]
    congr 1
    ring
  rw [h2, h3, finrank_euclideanSpace_fin, mul_div_mul_left _ _ two_ne_zero] at h1
  have h4 : Real.log (κ / Real.pi) = -Real.log (Real.pi / κ) := by rw [← Real.log_inv, inv_div]
  rw [h1, Real.log_mul (by positivity) hZ.ne', Real.log_rpow (by positivity), h4]
  ring

/-- A smooth concave penalty that vanishes on `[τ, ∞)`, whose mean free energy for Gaussian patterns
is at most the replica-symmetric value of the hard constraints plus `ε`. -/
private theorem exists_penalty_integral_log_le {κ₀ κ₁ α₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2)
    (hτ : 0 ≤ τ) (hε : 0 < ε) : ∃ (u : ℝ → ℝ) (D : ℝ) (N₀ : ℕ), ContDiff ℝ ∞ u ∧
      ConcaveOn ℝ univ u ∧ (∀ y, u y ≤ 0) ∧ (∀ y, τ ≤ y → u y = 0) ∧
      (∀ y, -D * (1 + |y|) ≤ u y) ∧ (∀ j, 1 ≤ j → j ≤ 3 → ∀ y, |iteratedDeriv j u y| ≤ D) ∧
      ∀ (N M : ℕ) (κ q₀ ρ₀ : ℝ), N₀ < N → κ₀ ≤ κ → κ ≤ κ₁ → (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 ρ₀ →
      ∫ x, Real.log (∫ z, Real.exp (∑ k, u ((√(2 * κ))⁻¹ *
          ((√(Fintype.card (Fin N)))⁻¹ * (z ⬝ᵥ x k)))) ∂Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) ≤
        N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 +
          ε) := by
  obtain ⟨δ, hδ, hlim⟩ := exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := 0) hκ₀ hα₀ hτ hε
  obtain ⟨u, D, hs, hconc, hu0, huτ, hlow, -, hD⟩ :=
    exists_contDiff_concaveOn_nonpos_eq_zero_of_ge τ hδ 4
  have hdiff (k : ℕ) (hk : k < 4) : Differentiable ℝ (iteratedDeriv k u) :=
    (contDiff_infty.1 hs 4).differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hud : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hdiff 0 (by norm_num)
  obtain ⟨D', hDD', hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hud
    (by simpa only [iteratedDeriv_one] using hD 1 le_rfl (by norm_num))
  obtain ⟨N₀, hN₀⟩ := hlim hconc huτ hlow hdiff hD
  refine ⟨u, D', N₀, hs, hconc, hu0, huτ, hgrow, fun j hj hj3 y =>
    (hD j hj (by omega) y).trans hDD', fun N M κ q₀ ρ₀ hN hκ hκ' hM hq₀ hqρ hcq hcρ => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  push_cast at hM hcq hcρ
  obtain ⟨hint, h1⟩ := hN₀ n M (h := 0) (by omega) rfl ((div_le_iff₀ (by positivity)).2 hM) hκ hκ'
    (by simp) hq₀ hqρ hcq hcρ
  simp only [log_integral_exp_neg_hamiltonian_eq hκ0 hud.continuous hu0] at hint h1
  have hint' := (integrable_const_add_iff.1 hint)
  have h0 := integral_fun_fst (μ := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (n + 1) =>
    gaussianReal 0 1) (ν := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)
    fun x : Fin M → Fin (n + 1) → ℝ => Real.log (∫ z, Real.exp (∑ k, u ((√(2 * κ))⁻¹ *
      ((√(Fintype.card (Fin (n + 1))))⁻¹ * (z ⬝ᵥ x k)))) ∂Measure.pi fun _ : Fin (n + 1) =>
        gaussianReal 0 1)
  rw [probReal_univ, one_smul] at h0
  rw [integral_const_add_of_isProbabilityMeasure _ _ _ hint', h0] at h1
  have hn : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 n.succ_pos
  have h2 := (abs_le.1 h1).2
  have h3 : Real.log (2 * Real.exp 1 * Real.pi) = Real.log 2 + 1 + Real.log Real.pi := by
    rw [Real.log_mul (by positivity) Real.pi_ne_zero, Real.log_mul two_ne_zero (Real.exp_pos 1).ne',
      Real.log_exp]
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, mul_add, inv_mul_cancel_left₀ hn.ne'] at h2
  rw [h3, Real.log_div Real.pi_ne_zero hκ0.ne'] at h2
  rw [Real.log_mul two_ne_zero hκ0.ne', ← inv_mul_le_iff₀ hn]
  linarith only [h2]

/-- The bounds of a smooth concave penalty for a change of the scale by a factor of at most `s₀`. -/
private theorem penalty_comp_mul_bounds {u : ℝ → ℝ} {D s s₀ : ℝ} (hs : 0 < s) (hs₀ : s ≤ s₀)
    (hu : ContDiff ℝ ∞ u) (huc : ConcaveOn ℝ univ u) (hgrow : ∀ y, -D * (1 + |y|) ≤ u y)
    (hD : ∀ j, 1 ≤ j → j ≤ 3 → ∀ y, |iteratedDeriv j u y| ≤ D) :
    ConcaveOn ℝ univ (fun y => u (s * y)) ∧
      (∀ y, -(D * (1 + s₀) ^ 3) * (1 + |y|) ≤ u (s * y)) ∧
      (∀ k y, HasDerivAt (fun y => s ^ k * iteratedDeriv k u (s * y))
        (s ^ (k + 1) * iteratedDeriv (k + 1) u (s * y)) y) ∧
      ∀ j, 1 ≤ j → j ≤ 3 → ∀ y, |s ^ j * iteratedDeriv j u (s * y)| ≤ D * (1 + s₀) ^ 3 := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 1 le_rfl (by norm_num) 0)
  have hs₀0 : 0 < s₀ := hs.trans_le hs₀
  refine ⟨huc.comp_linearMap (LinearMap.mulLeft ℝ s), fun y => ?_, fun k y => ?_,
    fun j hj hj3 y => ?_⟩
  · refine le_trans ?_ (hgrow (s * y))
    simp only [neg_mul, neg_le_neg_iff, mul_assoc, abs_mul, abs_of_pos hs]
    refine mul_le_mul_of_nonneg_left ?_ hD0
    have h1 : 1 + s₀ ≤ (1 + s₀) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
    nlinarith [mul_le_mul_of_nonneg_right hs₀ (abs_nonneg y), abs_nonneg y,
      mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + |y|)]
  · have h := ((contDiff_infty.1 hu (k + 1)).differentiable_iteratedDeriv k
      (by exact_mod_cast k.lt_succ_self) (s * y)).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    refine ((h.comp y ((hasDerivAt_id y).const_mul s)).const_mul (s ^ k)).congr_deriv ?_
    ring
  · rw [abs_mul, abs_of_pos (pow_pos hs j), mul_comm]
    refine mul_le_mul (hD j hj hj3 _) ?_ (pow_nonneg hs.le j) hD0
    exact (pow_le_pow_left₀ hs.le (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj3)

/-- The upper half of the theorem in mean. -/
private theorem exists_forall_integral_log_max_hardPartition_le {κ₀ κ₁ α₀ τ ε : ℝ} (m : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ (β₀ : ℝ) (N₀ : ℕ), 0 ≤ β₀ ∧ ∀ (β : ℝ) (N M : ℕ) (κ q₀ ρ₀ : ℝ), β₀ ≤ β → N₀ ≤ N → κ₀ ≤ κ →
      κ ≤ κ₁ → (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 ρ₀ →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, Integrable (fun x => |x| ^ 3) (μ k i)) → (∀ k i, ∫ x, x ∂μ k i = 0) →
      (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) → (∀ k i, ∫ x, |x| ^ 3 ∂μ k i ≤ m) →
      ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      ∫ x, Real.log (max (Real.exp (-(β * N)))
          (((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i}))
              ∂(Measure.pi fun k => Measure.pi (μ k)) ≤
        N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 +
          ε) := by
  obtain ⟨u, D, N₁, hs, huc, hu0, huτ, hgrow, hD, hu⟩ :=
    exists_penalty_integral_log_le (κ₁ := κ₁) hκ₀ hα₀ hτ (half_pos hε)
  obtain ⟨β₀, N₂, hβ₀, h⟩ := exists_forall_integral_log_max_halfspaces_le_of_integral_log_le
    (max m 2) α₀ (D * (1 + (√(2 * κ₀))⁻¹) ^ 3) (half_pos hε)
  refine ⟨β₀, max (N₁ + 1) N₂, hβ₀, ?_⟩
  intro β N M κ q₀ ρ₀ hβ hN hκ hκ' hM hq₀ hqρ hcq hcρ μ _ hμ hμ1 hμ2 hμ3 τ' hτ'
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hs0 : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  have hss : (√(2 * κ))⁻¹ ≤ (√(2 * κ₀))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by linarith))
  obtain ⟨h1, h2, h3, h4⟩ := penalty_comp_mul_bounds (inv_pos.2 hs0) hss hs huc hgrow hD
  have hg := integrable_abs_pow_three_gaussianReal_and_le
  have key := h (μ := μ) (ν := fun _ _ => gaussianReal 0 1) (t := fun k => √(2 * κ) * τ' k)
    (u := fun _ y => u ((√(2 * κ))⁻¹ * y)) hβ
    (by rw [Fintype.card_fin]; exact (le_max_right _ _).trans hN)
    (by simpa only [Fintype.card_fin] using hM) hμ hμ1 hμ2
    (fun k i => (hμ3 k i).trans (le_max_left _ _)) (fun _ _ => hg.1)
    (fun _ _ => integral_id_gaussianReal) (fun _ _ => integral_sq_gaussianReal_zero_one)
    (fun _ _ => hg.2.trans (le_max_right _ _)) (fun _ => h1) (fun _ _ => hu0 _) (fun _ => h2)
    (fun k y hy => huτ _ ((hτ' k).trans ((le_inv_mul_iff₀ hs0).2 hy)))
    (fun _ => by simpa only [pow_zero, one_mul, iteratedDeriv_zero] using h3 0) (fun _ => h3 1)
    (fun _ => h3 2) (fun _ => h4 1 le_rfl (by norm_num))
    (fun _ => h4 2 (by norm_num) (by norm_num)) (fun _ => h4 3 (by norm_num) le_rfl)
    (f := shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 + ε / 2)
    (by
      have h5 := hu N M κ q₀ ρ₀ ((le_max_left _ _).trans hN) hκ hκ' hM hq₀ hqρ hcq hcρ
      simpa only [Fintype.card_fin] using h5)
  simp only [measureReal_map_setOf_forall_le_eq hκ0]
  simp only [Fintype.card_fin] at key ⊢
  exact key.trans_eq (by ring)

/-- The lower half of the theorem in mean. -/
private theorem exists_forall_le_integral_log_max_hardPartition {κ₀ κ₁ α₀ τ ε β : ℝ} (m : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) (hβ : 0 ≤ β) :
    ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ q₀ ρ₀ : ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ →
      q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 ρ₀ →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, Integrable (fun x => |x| ^ 3) (μ k i)) → (∀ k i, ∫ x, x ∂μ k i = 0) →
      (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) → (∀ k i, ∫ x, |x| ^ 3 ∂μ k i ≤ m) →
      ∀ τ' : Fin M → ℝ, (∀ k, τ' k ≤ τ) →
      N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 - ε) ≤
        ∫ x, Real.log (max (Real.exp (-(β * N)))
          (((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i}))
              ∂(Measure.pi fun k => Measure.pi (μ k)) := by
  obtain ⟨δ, hδ, K, hK, hG⟩ :=
    exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le_of_le_add (κ₁ := κ₁) (h₀ := 0)
      hκ₀ hα₀ hτ (half_pos hε)
  have hs₀ : 0 < √(2 * κ₀) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨p₀, hp₀, N₁, h⟩ := exists_forall_le_integral_log_max_halfspaces_of_measureReal_le
    (√(2 * κ₁) * τ) (max m 2) α₀ hβ (mul_pos hs₀ hδ) (half_pos hε)
  have hlim : Filter.Tendsto (fun N : ℕ => K * Real.exp (-N / K)) Filter.atTop (nhds 0) := by
    simpa only [neg_div, mul_zero, Function.comp_def] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hK)).const_mul K)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (hlim.eventually_le_const hp₀)
  refine ⟨max N₁ N₂, ?_⟩
  intro N M κ q₀ ρ₀ hN hκ hκ' hM hq₀ hqρ hcq hcρ μ _ hμ hμ1 hμ2 hμ3 τ' hτ'
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hss : √(2 * κ₀) ≤ √(2 * κ) := Real.sqrt_le_sqrt (by linarith)
  have hg := integrable_abs_pow_three_gaussianReal_and_le
  have key := h (μ := μ) (ν := fun _ _ => gaussianReal 0 1) (t := fun k => √(2 * κ) * τ' k)
    (by rw [Fintype.card_fin]; exact (le_max_left _ _).trans hN)
    (by simpa only [Fintype.card_fin] using hM) hμ hμ1 hμ2
    (fun k i => (hμ3 k i).trans (le_max_left _ _)) (fun _ _ => hg.1)
    (fun _ _ => integral_id_gaussianReal) (fun _ _ => integral_sq_gaussianReal_zero_one)
    (fun _ _ => hg.2.trans (le_max_right _ _)) (fun k => (mul_le_mul_of_nonneg_left (hτ' k)
      (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hτ))
    (f := shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 - ε / 2)
    ?_
  · simp only [measureReal_map_setOf_forall_le_eq hκ0]
    simp only [Fintype.card_fin] at key ⊢
    exact (le_of_eq (by ring)).trans key
  · have h1 := hG N M κ 0 q₀ ρ₀ hκ hκ' (by simp) hM hq₀ hqρ hcq hcρ
      (fun k => τ' k + (√(2 * κ))⁻¹ * (√(2 * κ₀) * δ))
      fun k => add_le_add (hτ' k) ((inv_mul_le_iff₀ (hs₀.trans_le hss)).2
        (mul_le_mul_of_nonneg_right hss hδ.le))
    refine le_trans (le_of_eq ?_) (h1.trans (hN₂ N ((le_max_right _ _).trans hN)))
    simp only [zero_mul, Real.exp_zero, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, mul_one, measureReal_map_setOf_forall_le_eq hκ0, mul_add, mul_inv_cancel_left₀
        (hs₀.trans_le hss).ne']
    rw [← measureReal_prod_preimage_fst _ (Measure.pi fun _ : Fin N => gaussianReal 0 1)]
    simp only [Fintype.card_fin, preimage_ofPred_eq]

/-- **The hard constraints with random patterns, in mean.** Let the entries of the patterns `x k` be
independent with mean `0`, variance `1` and third absolute moments at most `m`, for example random
signs. Let `(q₀, ρ₀)` be the critical point of the replica-symmetric functional `F` of the hard
constraint without external field, for the load `M / N ≤ α₀ < 2`. Let `Z` be the Gaussian measure of
variance `1 / (2 κ)` of the points that satisfy the constraints `τ' k ≤ N ^ (-1/2) x k ⬝ᵥ σ`. For
all large `β` and `N`, the mean of `N⁻¹ log (max (exp (-β N)) Z)` is at least
`F(q₀, ρ₀) + (1 + log (2 κ)) / 2 - ε` for thresholds `τ' k ≤ τ`, and at most
`F(q₀, ρ₀) + (1 + log (2 κ)) / 2 + ε` for thresholds `τ' k ≥ τ`. The truncation is necessary, since
`Z` can be `0` with positive probability. The bounds for `β` and `N` do not depend on the laws of
the entries. -/
theorem exists_forall_integral_log_max_hardPartition_mem_Icc {κ₀ κ₁ α₀ τ ε : ℝ} (m : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β ≥ β₀, ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ q₀ ρ₀ : ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ →
      (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 ρ₀ →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, Integrable (fun x => |x| ^ 3) (μ k i)) → (∀ k i, ∫ x, x ∂μ k i = 0) →
      (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) → (∀ k i, ∫ x, |x| ^ 3 ∂μ k i ≤ m) →
      ∀ τ' : Fin M → ℝ,
      ((∀ k, τ' k ≤ τ) →
        N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 -
          ε) ≤
        ∫ x, Real.log (max (Real.exp (-(β * N)))
          (((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i}))
              ∂(Measure.pi fun k => Measure.pi (μ k))) ∧
      ((∀ k, τ ≤ τ' k) →
        ∫ x, Real.log (max (Real.exp (-(β * N)))
          (((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i}))
              ∂(Measure.pi fun k => Measure.pi (μ k)) ≤
        N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2 +
          ε)) := by
  obtain ⟨β₀, N₁, hβ₀, hup⟩ := exists_forall_integral_log_max_hardPartition_le (κ₁ := κ₁) m hκ₀ hα₀
    hτ hε
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  obtain ⟨N₂, hlow⟩ := exists_forall_le_integral_log_max_hardPartition (κ₁ := κ₁) m hκ₀ hα₀ hτ hε
    (hβ₀.trans hβ)
  refine ⟨max N₁ N₂, ?_⟩
  intro N M κ q₀ ρ₀ hN hκ hκ' hM hq₀ hqρ hcq hcρ μ _ hμ hμ1 hμ2 hμ3 τ'
  exact ⟨hlow N M κ q₀ ρ₀ ((le_max_right _ _).trans hN) hκ hκ' hM hq₀ hqρ hcq hcρ μ hμ hμ1 hμ2 hμ3
    τ', hup β N M κ q₀ ρ₀ hβ ((le_max_left _ _).trans hN) hκ hκ' hM hq₀ hqρ hcq hcρ μ hμ hμ1 hμ2 hμ3
      τ'⟩

/-- Bounds in probability, from the bounds in mean and from a bound for the deviation of the
truncated logarithm from its mean. -/
private theorem exists_forall_measureReal_hardPartition_le_of_deviation {κ₀ κ₁ α₀ τ ε : ℝ} (m : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ β : ℝ, 0 ≤ β ∧ ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ q₀ ρ₀ : ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ →
      (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 ρ₀ →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, Integrable (fun x => |x| ^ 3) (μ k i)) → (∀ k i, ∫ x, x ∂μ k i = 0) →
      (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) → (∀ k i, ∫ x, |x| ^ 3 ∂μ k i ≤ m) →
      ∀ p : ℝ, (∀ (t : Fin M → ℝ) (X : (Fin M → Fin N → ℝ) → ℝ), (∀ k, t k ≤ √(2 * κ₁) * τ) →
        (∀ x, X x = Real.log (max (Real.exp (-(β * Fintype.card (Fin N))))
          ((Measure.pi fun _ : Fin N => gaussianReal 0 1).real
            {z | ∀ k, t k ≤ (√(Fintype.card (Fin N)))⁻¹ * (z ⬝ᵥ x k)}))) →
        (Measure.pi fun k => Measure.pi (μ k)).real {x | ε / 2 * Fintype.card (Fin N) ≤
          |X x - ∫ y, X y ∂Measure.pi fun k => Measure.pi (μ k)|} ≤ p) →
      ∀ τ' : Fin M → ℝ,
      ((∀ k, τ' k ≤ τ) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i} <
          Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 - ε))} ≤ p) ∧
      ((∀ k, τ ≤ τ' k) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 + ε)) ≤
          ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i}} ≤ p) := by
  obtain ⟨C, hC, hRS⟩ := exists_neg_le_shcherbinaTirozziHardFunctional κ₀ κ₁ α₀ 0 τ hκ₀ hα₀ hτ
  obtain ⟨β₀, hβ₀, h⟩ := exists_forall_integral_log_max_hardPartition_mem_Icc (κ₁ := κ₁) m hκ₀ hα₀
    hτ (half_pos hε)
  obtain ⟨N₀, h⟩ := h (max β₀ (C + ε)) (le_max_left _ _)
  refine ⟨max β₀ (C + ε), hβ₀.trans (le_max_left _ _), max N₀ 1, ?_⟩
  intro N M κ q₀ ρ₀ hN hκ hκ' hM hq₀ hqρ hcq hcρ μ _ hμ hμ1 hμ2 hμ3 p hp τ'
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (le_trans (le_max_right _ _) hN)
  have hRS' := hRS _ κ 0 q₀ ρ₀ (by positivity) ((div_le_iff₀ hN0).2 hM) hκ hκ' (by simp) hq₀ hqρ
    hcq hcρ
  set v : ℝ := shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ + (1 + Real.log (2 * κ)) / 2
  have hmean := h N M κ q₀ ρ₀ ((le_max_left _ _).trans hN) hκ hκ' hM hq₀ hqρ hcq hcρ μ hμ hμ1 hμ2
    hμ3
  have hdev (t : Fin M → ℝ) (ht : ∀ k, t k ≤ τ) := hp (fun k => √(2 * κ) * t k) _
    (fun k => (mul_le_mul_of_nonneg_left (ht k) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hτ)) fun _ => rfl
  simp only [← measureReal_map_setOf_forall_le_eq hκ0] at hdev
  simp only [Fintype.card_fin] at hdev
  refine ⟨fun hτ' => ?_, fun hτ' => ?_⟩
  · have h1 := measureReal_lt_exp_le_of_abs_log_max_sub_le (F := N * v) (η := ε / 2 * N) ?_ ?_
      (hdev τ' hτ')
    · rwa [show N * v - 2 * (ε / 2 * N) = N * (v - ε) by ring] at h1
    · have h2 := mul_le_mul_of_nonneg_right (le_max_right β₀ (C + ε)) hN0.le
      nlinarith [mul_le_mul_of_nonneg_right hRS' hN0.le]
    · exact (le_of_eq (by ring)).trans ((hmean τ').1 hτ')
  · have h1 := measureReal_exp_le_le_of_abs_log_max_sub_le (F := N * v) (η := ε / 2 * N) ?_
      (hdev (fun _ => τ) fun _ => le_rfl)
    · refine (measureReal_mono fun x hx => ?_).trans h1
      rw [mem_ofPred_eq, show N * v + 2 * (ε / 2 * N) = N * (v + ε) by ring]
      exact le_trans hx (measureReal_mono fun σ hσ k => (hτ' k).trans (hσ k))
    · exact ((hmean fun _ => τ).2 fun _ => le_rfl).trans_eq (by ring)

/-- **The hard constraints with random patterns, in probability.** Let the entries of the patterns
`x k` be independent with mean `0`, variance `1` and third absolute moments at most `m`. Let
`(q₀, ρ₀)` be the critical point of the replica-symmetric functional `F` of the hard constraint
without external field, for the load `M / N ≤ α₀ < 2`. Let `Z` be the Gaussian measure of variance
`1 / (2 κ)` of the points that satisfy the constraints `τ' k ≤ N ^ (-1/2) x k ⬝ᵥ σ`, and let
`v = F(q₀, ρ₀) + (1 + log (2 κ)) / 2`. For all large `N`, each of the following events has a
probability of at most `p`: `Z < exp (N (v - ε))` for thresholds `τ' k ≤ τ`, and
`exp (N (v + ε)) ≤ Z` for thresholds `τ' k ≥ τ`. The bound for `N` does not depend on the laws
of the entries. -/
theorem exists_forall_measureReal_hardPartition_le_of_moments {κ₀ κ₁ α₀ τ ε p : ℝ} (m : ℝ)
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) (hp : 0 < p) :
    ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ q₀ ρ₀ : ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ →
      q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 ρ₀ →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, Integrable (fun x => |x| ^ 3) (μ k i)) → (∀ k i, ∫ x, x ∂μ k i = 0) →
      (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) → (∀ k i, ∫ x, |x| ^ 3 ∂μ k i ≤ m) →
      ∀ τ' : Fin M → ℝ,
      ((∀ k, τ' k ≤ τ) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i} <
          Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 - ε))} ≤ p) ∧
      ((∀ k, τ ≤ τ' k) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 + ε)) ≤
          ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i}} ≤ p) := by
  obtain ⟨β, hβ, N₁, h⟩ := exists_forall_measureReal_hardPartition_le_of_deviation (κ₁ := κ₁) m hκ₀
    hα₀ hτ hε
  obtain ⟨N₂, hdev⟩ := exists_forall_measureReal_abs_log_max_halfspaces_sub_integral_le_of_moments
    (√(2 * κ₁) * τ) m α₀ hβ (half_pos hε) hp
  refine ⟨max N₁ N₂, ?_⟩
  intro N M κ q₀ ρ₀ hN hκ hκ' hM hq₀ hqρ hcq hcρ μ _ hμ hμ1 hμ2 hμ3
  exact h N M κ q₀ ρ₀ ((le_max_left _ _).trans hN) hκ hκ' hM hq₀ hqρ hcq hcρ μ hμ hμ1 hμ2 hμ3 p
    fun t X ht hX => hdev (by rw [Fintype.card_fin]; exact (le_max_right _ _).trans hN)
      (by simpa only [Fintype.card_fin] using hM) hμ hμ1 hμ2 hμ3 ht hX

/-- **The hard constraints with random sub-Gaussian patterns, with exponentially small errors.** Let
the entries of the patterns `x k` be independent and sub-Gaussian with variance proxy `V`, so that
their mean is `0`, and let their variance be `1`. By Hoeffding's lemma this holds with `V = B ^ 2`
for entries in `[-B, B]` of mean `0` and variance `1`, for example random signs. Then the two bounds
of `exists_forall_measureReal_hardPartition_le_of_moments` hold for all `N`, with probabilities of
at most `K exp (-N / K)` for the exceptional events. The constant `K` depends only on `κ₀`, `κ₁`,
`α₀`, `τ`, `ε` and `V`. This is Theorem 8.3.1 of Talagrand's book for `h = 0` (no external field)
and patterns that are not Gaussian. -/
theorem exists_measureReal_hardPartition_le_exp_of_hasSubgaussianMGF {κ₀ κ₁ α₀ τ ε : ℝ}
    (V : ℝ≥0) (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ q₀ ρ₀ : ℝ), κ₀ ≤ κ → κ ≤ κ₁ → (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ →
      q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ) 0 ρ₀ →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, HasSubgaussianMGF id V (μ k i)) → (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) →
      ∀ τ' : Fin M → ℝ,
      ((∀ k, τ' k ≤ τ) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i} <
          Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 - ε))} ≤ K * Real.exp (-N / K)) ∧
      ((∀ k, τ ≤ τ' k) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ 0 τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 + ε)) ≤
          ((stdGaussian (ℝ^N)).map fun y => (√(2 * κ))⁻¹ • y).real
            {σ : ℝ^N | ∀ k, τ' k ≤ (√N)⁻¹ * ∑ i, x k i * σ i}} ≤ K * Real.exp (-N / K)) := by
  obtain ⟨β, hβ, N₀, h⟩ := exists_forall_measureReal_hardPartition_le_of_deviation (κ₁ := κ₁)
    (12 * Real.exp (V / 2)) hκ₀ hα₀ hτ hε
  obtain ⟨c, hc, hdev⟩ :=
    exists_forall_measureReal_abs_log_max_halfspaces_sub_integral_le_exp_of_hasSubgaussianMGF V
      (√(2 * κ₁) * τ) α₀ one_pos hβ (half_pos hε)
  obtain ⟨K, hK, hlarge⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt N₀
    (by positivity : 0 < max 2 c⁻¹)
  refine ⟨K, hK, ?_⟩
  intro N M κ q₀ ρ₀ hκ hκ' hM hq₀ hqρ hcq hcρ μ _ hμ hμ2 τ'
  have hμ3 (k : Fin M) (i : Fin N) := (hμ k i).integral_pow_abs_le 3 1
  have key (hN : (N₀ : ℝ) < N) := h N M κ q₀ ρ₀ (Nat.cast_lt.1 hN).le hκ hκ' hM hq₀ hqρ hcq hcρ μ
    (fun k i => (hμ3 k i).1) (fun k i => (hμ k i).integral_eq_zero) hμ2 (fun k i => by
      have h := (hμ3 k i).2
      norm_num [Nat.factorial] at h
      exact h) (max 2 c⁻¹ * Real.exp (-N / max 2 c⁻¹))
    (fun t X ht hX => (hdev (by simpa only [Fintype.card_fin] using hM) hμ
      (fun k i => (hμ2 k i).ge) ht hX).trans (by
        rw [Fintype.card_fin]
        refine mul_le_mul (le_max_left 2 c⁻¹) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          (by positivity)
        rw [neg_div, neg_le_neg_iff, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hc (le_max_right _ _))
          N.cast_nonneg)) τ'
  exact ⟨fun hτ' => hlarge N _ N.cast_nonneg measureReal_le_one fun hN => (key hN).1 hτ',
    fun hτ' => hlarge N _ N.cast_nonneg measureReal_le_one fun hN => (key hN).2 hτ'⟩

end SpinGlasses
