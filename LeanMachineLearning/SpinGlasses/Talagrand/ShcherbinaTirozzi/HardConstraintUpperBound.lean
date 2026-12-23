/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyConcentration

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyLimit

/-!
# Hard constraints under a Gaussian confinement: the upper bound

Let `σ` be a Gaussian vector of `ℝ^N` with independent coordinates of variance `1 / (2 κ)`, and let
the disorder `g k`, `g₀` consist of independent standard Gaussian variables. For `M ≤ α₀ N` with
`α₀ < 2`, the partition function

`Z = 𝔼_σ [1_{⟪g k, σ⟫ ≥ √N τ_k for all k} exp (h ⟪g₀, σ⟫)]`

is at most `exp (N (F + ε))`, outside an event whose probability is exponentially small in `N`.
Here `F` is the value of the replica-symmetric functional of the hard constraint at its critical
point, normalized for the Gaussian probability measure. All constraints with `τ_k ≥ τ` are
allowed, where `τ ≥ 0` is the threshold in `F`.

The proof bounds the indicator of the constraints by the exponential of a smooth concave potential,
and uses the limit and the exponential concentration of the free energy of that potential.

The statement bounds `Z` and not `log Z`, because `Z` can be zero.

## Main results

* `SpinGlasses.setIntegral_exp_gaussian_le_shcherbinaTirozzi_partition`: the hard partition
  function is at most that of potentials vanishing on `[τ k, ∞)`.
* `SpinGlasses.exists_measureReal_exp_le_shcherbinaTirozzi_hardPartition_le`: the upper bound.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.3.1.
* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real ContDiff

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

variable {N M : ℕ}

/-- **Hard constraints cost more than a potential.** If every potential `u k ≤ 0` vanishes on
`[τ k, ∞)`, the partition function of the hard constraints with thresholds `τ k` for the Gaussian
probability measure of variance `1 / (2 κ)` is at most `(κ / π) ^ (N / 2)` times the partition
function of the potentials `u k`. -/
theorem setIntegral_exp_gaussian_le_shcherbinaTirozzi_partition {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) {τ : Fin M → ℝ}
    (huτ : ∀ k x, τ k ≤ x → u k x = 0) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    ∫ σ in {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, g k i * σ i},
        Real.exp (h * ∑ i, g₀ i * σ i)
        ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) ≤
      (κ / π) ^ ((N : ℝ) / 2) *
        ∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ) := by
  set C := {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, g k i * σ i} with hC
  have hCm : MeasurableSet C := by
    simp only [hC, ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have hZ : ∫ σ : ℝ^N, Real.exp (-(2 * κ * ‖σ‖ ^ 2 / 2)) = (π / κ) ^ ((N : ℝ) / 2) := by
    have h1 := integral_exp_neg_mul_sq_norm_add_inner hκ (0 : ℝ^N)
    simp only [inner_zero_left, add_zero, norm_zero, finrank_euclideanSpace_fin] at h1
    rw [show (0 : ℝ) ^ 2 / (4 * κ) = 0 by simp, Real.exp_zero, mul_one] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun σ => by simp only; congr 1; ring)
  have hint := integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ hu hu0 g g₀
  rw [ProbabilityTheory.map_inv_sqrt_smul_stdGaussian_eq_tilted_volume (by positivity),
    setIntegral_tilted' _ _ hCm, hZ, ← integral_const_mul]
  have heq (σ : ℝ^N) (hσ : σ ∈ C) : (Real.exp (-(2 * κ * ‖σ‖ ^ 2 / 2)) / (π / κ) ^ ((N : ℝ) / 2)) •
      Real.exp (h * ∑ i, g₀ i * σ i) = (κ / π) ^ ((N : ℝ) / 2) *
        Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ) := by
    have h1 : ∑ k, u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) = 0 :=
      Finset.sum_eq_zero fun k _ => huτ k _ (hσ k)
    rw [shcherbinaTirozziHamiltonian, h1, ← inv_div κ π, Real.inv_rpow (by positivity),
      div_inv_eq_mul, smul_eq_mul, mul_right_comm, ← Real.exp_add, mul_comm]
    congr 2
    ring
  rw [setIntegral_congr_fun hCm heq]
  exact setIntegral_le_integral (hint.const_mul _) (ae_of_all _ fun σ => by positivity)

/-- **Upper bound for the hard constraints under a Gaussian confinement** (the upper half of
Talagrand, Theorem 8.3.1, (8.38)). Let `(q₀, ρ₀)` be the critical point of the replica-symmetric
functional `F` of the hard constraint for the load `M / N ≤ α₀ < 2`. For every `ε > 0`, outside
an event of probability at most `K exp (-N / K)`, the partition function of the hard constraints
with thresholds `τ' k ≥ τ`, for the Gaussian probability measure of variance `1 / (2 κ)`, is less
than `exp (N (F(q₀, ρ₀) + (1 + log (2 κ)) / 2 + ε))`. The constant `K` depends only on
`κ₀, κ₁, h₀, α₀, τ, ε`. -/
theorem exists_measureReal_exp_le_shcherbinaTirozzi_hardPartition_le
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ h τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ) 0 ρ₀ →
      ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
      P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
      P.real {d | Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ +
          (1 + Real.log (2 * κ)) / 2 + ε)) ≤
        ∫ σ in {σ : ℝ^N | ∀ k, τ' k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
          Real.exp (h * ∑ i, d.2 i * σ i)
          ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x)} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨δ, hδ, hlim⟩ := exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ (half_pos hε)
  obtain ⟨u, D, hs, hconc, hu0, huτ, hlow, -, hD⟩ :=
    exists_contDiff_concaveOn_nonpos_eq_zero_of_ge τ hδ 4
  have hdiff (k : ℕ) (hk : k < 4) : Differentiable ℝ (iteratedDeriv k u) :=
    (contDiff_infty.1 hs 4).differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hud : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hdiff 0 (by norm_num)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using hD 1 le_rfl (by norm_num)
  obtain ⟨D', hDD', hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hud hD1
  obtain ⟨N₀, hN₀⟩ := hlim hconc huτ hlow hdiff hD
  obtain ⟨K₁, hK₁, hconcen⟩ :=
    exists_measureReal_abs_shcherbinaTirozzi_freeEnergy_sub_integral_ge_le κ₀ κ₁ h₀ D' hκ₀
      (half_pos hε)
  refine ⟨max K₁ (max (Real.exp 1) N₀), by positivity,
    fun N M κ h q₀ ρ₀ hκ hκ' hh hM hq₀ hqρ hcq hcρ τ' hτ' P hP => ?_⟩
  have hprob : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  rcases le_or_gt N N₀ with hN | hN
  · exact measureReal_le_one.trans (Real.one_le_mul_exp_neg_div ((le_max_left _ _).trans
      (le_max_right _ _)) ((Nat.cast_le.2 hN).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hM10 : M ≤ 10 * (n + 1) := le_ten_mul_of_le_mul hα₀ hM
  have hmean := (hN₀ n M κ h q₀ ρ₀ (by omega) (by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hM) hκ hκ' hh hq₀ hqρ (by exact_mod_cast hcq) (by exact_mod_cast hcρ)).2
  have hbound := hconcen (n + 1) M κ h (fun _ => u) hκ hκ' hh hM10 (by omega) (fun _ => hu0)
    (fun _ => hgrow) (fun _ => hud) (fun _ x => (hD1 x).trans hDD') P hP
  refine (measureReal_mono fun d hd => ?_).trans (hbound.trans ?_)
  · have h1 := hd.out.trans (setIntegral_exp_gaussian_le_shcherbinaTirozzi_partition (h := h) hκ0
      (fun _ => hud.continuous.measurable) (fun _ => hu0) (fun k x hx => huτ x ((hτ' k).trans hx))
      d.1 d.2)
    have hZ := integral_exp_pos (integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ0
      (fun _ => hud.continuous.measurable) (fun _ => hu0) d.1 d.2)
    have h2 := (Real.le_log_iff_exp_le (by positivity)).2 h1
    rw [Real.log_mul (by positivity) hZ.ne', Real.log_rpow (by positivity),
      Real.log_div hκ0.ne' Real.pi_ne_zero] at h2
    rw [mem_ofPred_eq, integral_const_mul, hP]
    refine le_trans ?_ (le_abs_self _)
    push_cast at h2 hn0 ⊢
    have h3 := (le_abs_self _).trans hmean
    rw [Real.log_mul (by positivity) Real.pi_ne_zero, Real.log_mul two_ne_zero
      (Real.exp_pos 1).ne', Real.log_exp] at h3
    rw [Real.log_mul two_ne_zero hκ0.ne'] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hn0.le)
    rw [inv_mul_cancel_left₀ hn0.ne', mul_add, ← mul_assoc, mul_div_assoc',
      inv_mul_cancel₀ hn0.ne'] at h4
    linarith only [h3, h4]
  · exact Real.mul_exp_neg_div_le_mul_exp_neg_div hK₁ (le_max_left _ _) hn0.le

end SpinGlasses
