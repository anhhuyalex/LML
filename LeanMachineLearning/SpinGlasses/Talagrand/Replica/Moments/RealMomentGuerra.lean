/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.FreeEnergyCLT.SKSmartPathProfileComp
import LeanMachineLearning.SpinGlasses.Talagrand.Replica.Moments.Hyperbolic
import LeanMachineLearning.SpinGlasses.Talagrand.Replica.Moments.RealPowers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCosh

/-!
# A Guerra-type upper bound for the real moments of the SK partition function

Talagrand, *Spin Glasses* Vol. I, end of Section 1.13.  For `0 < t ≤ 1` the derivative of
`ψ(s) = 𝔼 Z_s^t` along the smart path (`exists_sk_smart_path_profile_exp`) is
`(β²/2) t N sin s cos s 𝔼 [Z_s^t ((1 - t) Q_s - (1 - q)² + t q² + t / N)]` with
`Q_s = ⟨(R₁₂ - q)²⟩_s ≥ 0`, hence at least `-κ sin s cos s ψ(s)` with
`κ = (β² t N / 2)((1 - q)² - t q² - t / N)`.  Integrating `(log ψ)'` gives
`𝔼 Z_N^t ≤ 𝔼 Z_{π/2}^t exp (κ / 2)`, and the decoupled endpoint is explicit.  No estimate for
the overlap is needed; this is the real-`t` analogue of Guerra's bound (`t → 0` recovers
`sk_replica_symmetric_upper_bound`, `t = 1` is an equality).

## Main declaration

* `SpinGlasses.sk_real_moment_guerra_bound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace SpinGlasses

/-- The integrand of the derivative of `𝔼 Z_s^t` is at least its part without the overlap term
`Q ≥ 0`, because `Q` has the factor `t N (1 - t) ≥ 0`. -/
private theorem mul_exp_le_real_moment_integrand (β q : ℝ) {t n Q E : ℝ} (hn : 0 < n)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hQ : 0 ≤ Q) (hE : 0 ≤ E) :
    β ^ 2 / 2 * (t * n) * (-(1 - q) ^ 2 + t * q ^ 2 + t / n) * E ≤
      β ^ 2 / 2 * (t * n * E * (Q - (1 - q) ^ 2) -
        n⁻¹ * ((t * n) ^ 2 * E) * (Q - q ^ 2 - n⁻¹)) := by
  have hd : β ^ 2 / 2 * (t * n * E * (Q - (1 - q) ^ 2) -
      n⁻¹ * ((t * n) ^ 2 * E) * (Q - q ^ 2 - n⁻¹)) -
      β ^ 2 / 2 * (t * n) * (-(1 - q) ^ 2 + t * q ^ 2 + t / n) * E =
      β ^ 2 / 2 * (t * n * (1 - t)) * (Q * E) := by
    field_simp
    ring
  have : 0 ≤ β ^ 2 / 2 * (t * n * (1 - t)) * (Q * E) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.2 ht1)))
      (mul_nonneg hQ hE)
  linarith only [hd, this]

/-- The decoupled endpoint of the path of `𝔼 Z_s^t` is the `N`-th power of a one-dimensional
integral. -/
private theorem integral_exp_mul_log_two_add_mean_log_cosh {N : ℕ} (hN : 0 < N) (t w h : ℝ) :
    ∫ z : Fin N → ℝ, Real.exp (t * N * (Real.log 2 + (N : ℝ)⁻¹ * ∑ i,
        Real.log (Real.cosh (w * z i + h)))) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      (2 ^ t * ∫ z : ℝ, Real.cosh (w * z + h) ^ t ∂(gaussianReal 0 1)) ^ N := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  refine Eq.trans ?_ (by simpa only [Fintype.card_fin] using
    integral_prod_two_mul_cosh_rpow_pi (ι := Fin N) (m := 0) (v := 1) t w h)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hpos (i : Fin N) : 0 < 2 * Real.cosh (w * z i + h) := mul_pos two_pos (Real.cosh_pos _)
  beta_reduce
  rw [Real.rpow_def_of_pos (Finset.prod_pos fun i _ => hpos i),
    Real.log_prod fun i _ => (hpos i).ne']
  congr 1
  simp only [Real.log_two_mul_cosh, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Guerra-type bound for real moments.**  For `N ≥ 1`, `q ≥ 0` and `0 < t ≤ 1`,
`𝔼 Z_N^t ≤ (2^t 𝔼 cosh^t(β √q z + h))^N exp ((β² t N / 4)((1 - q)² - t q² - t / N))`,
that is `N⁻¹ log 𝔼 Z_N^t ≤ t log 2 + log 𝔼 cosh^t(β √q z + h) + (β² t / 4)((1 - q)² - t q²) -
β² t² / (4 N)`. -/
theorem sk_real_moment_guerra_bound {N : ℕ} (hN : 0 < N) (β h q : ℝ) (hq : 0 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ g : FinPairs N → ℝ, (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      (2 ^ t * ∫ z : ℝ, Real.cosh (β * Real.sqrt q * z + h) ^ t ∂(gaussianReal 0 1)) ^ N *
        Real.exp (β ^ 2 * t * N / 4 * ((1 - q) ^ 2 - t * q ^ 2 - t / N)) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  obtain ⟨F, G, A, Q, hF, hG, hA, hQ, h0, hπ, hder⟩ :=
    exists_sk_smart_path_profile_exp hN β h q hq (t * N)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => ∫ ω, Real.exp (t * N * A s ω)
      ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := ⟨_, rfl⟩
  set κ : ℝ := β ^ 2 * t * N / 2 * ((1 - q) ^ 2 - t * q ^ 2 - t / N) with hκ
  -- `ψ' ≥ -κ sin cos ψ` on `[0, π/2]`
  have hgron := Real.le_exp_half_mul_of_neg_mul_le_deriv (φ := ψ) (K := κ) fun s => by
    obtain ⟨hd, hint1, hint2⟩ := hder s
    refine ⟨_, hψ ▸ hd, fun hs => ?_⟩
    obtain ⟨hsin, hcos⟩ := Real.sin_nonneg_and_cos_nonneg_of_mem_Icc hs
    have hI : β ^ 2 / 2 * (t * N) * (-(1 - q) ^ 2 + t * q ^ 2 + t / N) * ψ s ≤
        ∫ ω, β ^ 2 / 2 * (t * N * Real.exp (t * N * A s ω) * (Q s ω - (1 - q) ^ 2) -
          (N : ℝ)⁻¹ * ((t * N) ^ 2 * Real.exp (t * N * A s ω)) * (Q s ω - q ^ 2 - (N : ℝ)⁻¹))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
      rw [hψ, ← integral_const_mul]
      refine integral_mono (hint2.const_mul _) hint1 fun ω =>
        mul_exp_le_real_moment_integrand β q (Nat.cast_pos.2 hN) ht0.le ht1 ?_ (Real.exp_pos _).le
      rw [hQ]
      exact integral_nonneg fun σ => sq_nonneg _
    rw [integral_const_mul] at hI
    have := mul_le_mul_of_nonneg_left hI (mul_nonneg hsin hcos)
    rw [hκ]
    linarith only [this]
  have hψ0 : ψ 0 = ∫ g : FinPairs N → ℝ,
      (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
    rw [hψ]
    refine (h0.trans (integral_congr_ae (ae_of_all _ fun g => ?_)))
    beta_reduce
    rw [skPartition_rpow_eq_exp_mul_log N β h t g]
    simp only [skGibbsEnergy_def, hF, mul_assoc t, mul_inv_cancel_left₀ hN0]
  have hψπ : ψ (Real.pi / 2) = (2 ^ t * ∫ z : ℝ, Real.cosh (β * Real.sqrt q * z + h) ^ t
      ∂(gaussianReal 0 1)) ^ N := by
    rw [hψ]
    exact hπ.trans (integral_exp_mul_log_two_add_mean_log_cosh hN t _ h)
  rw [← hψ0, ← hψπ]
  refine hgron.trans_eq ?_
  rw [mul_comm, hκ]
  congr 2
  ring

end SpinGlasses
