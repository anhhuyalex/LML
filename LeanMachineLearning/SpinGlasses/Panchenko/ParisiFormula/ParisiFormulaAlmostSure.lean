/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.AlmostSureConvergence
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFormula
public import LeanMachineLearning.SpinGlasses.OverlapNotation
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.MixedPSpin
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The Parisi formula, almost surely

Let `H N` be centered Gaussian Hamiltonians on `{-1, 1}^N` with the covariance `N ξ(R)`, for all `N`
on one probability space and with any dependence between different `N`. The Parisi formula gives the
limit of the mean free energy per spin. The free energy is concentrated around its mean, and the
Borel–Cantelli lemma then gives the same limit almost surely, for the free energy itself.

## Main results

* `SpinGlasses.ae_tendsto_inv_mul_log_sum_exp_of_tendsto_integral`: if the mean free energy per spin
  converges, then the free energy per spin converges almost surely. Any function `ξ` and any
  deterministic external field are allowed.
* `SpinGlasses.ae_tendsto_inv_mul_log_sum_exp_parisiInfimum`: the Parisi formula, almost surely, for
  the covariance functions `ξ` of `tendsto_inv_mul_integral_log_sum_exp_parisiInfimum`.
* `SpinGlasses.ae_tendsto_inv_mul_log_sum_exp_parisiInfimum_of_tsum`: the case
  `ξ(x) = ∑ₚ a p x^p` with `a p ≥ 0`.
* `SpinGlasses.mixedPSpin_ae_tendsto_parisiInfimum`: the mixed `p`-spin Hamiltonian.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorems 1.2 and 3.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped IsingPerturbation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ∀ N : ℕ, Ω → (Fin N → ℤˣ) → ℝ}

/-- **The free energy per spin converges almost surely if its mean converges.** The Hamiltonians
`H N` are centered Gaussian fields with the covariance `N ξ(R)`, on one probability space and with
any dependence between different `N`. The external fields `h N` are deterministic functions of the
spin configuration. -/
theorem ae_tendsto_inv_mul_log_sum_exp_of_tendsto_integral {ξ : ℝ → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) P)
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂P = N * ξ overlap[N, σ, τ])
    (h : ∀ N : ℕ, (Fin N → ℤˣ) → ℝ) {L : ℝ}
    (hL : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ + h N σ)) ∂P)
      atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (H N ω σ + h N σ))) atTop
      (𝓝 L) := by
  simp only [inv_mul_eq_div] at hL ⊢
  refine ae_tendsto_log_sum_exp_div (C := ξ 1) ((eventually_gt_atTop 0).mono hH)
    ((eventually_gt_atTop 0).mono fun N hN σ => ?_) h (fun c hc => ?_) hL
  · rw [variance_of_integral_eq_zero ((hH N hN).eval σ).aemeasurable (hH0 N hN σ)]
    simp only [sq]
    rw [hHc N hN, inv_mul_units_dotProduct_self (by simp) (by positivity), mul_comm]
  · simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)

/-- **The Parisi formula, almost surely,** for a general covariance function `ξ`. The hypotheses are
those of `tendsto_inv_mul_integral_log_sum_exp_parisiInfimum`. The Hamiltonians for different `N`
may have any joint law. -/
theorem ae_tendsto_inv_mul_log_sum_exp_parisiInfimum {ξ ξ' : ℝ → ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hξ' : ContinuousOn ξ' (Icc (-1) 1))
    (hconv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0)
    (hpsd : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))).PosSemidef)
    (hpsd' : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ => ξ' overlap[N, σ, τ]).PosSemidef)
    (hpsdθ : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ]).PosSemidef)
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) P)
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂P = N * ξ overlap[N, σ, τ]) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (H N ω σ))) atTop
      (𝓝 (parisiInfimum ξ' fun x => x * ξ' x - ξ x)) := by
  have h := tendsto_inv_mul_integral_log_sum_exp_parisiInfimum hξ hξ' hconv h0 h0' hpsd hpsd' hpsdθ
    hH hH0 hHc
  simpa only [add_zero] using ae_tendsto_inv_mul_log_sum_exp_of_tendsto_integral hH hH0 hHc
    (fun _ _ => 0) (by simpa only [add_zero] using h)

/-- **The Parisi formula, almost surely,** for `ξ(x) = ∑ₚ a p x^p` with `a p ≥ 0`, `a 0 = 0` and
`∑ₚ p a p < ∞`. -/
theorem ae_tendsto_inv_mul_log_sum_exp_parisiInfimum_of_tsum {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha0 : a 0 = 0) (hs : Summable fun p : ℕ => p * a p)
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) P)
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂P =
      N * ∑' p, a p * overlap[N, σ, τ] ^ p) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (H N ω σ))) atTop
      (𝓝 (parisiInfimum (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p)) := by
  have h := tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum ha ha0 hs hH hH0 hHc
  simpa only [add_zero] using ae_tendsto_inv_mul_log_sum_exp_of_tendsto_integral
    (ξ := fun x => ∑' p, a p * x ^ p) hH hH0 hHc (fun _ _ => 0) (by simpa only [add_zero] using h)

/-- **The Parisi formula for the mixed `p`-spin model, almost surely.** For every `N` let `G N` be
independent standard Gaussian coefficients. The coefficients for different `N` may have any joint
law; for example, they may be parts of one infinite array. -/
theorem mixedPSpin_ae_tendsto_parisiInfimum {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p => |β p|) (hβ2 : Summable fun p : ℕ => p * β p ^ 2)
    {G : ∀ N : ℕ, Ω → ∀ p : ℕ, (Fin p → Fin N) → ℝ}
    (hG : ∀ N, HasLaw (G N) (Measure.infinitePi fun p : ℕ =>
      Measure.pi fun _ : Fin p → Fin N => gaussianReal 0 1) P)
    (hH : ∀ N ω σ, H N ω σ = ∑' p, β p * ((√N)⁻¹ ^ (p - 1) *
      ∑ idx, G N ω p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (H N ω σ))) atTop
      (𝓝 (parisiInfimum (fun x => ∑' p : ℕ, p * β p ^ 2 * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * β p ^ 2 * x ^ (p - 1)) - ∑' p, β p ^ 2 * x ^ p)) := by
  let F (N : ℕ) (g : ∀ p : ℕ, (Fin p → Fin N) → ℝ) (σ : Fin N → ℤˣ) : ℝ :=
    ∑' p, β p * ((√N)⁻¹ ^ (p - 1) * ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ))
  have h (N : ℕ) (hN : 0 < N) := mixedPSpin_hasGaussianLaw_and_covariance hN hβ0 hβ
    (H := F N) (fun _ _ => rfl) rfl
  have hHF (N : ℕ) : H N = F N ∘ G N := funext fun ω => funext fun σ => hH N ω σ
  refine ae_tendsto_inv_mul_log_sum_exp_parisiInfimum_of_tsum (fun p => sq_nonneg (β p))
    (by simp [hβ0]) hβ2 (fun N hN => ?_) (fun N hN σ => ?_) fun N hN σ τ => ?_
  · have := (h N hN).1.isGaussian_map
    rw [hHF]
    exact ((hasLaw_map (h N hN).1.aemeasurable).comp (hG N)).hasGaussianLaw
  · rw [hHF, ← (h N hN).2.1 σ]
    exact (hG N).integral_comp ((h N hN).1.eval σ).aemeasurable.aestronglyMeasurable
  · rw [hHF]
    refine Eq.trans ?_ ((h N hN).2.2 σ τ)
    exact (hG N).integral_comp (((h N hN).1.eval σ).aemeasurable.mul
      ((h N hN).1.eval τ).aemeasurable).aestronglyMeasurable

end SpinGlasses
