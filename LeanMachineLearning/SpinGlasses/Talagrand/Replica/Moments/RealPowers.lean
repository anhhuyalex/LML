/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFQuotient
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKGaussianFluctuation
import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy

/-!
# Finite-system real moments of the SK partition function (Talagrand, Eqs. (1.409)-(1.410))

This file formalizes the `t → 0+` limit of the real moments of the SK partition function
`Z_N = ∑_σ exp (skGibbsEnergy N β h g σ)`.

At fixed finite size `N`, the logarithm `log Z_N` is bounded by a constant plus a linear
combination of absolute Gaussian disorder variables `∑_p |g_p|`. Consequently, `exp (t * log Z_N)`
is integrable against the disorder measure for all `t : ℝ`, so `0` belongs to the interior of the
exponential integrability set.

Applying the general cumulant-generating function derivative quotient theorem yields:
* Eq. (1.409): `(1 / t) * log 𝔼 Z_N^t → 𝔼 log Z_N` as `t → 0+`.
* Eq. (1.410): `(1 / (N * t)) * log 𝔼 Z_N^t → (1 / N) * 𝔼 log Z_N` as `t → 0+`.  The book has
  `N ≥ 1`; the Lean statement holds for every `N`, both sides being `0` at `N = 0` since `0⁻¹ = 0`.

The same exponential integrability shows that `t ↦ log 𝔼 Z_N^t` and `t ↦ N⁻¹ log 𝔼 Z_N^t` are
convex on `ℝ` (`SpinGlasses.convexOn_log_integral_rpow_skPartition`,
`SpinGlasses.convexOn_inv_mul_log_integral_rpow_skPartition`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace SpinGlasses

/-- The SK partition sum is strictly positive for every disorder realization `g`. -/
theorem skPartition_pos (N : ℕ) (β h : ℝ) (g : FinPairs N → ℝ) :
    0 < ∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 1, Finset.mem_univ _⟩

/-- The real power of the SK partition sum is `exp (t log Z)`. -/
theorem skPartition_rpow_eq_exp_mul_log (N : ℕ) (β h t : ℝ) (g : FinPairs N → ℝ) :
    (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t =
      Real.exp (t * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ))) := by
  rw [Real.rpow_def_of_pos (skPartition_pos N β h g), mul_comm]

/-- The logarithm of the SK partition function is measurable in the disorder. -/
theorem measurable_log_skPartition (N : ℕ) (β h : ℝ) :
    Measurable fun g : FinPairs N → ℝ =>
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) := by
  refine (Finset.measurable_sum _ fun σ _ => ?_).log
  exact (measurable_skGibbsEnergy N β h σ).exp

/-- The absolute value of the logarithm of the partition function is bounded by
`N * log 2 + |h| * N + (√N)⁻¹ * |β| * ∑_p |g_p|`. -/
lemma abs_log_skPartition_le (N : ℕ) (β h : ℝ) (g : FinPairs N → ℝ) :
    |Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ))| ≤
      (N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
        (Real.sqrt N)⁻¹ * |β| * (∑ p : FinPairs N, |g p|) := by
  have hlog : Real.log (Fintype.card (Fin N → ℤˣ) : ℝ) = (N : ℝ) * Real.log 2 := by
    rw [log_card_spin_configurations (ι := Fin N), Fintype.card_fin]
  have h_le := abs_log_sum_exp_le_of_forall
    (skGibbsEnergy N β h g) (abs_skGibbsEnergy_le N β h g)
  rw [hlog] at h_le
  linarith

/-- For every `t : ℝ`, `exp (t * log Z_N)` is integrable against the Gaussian disorder. -/
theorem integrable_exp_mul_log_skPartition (N : ℕ) (β h t : ℝ) :
    Integrable (fun g : FinPairs N → ℝ =>
      Real.exp (t * Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ))))
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  have hm := (measurable_log_skPartition N β h).aemeasurable
    (μ := Measure.pi fun _ => gaussianReal 0 1)
  have hbd (g : FinPairs N → ℝ) :
      |Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ))| ≤
        ((N : ℝ) * Real.log 2 + |h| * (N : ℝ)) +
          ∑ p : FinPairs N, ((Real.sqrt N)⁻¹ * |β|) * |g p| := by
    have := abs_log_skPartition_le N β h g
    rw [Finset.mul_sum] at this
    linarith
  exact ProbabilityTheory.integrable_exp_of_linear_bound hm hbd t

/-- `0` belongs to the interior of the exponential integrability set of `log Z_N`. -/
lemma mem_interior_integrableExpSet_log_skPartition (N : ℕ) (β h : ℝ) :
    0 ∈ interior (integrableExpSet
      (fun g : FinPairs N → ℝ =>
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)))
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) :=
  mem_interior_integrableExpSet_of_forall (integrable_exp_mul_log_skPartition N β h)

/-- **Talagrand, Eq. (1.409).** For fixed `N`, the real-moment difference quotient
`(1 / t) * log 𝔼 Z_N^t` tends to the quenched free energy `𝔼 log Z_N` as `t → 0+`. -/
theorem tendsto_log_integral_rpow_skPartition_div (N : ℕ) (β h : ℝ) :
    Tendsto (fun t => Real.log (∫ g : FinPairs N → ℝ,
        (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) / t)
      (𝓝[>] 0)
      (𝓝 (∫ g : FinPairs N → ℝ,
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) := by
  have hZ : ∀ᵐ g ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1),
      0 < ∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ) :=
    Eventually.of_forall (skPartition_pos N β h)
  exact tendsto_log_integral_rpow_div_zero_pos hZ
    (mem_interior_integrableExpSet_log_skPartition N β h)

/-- **Talagrand, Eq. (1.410).** Rescaled by `1 / N`, the real-moment limit satisfies
`(1 / (N * t)) * log 𝔼 Z_N^t → (1 / N) * 𝔼 log Z_N` as `t → 0+`. -/
theorem tendsto_inv_mul_log_integral_rpow_skPartition_div (N : ℕ) (β h : ℝ) :
    Tendsto (fun t => (1 / ((N : ℝ) * t)) * Real.log (∫ g : FinPairs N → ℝ,
        (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)))
      (𝓝[>] 0)
      (𝓝 ((1 / (N : ℝ)) * ∫ g : FinPairs N → ℝ,
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) := by
  simpa only [one_div, div_eq_mul_inv, mul_inv_rev,
    mul_assoc, mul_left_comm, mul_comm]
    using (tendsto_log_integral_rpow_skPartition_div N β h).const_mul
      (1 / (N : ℝ))

section Convexity

/-! ### Convexity of the real-moment pressure of the SK model (Talagrand, Section 1.13)

At fixed finite size `N`, the map `t ↦ N⁻¹ log 𝔼 Z_N^t` is convex on all of `ℝ`: it is the
cumulant-generating function of `log Z_N`, which has exponential moments of every order
(`integrable_exp_mul_log_skPartition`).  This is the convexity used in the book to pass from
convergence of the functions `N⁻¹ log 𝔼 Z_N^t` to convergence of their derivatives at `t = 0`
(see `tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo`).
-/

open MeasureTheory ProbabilityTheory

/-- **Convexity of the real-moment pressure at fixed `N`:** `t ↦ log 𝔼 Z_N^t` is convex on `ℝ`. -/
theorem convexOn_log_integral_rpow_skPartition (N : ℕ) (β h : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (∫ g : FinPairs N → ℝ,
      (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) := by
  have hZ : ∀ᵐ g ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1),
      0 < ∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ) :=
    Filter.Eventually.of_forall (skPartition_pos N β h)
  have huniv : integrableExpSet (fun g : FinPairs N → ℝ => Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (skGibbsEnergy N β h g σ))) (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      Set.univ :=
    Set.eq_univ_of_forall fun t => integrable_exp_mul_log_skPartition N β h t
  simpa only [huniv] using convexOn_log_integral_rpow hZ

/-- The rescaled real-moment pressure `t ↦ N⁻¹ log 𝔼 Z_N^t` is convex on `ℝ`. -/
theorem convexOn_inv_mul_log_integral_rpow_skPartition (N : ℕ) (β h : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => (N : ℝ)⁻¹ * Real.log (∫ g : FinPairs N → ℝ,
      (∑ σ : Fin N → ℤˣ, Real.exp (skGibbsEnergy N β h g σ)) ^ t
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) :=
  (convexOn_log_integral_rpow_skPartition N β h).smul (inv_nonneg.2 (Nat.cast_nonneg N))

end Convexity

end SpinGlasses
