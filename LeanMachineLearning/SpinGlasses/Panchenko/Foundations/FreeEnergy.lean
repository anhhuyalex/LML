/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.SKModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrix

/-!
# Free energy and the smooth approximation of the ground-state energy

The partition function at inverse temperature `β` of an energy function `H : α → ℝ` on a finite
configuration space is `Z(β) = ∑ a, exp (β * H a)`, and the free energy is the normalized expected
log-partition function `N⁻¹ 𝔼 log Z(β)` ([Panchenko, 2013, §1.1]).  The elementary sandwich
`max H ≤ β⁻¹ log Z(β) ≤ β⁻¹ log |α| + max H` ([Panchenko, 2013, Eq. (1.7)]) says that the free
energy at large `β` approximates the ground-state energy.

No definition is introduced: the partition function is the explicit sum, the maximum is
`Function.max` (`ForMathlib/MeasureTheory/Order/MeasurableArg.lean`, with its measurability), and
the expectation is the Bochner integral.

## Main declarations

The model-free layers live in ForMathlib: the deterministic sandwich and its integrated form in
`ForMathlib/Analysis/SpecialFunctions/LogSumExpMax.lean`, and the integrability of Gaussian
log-partition functions in
`ForMathlib/Probability/Distributions/Gaussian/LogMeanExp/GaussianLogSumExp.lean`. This file
specializes them:

* **Hypercube** `α = ι → ℤˣ`, `|α| = 2 ^ N`, after dividing by `N`:
  `SpinGlasses.smooth_approximation_sandwich` (Eq. (1.7)) and
  `SpinGlasses.smooth_approximation_error_bound` (the error `log 2 / β`).
* **SK model**: `SpinGlasses.sk_smooth_approximation_sandwich` and
  `SpinGlasses.sk_smooth_approximation_error_bound` discharge the measurability and integrability
  hypotheses for the Hamiltonian of `SKModel.lean` (Gaussian disorder, via
  `memLp_linearForm_gaussianInit`).  The Hamiltonian enters through its defining equation, as a
  hypothesis `hH : ∀ G σ, H G σ = (√N)⁻¹ * (σ ⬝ᵥ (G *ᵥ σ))`, instead of a named definition.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace SpinGlasses

section Hypercube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Ω → (ι → ℤˣ) → ℝ} {β : ℝ}

/-- **Smooth approximation sandwich** ([Panchenko, 2013, Eq. (1.7)]). For a random energy
`H : Ω → (ι → ℤˣ) → ℝ` on the hypercube with integrable coordinates and `β > 0`,
`N⁻¹ 𝔼 max_σ H(σ) ≤ (N β)⁻¹ 𝔼 log Z(β) ≤ log 2 / β + N⁻¹ 𝔼 max_σ H(σ)`, where
`Z(β) = ∑_σ exp (β H(σ))`, `N = |ι|` and `|{-1, 1}^ι| = 2 ^ N`. -/
theorem smooth_approximation_sandwich (hβ : 0 < β)
    (hint : ∀ σ, Integrable (fun ω => H ω σ) μ) :
    (Fintype.card ι : ℝ)⁻¹ * ∫ ω, (H ω).max ∂μ ≤
        ((Fintype.card ι : ℝ) * β)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (β * H ω σ)) ∂μ ∧
      ((Fintype.card ι : ℝ) * β)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (β * H ω σ)) ∂μ ≤
        Real.log 2 / β + (Fintype.card ι : ℝ)⁻¹ * ∫ ω, (H ω).max ∂μ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp only [h0, Nat.cast_zero, inv_zero, zero_mul]
    exact ⟨le_rfl, by rw [add_zero]; exact div_nonneg (Real.log_pos one_lt_two).le hβ.le⟩
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hpos
  have h1 := integral_max_le_inv_mul_integral_log_sum_exp hβ hint
  have h2 := inv_mul_integral_log_sum_exp_le hβ hint
  rw [log_card_spin_configurations] at h2
  rw [mul_inv]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN.le)
  · calc _ = (Fintype.card ι : ℝ)⁻¹ * (β⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (β * H ω σ)) ∂μ) :=
          mul_assoc _ _ _
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * (β⁻¹ * (Fintype.card ι * Real.log 2) + ∫ ω, (H ω).max ∂μ) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hN.le)
      _ = _ := by field_simp

/-- **Smooth approximation error bound:** the normalized free energy at inverse temperature `β`
approximates the normalized ground-state energy up to `log 2 / β`,
`|(N β)⁻¹ 𝔼 log Z(β) - N⁻¹ 𝔼 max_σ H(σ)| ≤ log 2 / β`. -/
theorem smooth_approximation_error_bound (hβ : 0 < β)
    (hint : ∀ σ, Integrable (fun ω => H ω σ) μ) :
    |((Fintype.card ι : ℝ) * β)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (β * H ω σ)) ∂μ -
        (Fintype.card ι : ℝ)⁻¹ * ∫ ω, (H ω).max ∂μ| ≤ Real.log 2 / β := by
  obtain ⟨h1, h2⟩ := smooth_approximation_sandwich hβ hint
  exact abs_le.2 ⟨by linarith [div_nonneg (Real.log_pos one_lt_two).le hβ.le], by linarith⟩

end Hypercube

section SK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ℝ}

omit [DecidableEq ι] in
/-- Each coordinate `G ↦ (√N)⁻¹ * (σ ⬝ᵥ (G *ᵥ σ))` of the SK Hamiltonian is measurable and
integrable under the Gaussian disorder; this discharges the hypotheses of the generic layers. -/
lemma sk_measurable_integrable (σ : ι → ℤˣ) :
    Measurable (fun G : ι → ι → ℝ => (Real.sqrt (Fintype.card ι))⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ)))) ∧
    Integrable (fun G : ι → ι → ℝ => (Real.sqrt (Fintype.card ι))⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))))
      (Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1) := by
  refine ⟨?_, ((memLp_linearForm_gaussianInit _ _).integrable one_le_two).const_mul _⟩
  simp only [dotProduct_mulVec_of_eq_sum]
  fun_prop

/-- **Smooth approximation sandwich for the SK model** ([Panchenko, 2013, Eq. (1.7)]): for the
Hamiltonian `H G σ = (√N)⁻¹ * (σ ⬝ᵥ (G *ᵥ σ))` with standard Gaussian disorder `G`, the
free energy `(N β)⁻¹ 𝔼 log Z_N(β)` lies between `N⁻¹ 𝔼 max_σ H_N(σ)` and
`log 2 / β + N⁻¹ 𝔼 max_σ H_N(σ)`.  The Hamiltonian is passed with its defining equation `hH`
instead of being named. -/
theorem sk_smooth_approximation_sandwich (H : (ι → ι → ℝ) → (ι → ℤˣ) → ℝ)
    (hH : ∀ G σ, H G σ = (Real.sqrt (Fintype.card ι))⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ)))) (hβ : 0 < β) :
    (Fintype.card ι : ℝ)⁻¹ * ∫ G, (H G).max
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1) ≤
        ((Fintype.card ι : ℝ) * β)⁻¹ * ∫ G, Real.log (∑ σ, Real.exp (β * H G σ))
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ((Fintype.card ι : ℝ) * β)⁻¹ * ∫ G, Real.log (∑ σ, Real.exp (β * H G σ))
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1) ≤
        Real.log 2 / β + (Fintype.card ι : ℝ)⁻¹ * ∫ G, (H G).max
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1) := by
  obtain rfl : H = fun G σ => (Real.sqrt (Fintype.card ι))⁻¹ *
    ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))) :=
    funext fun G => funext (hH G)
  exact smooth_approximation_sandwich hβ fun σ => (sk_measurable_integrable σ).2

/-- **Smooth approximation error bound for the SK model:**
`|(N β)⁻¹ 𝔼 log Z_N(β) - N⁻¹ 𝔼 max_σ H_N(σ)| ≤ log 2 / β`. -/
theorem sk_smooth_approximation_error_bound (H : (ι → ι → ℝ) → (ι → ℤˣ) → ℝ)
    (hH : ∀ G σ, H G σ = (Real.sqrt (Fintype.card ι))⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ)))) (hβ : 0 < β) :
    |((Fintype.card ι : ℝ) * β)⁻¹ * ∫ G, Real.log (∑ σ, Real.exp (β * H G σ))
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ G, (H G).max
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1)| ≤
      Real.log 2 / β := by
  obtain rfl : H = fun G σ => (Real.sqrt (Fintype.card ι))⁻¹ *
    ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))) :=
    funext fun G => funext (hH G)
  exact smooth_approximation_error_bound hβ fun σ => (sk_measurable_integrable σ).2

/-- **Temperature derivative of the SK free energy:** for the Hamiltonian
`H G σ = (√N)⁻¹ * (σ ⬝ᵥ (G *ᵥ σ))` with standard Gaussian disorder and any `β`,
`(d/dβ) F_N(β) = N⁻¹ 𝔼 ⟨H_N⟩_β` with `F_N(β) = N⁻¹ 𝔼 log Z_N(β)`. -/
theorem sk_hasDerivAt_free_energy (H : (ι → ι → ℝ) → (ι → ℤˣ) → ℝ)
    (hH : ∀ G σ, H G σ = (Real.sqrt (Fintype.card ι))⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ)))) :
    HasDerivAt (fun b => (Fintype.card ι : ℝ)⁻¹ * ∫ G, Real.log (∑ σ, Real.exp (b * H G σ))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1))
      ((Fintype.card ι : ℝ)⁻¹ * ∫ G, ∫ σ, H G σ ∂(Measure.count.tilted fun σ => β * H G σ)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1)) β := by
  obtain rfl : H = fun G σ => (Real.sqrt (Fintype.card ι))⁻¹ *
    ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))) :=
    funext fun G => funext (hH G)
  exact (hasDerivAt_integral_log_sum_exp (β := β)
    (fun σ => (sk_measurable_integrable σ).2)).const_mul _

end SK

end SpinGlasses
