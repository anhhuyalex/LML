/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic

/-!
# Integrals of monotone functions under ordered laws

If the distribution function of `ν` lies below that of `μ`, then a variable with law `ν` is
stochastically larger than a variable with law `μ`, so that every monotone function has a larger
integral under `ν`. The proof uses the monotone coupling of the two laws.

## Main results

* `MeasureTheory.lintegral_le_lintegral_of_cdf_le`: `∫⁻ φ ∂μ ≤ ∫⁻ φ ∂ν` for monotone `φ`.
* `MeasureTheory.integrable_of_cdf_le`: a nonnegative monotone function that is integrable for the
  larger law is integrable for the smaller one.
* `MeasureTheory.integral_le_integral_of_cdf_le`: the comparison of Bochner integrals.
-/

public section

open ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Stochastic order**: if the distribution function of `ν` lies below that of `μ`, then every
monotone function has a larger integral under `ν`. -/
theorem lintegral_le_lintegral_of_cdf_le (h : ∀ x, cdf ν x ≤ cdf μ x) {φ : ℝ → ℝ≥0∞}
    (hφ : Monotone φ) : ∫⁻ x, φ x ∂μ ≤ ∫⁻ x, φ x ∂ν := by
  have hc := Measure.isCoupling_quantileCoupling μ ν
  calc ∫⁻ x, φ x ∂μ = ∫⁻ z, φ z.1 ∂μ.quantileCoupling ν := by
        rw [← lintegral_map hφ.measurable measurable_fst, ← Measure.fst, hc.fst_eq]
    _ ≤ ∫⁻ z, φ z.2 ∂μ.quantileCoupling ν :=
        lintegral_mono_ae ((μ.ae_fst_le_snd_quantileCoupling ν h).mono fun z hz ↦ hφ hz)
    _ = ∫⁻ x, φ x ∂ν := by
        rw [← lintegral_map hφ.measurable measurable_snd, ← Measure.snd, hc.snd_eq]

/-- A nonnegative monotone function that is integrable for the stochastically larger law is
integrable for the smaller one. -/
theorem integrable_of_cdf_le (h : ∀ x, cdf ν x ≤ cdf μ x) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (h0 : ∀ x, 0 ≤ φ x) (hν : Integrable φ ν) : Integrable φ μ := by
  refine ⟨hφ.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
  exact (lintegral_le_lintegral_of_cdf_le h (ENNReal.ofReal_mono.comp hφ)).trans_lt
    ((hasFiniteIntegral_iff_ofReal (.of_forall h0)).1 hν.hasFiniteIntegral)

/-- The comparison of Bochner integrals of a monotone function under stochastically ordered laws. -/
theorem integral_le_integral_of_cdf_le (h : ∀ x, cdf ν x ≤ cdf μ x) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hμ : Integrable φ μ) (hν : Integrable φ ν) : ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  have hc := Measure.isCoupling_quantileCoupling μ ν
  have h1 : Integrable (fun z : ℝ × ℝ ↦ φ z.1) (μ.quantileCoupling ν) := by
    rw [← hc.fst_eq, Measure.fst] at hμ
    exact hμ.comp_measurable measurable_fst
  have h2 : Integrable (fun z : ℝ × ℝ ↦ φ z.2) (μ.quantileCoupling ν) := by
    rw [← hc.snd_eq, Measure.snd] at hν
    exact hν.comp_measurable measurable_snd
  calc ∫ x, φ x ∂μ = ∫ z, φ z.1 ∂μ.quantileCoupling ν := by
        rw [← integral_map measurable_fst.aemeasurable hφ.measurable.aestronglyMeasurable,
          ← Measure.fst, hc.fst_eq]
    _ ≤ ∫ z, φ z.2 ∂μ.quantileCoupling ν :=
        integral_mono_ae h1 h2 ((μ.ae_fst_le_snd_quantileCoupling ν h).mono fun z hz ↦ hφ hz)
    _ = ∫ x, φ x ∂ν := by
        rw [← integral_map measurable_snd.aemeasurable hφ.measurable.aestronglyMeasurable,
          ← Measure.snd, hc.snd_eq]

end MeasureTheory
