/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinOperator
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentLimitClosed
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityTestFunctions

/-!
# Theorem 6.7.13 for the continuous-spin operator

The set `𝒟 = 𝒟[η]` of probability densities is a complete separable metric space of diameter at
most `2`, and `T = continuousSpinOperator` is Lipschitz for the transport cost on measures
concentrated on `𝒟` (`transportCost_continuousSpinOperator_le`). The functions
`Y ↦ ∫ f Y dη`, `f` a continuous function with `|f| ≤ 1`, are `1`-Lipschitz on `𝒟`, bounded by `1`
and separate its points. The abstract theorem `tendsto_transportCost_of_moments` therefore gives
Talagrand's Theorem 6.7.13 (6.220) for a tight sequence of laws `μ N` on `𝒟` whose moments
`∫ ∏_s ∫ f_s Y dη dμ N` are asymptotically invariant under `T` (the conclusion (6.204) of
Theorem 6.7.9).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SpinGlasses

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  {T : Type*} [MeasurableSpace T] {q : ℕ} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ}

/-- **Theorem 6.7.13 for the continuous-spin operator (6.220).** Let `μ N` be probability measures
on `L¹(η)` concentrated on the probability densities `𝒟`, forming a tight sequence (the hypothesis
(6.221) via Lemmas 6.7.15-6.7.16), whose moments
`∫ ∏_s ∫ f_s Y dη dμ N` (`f_s` continuous with `|f_s| ≤ 1`) are asymptotically equal to those of
`T (μ N)`, `T = continuousSpinOperator` (this is the conclusion (6.204) of Theorem 6.7.9, the
hypothesis `h679`). Then the transport cost between `μ N` and `T (μ N)` tends to `0`. -/
theorem tendsto_transportCost_continuousSpinOperator_of_moments (η : Measure α)
    [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞)
    (μ : ℕ → Measure (Lp ℝ 1 η)) [∀ N, IsProbabilityMeasure (μ N)]
    (hμC : ∀ N, μ N {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (Lp ℝ 1 η), IsCompact K ∧ ∀ N, μ N Kᶜ ≤ ε)
    (h679 : ∀ l : List {f : α →ᵇ ℝ // ‖f‖ ≤ 1}, Tendsto (fun N =>
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod ∂μ N -
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod ∂(continuousSpinOperator η θ ν γ (μ N)))
      atTop (𝓝 0)) :
    Tendsto (fun N => transportCost (fun a b : Lp ℝ 1 η => edist a b) (μ N)
      (continuousSpinOperator η θ ν γ (μ N))) atTop (𝓝 0) := by
  have hCc := isClosed_setOf_ae_nonneg_integral_eq_one η
  have hTle := fun (ρ ρ' : Measure (Lp ℝ 1 η)) (_ : IsProbabilityMeasure ρ)
    (_ : IsProbabilityMeasure ρ') (h₁ : ρ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (h₂ : ρ' {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) =>
    transportCost_continuousSpinOperator_le (ν := ν) (γ := γ) hθm hθ hSm hA ρ ρ' h₁ h₂
  have hbd : ∀ f : {f : α →ᵇ ℝ // ‖f‖ ≤ 1}, ∀ x, |f.1 x| ≤ 1 := fun f x => by
    simpa using (f.1.norm_coe_le_norm x).trans f.2
  refine tendsto_transportCost_of_moments_of_isClosed hCc
    (by obtain ⟨f, hf⟩ := exists_ae_nonneg_integral_eq_one (η := η); exact ⟨f, hf⟩)
    (D := 2) (fun f hf g hg => edist_le_two_of_ae_nonneg_of_integral_eq_one hf.1 hf.2 hg.1 hg.2)
    ENNReal.ofNat_ne_top (continuousSpinOperator η θ ν γ)
    (fun ρ _ hρ => ⟨inferInstance, continuousSpinOperator_densities ν γ ρ hθm hθ hρ⟩)
    (Λ := γ * q * ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)) hA)
    hTle
    (fun (f : {f : α →ᵇ ℝ // ‖f‖ ≤ 1}) (Y : Lp ℝ 1 η) => ∫ x, f.1 x * Y x ∂η) ?_ ?_ ?_ μ hμC htight h679
  · intro f Y hY
    exact abs_integral_mul_le_one f.1.continuous.aestronglyMeasurable (hbd f) hY.1 hY.2
  · intro f
    refine LipschitzOnWith.of_dist_le_mul fun Y _ Y' _ => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_integral_mul_sub_le f.1.continuous.aestronglyMeasurable (hbd f) Y Y'
  · intro Y hY Y' hY' hne
    obtain ⟨f, hf1, hf⟩ := exists_integral_mul_ne_of_ne hY.1 hY'.1 hne
    exact ⟨⟨f, hf1⟩, hf⟩

end SpinGlasses
