/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of concentrating random variables

If bounded random variables `F i` concentrate at a point `a`, then their means tend to `a`. The
probability spaces may depend on the index `i`, as for the Gibbs measures of systems of growing
size. On a fixed probability space this is bounded convergence for convergence in probability.

## Main results

* `MeasureTheory.tendsto_integral_of_tendsto_measureReal_norm_sub_ge`.
* `MeasureTheory.tendsto_integral_comp_of_tendsto_measureReal_le_dist`: the same for a function of
  the random variables that is continuous at the point.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-- **Concentration implies convergence of the means**: let `μ i` be probability measures and `F i`
eventually uniformly bounded. If `μ i {ω | ε ≤ ‖F i ω - a‖} → 0` for every `ε > 0`, then
`∫ F i ∂(μ i) → a`. -/
theorem tendsto_integral_of_tendsto_measureReal_norm_sub_ge {κ E : Type*} {l : Filter κ}
    {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : ∀ i, Ω i → E} {a : E} {C : ℝ} (hF : ∀ i, AEStronglyMeasurable (F i) (μ i))
    (hC : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ‖F i ω‖ ≤ C)
    (h : ∀ ε > 0, Tendsto (fun i => (μ i).real {ω | ε ≤ ‖F i ω - a‖}) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, F i ω ∂μ i) l (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D : ℝ := |C| + ‖a‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  have hev := (h (ε / 2) (half_pos hε)).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 2 / D by positivity))
  filter_upwards [hev, hC] with i hi hCi
  set s := toMeasurable (μ i) {ω | ε / 2 ≤ ‖F i ω - a‖}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hμs : (μ i).real s = (μ i).real {ω | ε / 2 ≤ ‖F i ω - a‖} := by
    simp only [s, measureReal_def, measure_toMeasurable]
  have hint : Integrable (F i) (μ i) := Integrable.of_bound (hF i) C hCi
  rw [dist_eq_norm]
  calc ‖(∫ ω, F i ω ∂μ i) - a‖ = ‖∫ ω, (F i ω - a) ∂μ i‖ := by
        rw [integral_sub hint (integrable_const a), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, (ε / 2 + s.indicator (fun _ => D) ω) ∂μ i := by
        refine norm_integral_le_of_norm_le
          ((integrable_const _).add ((integrable_const D).indicator hs)) ?_
        filter_upwards [hCi] with ω hω
        by_cases hωs : ω ∈ s
        · rw [indicator_of_mem hωs]
          have := norm_sub_le (F i ω) a
          have := le_abs_self C
          linarith
        · rw [indicator_of_notMem hωs, add_zero]
          exact (not_le.1 fun hge => hωs (subset_toMeasurable _ _ hge)).le
    _ = ε / 2 + (μ i).real s * D := by
        rw [integral_add (integrable_const _) ((integrable_const D).indicator hs), integral_const,
          integral_indicator_const D hs, probReal_univ, one_smul, smul_eq_mul]
    _ < ε := by
        rw [hμs]
        have := (lt_div_iff₀ hD0).1 hi
        linarith

/-- **Means of a function of concentrating random variables**: let `μ i` be probability measures and
let `X i` take values in a metric space. If `μ i {ω | ε ≤ dist (X i ω) a} → 0` for every `ε > 0`,
the function `g` is continuous at `a`, and the random variables `g (X i)` are eventually uniformly
bounded, then `∫ g (X i) ∂(μ i) → g a`. -/
theorem tendsto_integral_comp_of_tendsto_measureReal_le_dist {κ S E : Type*} {l : Filter κ}
    {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)] [PseudoMetricSpace S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → S} {a : S} {g : S → E} {C : ℝ} (hg : ContinuousAt g a)
    (hX : ∀ i, AEStronglyMeasurable (fun ω => g (X i ω)) (μ i))
    (hC : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ‖g (X i ω)‖ ≤ C)
    (h : ∀ ε > 0, Tendsto (fun i => (μ i).real {ω | ε ≤ dist (X i ω) a}) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, g (X i ω) ∂μ i) l (𝓝 (g a)) := by
  refine tendsto_integral_of_tendsto_measureReal_norm_sub_ge μ hX hC fun ε hε => ?_
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => measureReal_mono fun ω hω => ?_)
    (h δ hδ)
  exact not_lt.1 fun hlt => (hgδ hlt).not_ge ((dist_eq_norm (g (X i ω)) _).symm ▸ hω)

end MeasureTheory
