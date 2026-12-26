/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Almost sure limits of real Gaussian variables are Gaussian

If `Y i ∼ 𝒩(m i, v i)`, `Y i → X` almost surely, `m i → m₀` and `v i → v₀`, then `X ∼ 𝒩(m₀, v₀)`.
The characteristic function passes to the limit by dominated convergence. The variables need not be
jointly Gaussian, and the limit is along any countably generated filter.

## Main statements

* `ProbabilityTheory.hasLaw_gaussianReal_of_ae_tendsto`
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal

namespace ProbabilityTheory

/-- **An almost sure limit of Gaussian variables is Gaussian**, with the limits of the means and of
the variances as parameters. -/
theorem hasLaw_gaussianReal_of_ae_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {Y : ι → Ω → ℝ} {X : Ω → ℝ}
    {m : ι → ℝ} {v : ι → ℝ≥0} {m₀ : ℝ} {v₀ : ℝ≥0}
    (hY : ∀ i, HasLaw (Y i) (gaussianReal (m i) (v i)) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun i => Y i ω) l (𝓝 (X ω)))
    (hm : Tendsto m l (𝓝 m₀)) (hv : Tendsto v l (𝓝 v₀)) : HasLaw X (gaussianReal m₀ v₀) P := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have := (hY i₀).isProbabilityMeasure
  have hYm (i : ι) : AEMeasurable (Y i) P := (hY i).aemeasurable
  have hX : AEMeasurable X P := aemeasurable_of_tendsto_metrizable_ae l hYm hlim
  have h1 := (tendstoInDistribution_of_ae_tendsto hYm hX hlim).tendsto
  have h2 := (TauCeti.Probability.continuous_gaussianReal.tendsto (m₀, v₀)).comp
    (hm.prodMk_nhds hv)
  exact ⟨hX, congrArg Subtype.val
    (tendsto_nhds_unique (X := ProbabilityMeasure ℝ)
      (h1.congr fun i => Subtype.ext (hY i).map_eq) h2)⟩

end ProbabilityTheory
