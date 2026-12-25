/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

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
  have hYm : ∀ i, AEMeasurable (Y i) P := fun i => (hY i).aemeasurable
  have hX : AEMeasurable X P := aemeasurable_of_tendsto_metrizable_ae l hYm hlim
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have hP : IsProbabilityMeasure P := (hY i₀).isProbabilityMeasure
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ]; simp⟩
  refine ⟨hX, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have hL : Tendsto (fun i => ∫ ω, Complex.exp (t * Y i ω * Complex.I) ∂P) l
      (𝓝 (∫ ω, Complex.exp (t * X ω * Complex.I) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ae_of_all _ fun ω => ?_)
      (integrable_const _) ?_
    · have := hYm i
      exact (by fun_prop : AEMeasurable (fun ω => Complex.exp (t * Y i ω * Complex.I)) P
        ).aestronglyMeasurable
    · simp [Complex.norm_exp]
    · filter_upwards [hlim] with ω h
      have hc : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp h
  have e : ∀ i, ∫ ω, Complex.exp (t * Y i ω * Complex.I) ∂P =
      Complex.exp (t * m i * Complex.I - v i * t ^ 2 / 2) := fun i => by
    rw [← charFun_gaussianReal, ← (hY i).map_eq, charFun_apply_real,
      integral_map (hYm i) (by fun_prop)]
  have hR : Tendsto (fun i => Complex.exp (t * m i * Complex.I - v i * t ^ 2 / 2)) l
      (𝓝 (Complex.exp (t * m₀ * Complex.I - v₀ * t ^ 2 / 2))) := by
    have hc : Continuous fun p : ℝ × ℝ≥0 =>
        Complex.exp (t * p.1 * Complex.I - (p.2 : ℝ) * t ^ 2 / 2) := by fun_prop
    exact (hc.tendsto (m₀, v₀)).comp (f := fun i => (m i, v i)) (hm.prodMk_nhds hv)
  simp only [e] at hL
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hX (by fun_prop)]
  exact tendsto_nhds_unique hL hR

end ProbabilityTheory
