/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Weakly convergent measures and uniformly convergent integrands

## Main results

* `MeasureTheory.FiniteMeasure.tendsto_integral_of_tendsto`: if `μs → μ` weakly and `gs → g`
  uniformly, with `gs` bounded continuous, then `∫ gs i ∂μs i → ∫ g ∂μ`.
-/

public section

open Filter
open scoped Topology BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopologyEither X E]

/-- Integration is jointly continuous along weak convergence of the measures and uniform
convergence of the bounded continuous integrands. -/
theorem tendsto_integral_of_tendsto (hμ : Tendsto μs l (𝓝 μ)) {gs : ι → X →ᵇ E} {g : X →ᵇ E}
    (hg : Tendsto gs l (𝓝 g)) :
    Tendsto (fun i => ∫ x, gs i x ∂(μs i : Measure X)) l (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  have hdiff : Tendsto (fun i => ∫ x, (gs i - g) x ∂(μs i : Measure X)) l (𝓝 0) := by
    have hmass : Tendsto (fun i => ((μs i).mass : ℝ)) l (𝓝 (μ.mass : ℝ)) :=
      NNReal.tendsto_coe.2 hμ.mass
    have h := hmass.mul (tendsto_iff_norm_sub_tendsto_zero.1 hg)
    rw [mul_zero] at h
    exact squeeze_zero_norm (fun i => (gs i - g).norm_integral_le_mul_norm _) h
  have h := hdiff.add (tendsto_integral g hμ)
  rw [zero_add] at h
  refine h.congr fun i => ?_
  simp only [FunLike.coe_sub, Pi.sub_apply]
  rw [integral_sub ((gs i).integrable _) (g.integrable _), sub_add_cancel]

end MeasureTheory.FiniteMeasure
