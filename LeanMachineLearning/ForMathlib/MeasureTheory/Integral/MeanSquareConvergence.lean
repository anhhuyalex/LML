/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ParametrizedL2

/-!
# Convergence in mean square gives convergence of the means

Let `D n` be a measurable function on a probability space `Ω n` that may depend on `n`. If
`∫⁻ (D n)² → 0`, then `∫ D n → 0`. The proof is Jensen's inequality `(∫ D)² ≤ ∫ D²`.

## Main declarations

* `MeasureTheory.tendsto_integral_zero_of_lintegral_ofReal_sq`
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- If the second moments `∫⁻ (D i)²` tend to `0` on probability spaces that may vary with `i`, then
the means `∫ D i` tend to `0`. -/
theorem tendsto_integral_zero_of_lintegral_ofReal_sq {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {D : ∀ i, Ω i → ℝ} (hD : ∀ i, Measurable (D i))
    (h : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (D i ω ^ 2) ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, D i ω ∂P i) l (𝓝 0) := by
  have hreal : Tendsto (fun i => ∫ ω, D i ω ^ 2 ∂P i) l (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun i => ?_
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      ((hD i).pow_const 2).aestronglyMeasurable).symm
  have hsq : Tendsto (fun i => (∫ ω, D i ω ∂P i) ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
      (Eventually.of_forall fun i => sq_nonneg _) ?_
    filter_upwards [h.eventually_lt_const ENNReal.zero_lt_top] with i hi
    refine sq_integral_le_integral_sq (hD i) ⟨((hD i).pow_const 2).aestronglyMeasurable, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
  have := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 this

end MeasureTheory
