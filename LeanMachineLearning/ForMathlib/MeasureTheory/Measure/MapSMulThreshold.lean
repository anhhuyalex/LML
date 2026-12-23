/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Threshold sets of homogeneous functions under a rescaled measure

Let `f k` be functions that are homogeneous of degree one under positive factors, for example
linear forms. The rescaled measure `μ.map (c⁻¹ • ·)`, `c > 0`, of the set `{x | ∀ k, t k ≤ f k x}`
is the measure `μ` of the same set with the thresholds `c * t k`.

## Main results

* `MeasureTheory.measureReal_map_inv_smul_setOf_forall_le`.
-/

public section

namespace MeasureTheory

/-- **A rescaling of the measure is a rescaling of the thresholds.** The functions `f k` have to be
homogeneous only for the factor `c⁻¹`. Neither they nor the set have to be measurable. -/
theorem measureReal_map_inv_smul_setOf_forall_le {ι E : Type*} [MulAction ℝ E] [MeasurableSpace E]
    [MeasurableConstSMul ℝ E] (μ : Measure E) {c : ℝ} (hc : 0 < c) {f : ι → E → ℝ}
    (hf : ∀ k x, f k (c⁻¹ • x) = c⁻¹ * f k x) (t : ι → ℝ) :
    (μ.map fun x => c⁻¹ • x).real {x | ∀ k, t k ≤ f k x} = μ.real {x | ∀ k, c * t k ≤ f k x} := by
  rw [measureReal_def, measureReal_def,
    ← MeasurableEquiv.coe_smul₀ (α := E) (inv_ne_zero hc.ne'), MeasurableEquiv.map_apply]
  congr 2
  ext x
  exact forall_congr' fun k => by
    rw [MeasurableEquiv.coe_smul₀, hf, le_inv_mul_iff₀ hc]

end MeasureTheory
