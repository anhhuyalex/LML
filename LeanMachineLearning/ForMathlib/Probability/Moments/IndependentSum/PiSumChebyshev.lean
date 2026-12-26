/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Pi

/-!
# Chebyshev's inequality for a weighted sum over a finite product measure

For an independent family `a j ~ ν` and centered `ℒ²` observables `g j`, the sum `∑ⱼ g j (a j)` has
variance `∑ⱼ Var[g j; ν]`, so Chebyshev bounds its scaled tail.

## Main declarations

* `ProbabilityTheory.measure_pi_ge_abs_mul_sum_le`: the Chebyshev bound
  `ν^ι {ε ≤ |c ∑ⱼ g j (a j)|} ≤ c² (∑ⱼ Var[g j; ν]) / ε²`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Chebyshev's inequality for a sum of independent centered `ℒ²` observables.**  If
`a ~ ν^ι` and each `g j ∈ ℒ²(ν)` has mean zero, then
`ν^ι {a | ε ≤ |c ∑ⱼ g j (a j)|} ≤ c² (∑ⱼ Var[g j; ν]) / ε²`. The centered case of
`TauCeti.meas_ge_le_sum_variance_div_sq_pi`. -/
theorem measure_pi_ge_abs_mul_sum_le {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (g : ι → Ω → ℝ) (hg : ∀ j, MemLp (g j) 2 ν)
    (hmean : ∀ j, ∫ x, g j x ∂ν = 0) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : ι => ν) {a | ε ≤ |c * ∑ j, g j (a j)|} ≤
      ENNReal.ofReal (c ^ 2 * (∑ j, Var[g j; ν]) / ε ^ 2) := by
  simpa only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, sub_zero,
    variance_const_mul, ← Finset.mul_sum] using TauCeti.meas_ge_le_sum_variance_div_sq_pi
      (μ := fun _ : ι => ν) (f := fun j x => c * g j x) (fun j => (hg j).const_mul c) hε

end ProbabilityTheory
