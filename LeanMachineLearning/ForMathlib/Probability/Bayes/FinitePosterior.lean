/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights
public import TauCeti.Probability.Kernel.Posterior

/-!
# Posterior with a finite parameter space

## Main result

* `ProbabilityTheory.posterior_real_singleton_eq_normalizeWeights`: at an observation of positive
  marginal mass, the posterior weights are the normalized products of prior and likelihood.
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace Ω]
  [Nonempty Ω] [Fintype Ω] [MeasurableSingletonClass X]
  {κ : Kernel Ω X} [IsFiniteKernel κ] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Bayes' rule for a finite parameter space**: at an observation `x` of positive marginal mass,
the posterior mass of `ω` is the normalized weight `μ {ω} * κ ω {x}`. -/
theorem posterior_real_singleton_eq_normalizeWeights {x : X} (hx : (κ ∘ₘ μ) {x} ≠ 0) (ω : Ω) :
    ((κ†μ) x).real {ω} = normalizeWeights (fun t => μ.real {t} * (κ t).real {x}) ω := by
  have hmass : (κ ∘ₘ μ) {x} = ∑ t, μ {t} * κ t {x} := by
    rw [Measure.bind_apply (measurableSet_singleton x) κ.aemeasurable, lintegral_fintype]
    simp only [mul_comm]
  rw [normalizeWeights_apply, measureReal_def, posterior_apply_singleton_eq_div hx, hmass,
    ENNReal.toReal_div, ENNReal.toReal_sum
      fun t _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [measureReal_def, ENNReal.toReal_mul]

end ProbabilityTheory
