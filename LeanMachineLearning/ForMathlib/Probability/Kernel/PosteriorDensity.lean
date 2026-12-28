/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior

/-!
# Posterior kernels transport densities

Let `κ` be a kernel and `μ` a finite measure. If the input law is changed from `μ` to the measure
with density `h`, then the output law changes from `κ ∘ₘ μ` to the measure whose density is the
posterior mean of `h`. In other words, the posterior kernel `κ†μ` is the adjoint of `κ`, acting on
densities. If `μ` is invariant for a Markov chain, this describes the law after one step by the
time reversed chain.

## Main results

* `ProbabilityTheory.comp_withDensity_eq_withDensity_posterior`: the density of the output law.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 3.17(a).
-/

open MeasureTheory
open scoped ENNReal

public section

namespace ProbabilityTheory

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X} [StandardBorelSpace Ω]
  [Nonempty Ω]

/-- **The posterior mean of the input density is the output density:** if the input law has the
density `h` with respect to `μ`, then the output law has the density `y ↦ ∫ h d(κ†μ) y` with respect
to `κ ∘ₘ μ`. -/
theorem comp_withDensity_eq_withDensity_posterior (κ : Kernel Ω X) [IsFiniteKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {h : Ω → ℝ≥0∞} (hh : Measurable h) :
    κ ∘ₘ μ.withDensity h = (κ ∘ₘ μ).withDensity fun y ↦ ∫⁻ x, h x ∂(κ†μ) y := by
  ext s hs
  have hind : Measurable (s.indicator fun _ : X ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hs
  have hF : Measurable fun p : X × Ω ↦ s.indicator (fun _ ↦ 1) p.1 * h p.2 :=
    (hind.comp measurable_fst).mul (hh.comp measurable_snd)
  have hG : Measurable fun p : Ω × X ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * h p.1 :=
    (hind.comp measurable_snd).mul (hh.comp measurable_fst)
  have key := lintegral_map (μ := μ ⊗ₘ κ) hF measurable_swap
  simp only [Prod.fst_swap, Prod.snd_swap] at key
  rw [← compProd_posterior_eq_map_swap, Measure.lintegral_compProd hF,
    Measure.lintegral_compProd hG] at key
  dsimp only at key
  rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs,
    lintegral_withDensity_eq_lintegral_mul _ hh (κ.measurable_coe hs), ← lintegral_indicator hs]
  refine Eq.trans ?_ (key.symm.trans ?_)
  · refine lintegral_congr fun x ↦ ?_
    rw [lintegral_mul_const _ hind, lintegral_indicator_const hs, one_mul]
    rw [Pi.mul_apply, mul_comm]
  · refine lintegral_congr fun y ↦ ?_
    rw [lintegral_const_mul _ hh]
    by_cases hy : y ∈ s <;> simp [hy]

end ProbabilityTheory

end
