/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConcentrationAtDifferentiability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Concentration of a part of the energy of the patterns

Let the energy of the configuration `σ` for the pattern `z` be `U σ z + (y - t) W σ z`. The free
energy is convex in the parameter `y`. If its mean, minus an affine function of `y`, has a limit on
some scale `n` that is differentiable at `t`, and if its fluctuations are smaller than `n`, then the
energy `∑ₐ W σ (x a)` is concentrated on the scale `n` under the Gibbs measure at `y = t`. The
patterns may have any joint law on any space.

The theorem is `tendsto_div_integral_integral_abs_sub_count_tilted_of_affine` for the free energy of
the Ising perceptron. It is used for the energy of weak patterns, both for a positive fraction of
weak patterns and for many weak patterns.

## Main results

* `SpinGlasses.tendsto_div_integral_integral_abs_sub_sum_pattern`: the concentration of the energy.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7, for the method.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlasses

/-- **The energy of the patterns in the direction** `W` **is concentrated if the free energy is
differentiable in this direction.** Let `φ i y` be the free energy for the energies
`U i σ z + (y - t) W i σ z` of the patterns `z`. For `y` near `t` let
`(𝔼 φ i y - c i - y d i) / n i` converge to `p y`, and let the fluctuations of `φ i y` be of smaller
order than `n i → ∞`. If `p` is differentiable at `t`, then the energy `∑ₐ W i σ (x a)` has
fluctuations of smaller order than `n i` under the Gibbs measure for `U i`. The law `P i` of the
patterns is arbitrary. -/
theorem tendsto_div_integral_integral_abs_sub_sum_pattern {ι : Type*} {l : Filter ι}
    {𝒳 : ι → Type*} [∀ i, MeasurableSpace (𝒳 i)] {N m : ι → ℕ} {P : ∀ i, Measure (Fin (m i) → 𝒳 i)}
    [∀ i, IsProbabilityMeasure (P i)] {U W : ∀ i, (Fin (N i) → ℤˣ) → 𝒳 i → ℝ}
    (hU : ∀ᶠ i in l, ∀ σ, Integrable (fun x => ∑ a, U i σ (x a)) (P i))
    (hW : ∀ᶠ i in l, ∀ σ, Integrable (fun x => ∑ a, W i σ (x a)) (P i)) (c d : ι → ℝ) {n : ι → ℝ}
    (hn : Tendsto n l atTop) {p : ℝ → ℝ} {t : ℝ} {φ : ∀ i, ℝ → (Fin (m i) → 𝒳 i) → ℝ}
    (hφ : ∀ i y x, φ i y x = isingPatternFreeEnergy (fun σ z => U i σ z + (y - t) * W i σ z) x)
    (hp : ∀ᶠ y in 𝓝 t, Tendsto (fun i => (∫ x, φ i y x ∂P i - (c i + y * d i)) / n i) l (𝓝 (p y)))
    (hv : ∀ᶠ y in 𝓝 t,
      Tendsto (fun i => (∫ x, |φ i y x - ∫ x', φ i y x' ∂P i| ∂P i) / n i) l (𝓝 0))
    (hd : DifferentiableAt ℝ p t) :
    Tendsto (fun i => (∫ x, ∫ σ, |∑ a, W i σ (x a) - ∫ x, ∫ σ, ∑ a, W i σ (x a)
          ∂(Measure.count.tilted fun σ => ∑ a, U i σ (x a)) ∂P i|
        ∂(Measure.count.tilted fun σ => ∑ a, U i σ (x a)) ∂P i) / n i) l (𝓝 0) := by
  have hφ' (i y x) : φ i y x = Real.log (∑ σ, Real.exp (∑ a, U i σ (x a) - t * ∑ a, W i σ (x a) +
      -Real.log (2 ^ N i) + y * ∑ a, W i σ (x a))) := by
    rw [hφ, isingPatternFreeEnergy_eq_log_sum_exp]
    refine congrArg Real.log (Finset.sum_congr rfl fun σ _ => congrArg Real.exp ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hX : ∀ᶠ i in l, ∀ σ, Integrable (fun x => ∑ a, U i σ (x a) - t * ∑ a, W i σ (x a) +
      -Real.log (2 ^ N i)) (P i) := (hU.and hW).mono fun i hi σ =>
    ((hi.1 σ).sub ((hi.2 σ).const_mul t)).add (integrable_const _)
  have hG (i) (x : Fin (m i) → 𝒳 i) : (Measure.count.tilted fun σ => ∑ a, U i σ (x a) -
      t * ∑ a, W i σ (x a) + -Real.log (2 ^ N i) + t * ∑ a, W i σ (x a)) =
        Measure.count.tilted fun σ => ∑ a, U i σ (x a) := by
    rw [← Measure.tilted_add_const _ (fun σ => ∑ a, U i σ (x a)) (-Real.log (2 ^ N i))]
    exact congrArg _ (funext fun σ => by ring)
  have key := tendsto_div_integral_integral_abs_sub_count_tilted_of_affine c d
    (hX.mono fun i hi σ => (hi σ).aemeasurable) hW hφ' ((hX.and hW).mono fun i hi y => by
      rw [funext (hφ' i y)]
      exact integrable_log_sum_exp fun σ => (hi.1 σ).add ((hi.2 σ).const_mul y)) hn hp hv hd
    fun _ => rfl
  simpa only [hG] using key

end SpinGlasses
