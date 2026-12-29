/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelSetFreeEnergy
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax

/-!
# A penalty is small on average over dyadic strengths

Subtract the penalty `K D` from a random energy `X` on a finite set. For large `K` the Gibbs measure
prefers small values of `D`, but the product `K ⟨D⟩` need not be small for a given `K`. It is
small on average over `K = 2, 4, …, 2 ^ J`: the sum of these products is at most twice the
difference of the mean free energies with the strengths `1` and `2 ^ J`. In the applications this
difference has a bound that does not depend on `J`.

The reason is that the free energy is convex in `K`, so that `K ⟨D⟩` is at most twice the decrease
of the free energy between `K / 2` and `K`. The sum of these differences telescopes.

## Main results

* `ProbabilityTheory.sum_integral_integral_count_tilted_two_pow_mul_le`: the bound for the sum.
* `ProbabilityTheory.sq_sub_le_two_mul_integral_integral_add`: two numbers are close if a random
  observable is close to both.

## References

No source was found for this form. The inequality for one `K` is Jensen's inequality.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype S] [Nonempty S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **A penalty is small on average over dyadic strengths.** Let `X` be a random energy on a finite
set and `D` a random function with integrable values. The sum over `j < J` of the mean Gibbs
averages of `2 ^ (j + 1) D`, each for the energy `X - 2 ^ (j + 1) D`, is at most twice the
difference of the mean free energies of `X - D` and `X - 2 ^ J D`. The function `D` may have any
sign, and the measure `P` need not be finite. -/
theorem sum_integral_integral_count_tilted_two_pow_mul_le {X D : Ω → S → ℝ}
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P)
    (hD : ∀ a, Integrable (fun ω => D ω a) P) (J : ℕ) :
    ∑ j ∈ Finset.range J, ∫ ω, ∫ a, 2 ^ (j + 1) * D ω a
        ∂Measure.count.tilted (fun a => X ω a - 2 ^ (j + 1) * D ω a) ∂P ≤
      2 * ((∫ ω, Real.log (∑ a, Real.exp (X ω a - D ω a)) ∂P) -
        ∫ ω, Real.log (∑ a, Real.exp (X ω a - 2 ^ J * D ω a)) ∂P) := by
  have hZ' (c : ℝ) : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a - c * D ω a))) P := by
    simpa only [sub_eq_add_neg] using integrable_log_sum_exp_add_of_integrable hX hZ
      (b := fun ω a => -(c * D ω a)) fun a => ((hD a).const_mul c).neg
  have h (j : ℕ) := integral_integral_tilted_le_integral_log_sum_exp_sub (P := P)
    (E := fun ω a => X ω a - 2 ^ (j + 1) * D ω a) (b := fun ω a => 2 ^ j * D ω a)
    (fun a => (hX a).sub ((hD a).aemeasurable.const_mul _)) (hZ' _) fun a => (hD a).const_mul _
  have e (j : ℕ) (x y : ℝ) : x - 2 ^ (j + 1) * y + 2 ^ j * y = x - 2 ^ j * y := by ring
  have e' (j : ℕ) : ∫ ω, ∫ a, 2 ^ (j + 1) * D ω a
      ∂Measure.count.tilted (fun a => X ω a - 2 ^ (j + 1) * D ω a) ∂P =
        2 * ∫ ω, ∫ a, 2 ^ j * D ω a
          ∂Measure.count.tilted (fun a => X ω a - 2 ^ (j + 1) * D ω a) ∂P := by
    simp only [← integral_const_mul]
    ring_nf
  simp only [e] at h
  simp only [e', ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => h j).trans_eq ?_) zero_le_two
  rw [Finset.sum_range_sub' fun j => ∫ ω, Real.log (∑ a, Real.exp (X ω a - 2 ^ j * D ω a)) ∂P]
  simp

omit [Fintype S] in
/-- **Two numbers are close if a random observable is close to both.** Let `m` and `x` be numbers
and `D` an observable of a random Gibbs measure on a finite set. Then `(m - x)²` is at most twice
the sum of the mean Gibbs averages of `(D - m)²` and `(D - x)²`. -/
theorem sq_sub_le_two_mul_integral_integral_add [Finite S] [IsProbabilityMeasure P] {H : Ω → S → ℝ}
    (hH : ∀ a, AEMeasurable (fun ω => H ω a) P) (D : S → ℝ) (m x : ℝ) :
    (m - x) ^ 2 ≤ 2 * (∫ ω, ∫ a, (D a - m) ^ 2 ∂Measure.count.tilted (H ω) ∂P) +
      2 * ∫ ω, ∫ a, (D a - x) ^ 2 ∂Measure.count.tilted (H ω) ∂P := by
  have hi (y : ℝ) := (integrable_integral_count_tilted_of_integrable (μ := P) hH
    (Y := fun _ a => (D a - y) ^ 2) fun _ => integrable_const _).const_mul 2
  have h (ω : Ω) : (m - x) ^ 2 ≤ 2 * (∫ a, (D a - m) ^ 2 ∂Measure.count.tilted (H ω)) +
      2 * ∫ a, (D a - x) ^ 2 ∂Measure.count.tilted (H ω) := by
    have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S)) (f := H ω) .of_finite
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add .of_finite .of_finite]
    simpa using integral_mono (μ := Measure.count.tilted (H ω)) (integrable_const ((m - x) ^ 2))
      .of_finite fun a => (by nlinarith [sq_nonneg (D a - m + (D a - x))] :
        (m - x) ^ 2 ≤ 2 * (D a - m) ^ 2 + 2 * (D a - x) ^ 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi m) (hi x)]
  simpa using integral_mono (integrable_const (μ := P) ((m - x) ^ 2)) ((hi m).add (hi x)) h

end ProbabilityTheory
