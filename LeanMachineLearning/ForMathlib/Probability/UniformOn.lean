/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Integrals against the uniform law on a finite type

* `integral_uniformOn_univ`: integrating against `uniformOn univ` on a finite type is averaging,
  `∫ f ∂(uniformOn univ) = (card Ω)⁻¹ • ∑ x, f x`, for functions with values in any real Banach
  space.
* `integral_pi_uniformOn_univ`: the same for a product of uniform laws, which is the uniform law on
  the product (`uniformOn_pi`).
* `integral_units_uniformOn_eq`: the uniform random sign, `∫ f ∂(uniformOn univ) =
  2⁻¹ • (f 1 + f (-1))` on `ℤˣ`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Integration against the uniform law on a finite type is averaging.** -/
theorem integral_uniformOn_univ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → E) :
    ∫ x, f x ∂(uniformOn (univ : Set Ω)) = (Fintype.card Ω : ℝ)⁻¹ • ∑ x, f x := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, uniformOn_univ]
  simp

/-- **Integration against a product of uniform laws is averaging over the product.** -/
theorem integral_pi_uniformOn_univ {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (f : (ι → Ω) → E) :
    ∫ x, f x ∂(Measure.pi fun _ : ι => uniformOn (univ : Set Ω)) =
      (Fintype.card (ι → Ω) : ℝ)⁻¹ • ∑ x, f x := by
  rw [← uniformOn_pi, pi_univ, integral_uniformOn_univ]

/-- **The uniform random sign** averages a function over `1` and `-1`. -/
theorem integral_units_uniformOn_eq (f : ℤˣ → E) :
    ∫ u, f u ∂(uniformOn (univ : Set ℤˣ)) = (2 : ℝ)⁻¹ • (f 1 + f (-1)) := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp [Int.units_eq_one_or]
  rw [integral_uniformOn_univ, Fintype.card_units_int, huniv, Finset.sum_pair (by decide)]
  norm_num

end ProbabilityTheory
