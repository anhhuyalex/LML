/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import Mathlib.Probability.UniformOn
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Integrals against the uniform law on a finite type

* `Finset.integral_uniformOn_finset`, `TauCeti.Probability.integral_uniformOn_univ`: in Tau Ceti,
  integrating against `uniformOn univ` on a finite type is averaging,
  `∫ f ∂(uniformOn univ) = (card Ω)⁻¹ • ∑ x, f x`, for functions with values in any real Banach
  space.
* `integral_pi_uniformOn_univ`: the same for a product of uniform laws, which is the uniform law on
  the product (`uniformOn_pi`).
* `integral_pi_uniformOn_univ_eq_expect`: the same as a finite average `𝔼`, for functions valued in
  an `RCLike` field (`TauCeti.Probability.integral_uniformOn_univ_eq_expect` is the case of one
  uniform law).
* `integral_units_uniformOn_eq`: the uniform random sign, `∫ f ∂(uniformOn univ) =
  2⁻¹ • (f 1 + f (-1))` on `ℤˣ`.
* `count_tilted_eq_uniformOn_tilted`: tilting the counting measure or the uniform law gives the same
  measure.
* `measurePreserving_uniformOn_univ_equiv`, `measurePreserving_pi_uniformOn_univ_equiv`: every
  bijection between finite types preserves the uniform law, in particular every bijection of
  `J → Ω` preserves the product of uniform laws.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Integration against a product of uniform laws is averaging over the product.** -/
theorem integral_pi_uniformOn_univ {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (f : (ι → Ω) → E) :
    ∫ x, f x ∂(Measure.pi fun _ : ι => uniformOn (univ : Set Ω)) =
      (Fintype.card (ι → Ω) : ℝ)⁻¹ • ∑ x, f x := by
  rw [← uniformOn_pi, pi_univ, TauCeti.Probability.integral_uniformOn_univ]

/-- **Integration against a product of uniform laws is the finite average** over the product,
for functions valued in any `RCLike` field (for instance uniform signs, `Ω = ℤˣ`). -/
theorem integral_pi_uniformOn_univ_eq_expect {ι Ω 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [RCLike 𝕜] (f : (ι → Ω) → 𝕜) :
    ∫ x, f x ∂(Measure.pi fun _ : ι => uniformOn (univ : Set Ω)) = Finset.univ.expect f := by
  rw [← uniformOn_pi, pi_univ, TauCeti.Probability.integral_uniformOn_univ_eq_expect]

/-- **The uniform random sign** averages a function over `1` and `-1`. -/
theorem integral_units_uniformOn_eq (f : ℤˣ → E) :
    ∫ u, f u ∂(uniformOn (univ : Set ℤˣ)) = (2 : ℝ)⁻¹ • (f 1 + f (-1)) := by
  rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_units_int, sum_units_int]
  norm_num

/-- **Tilting the counting measure and the uniform law** of a finite type gives the same probability
measure. -/
theorem count_tilted_eq_uniformOn_tilted {S : Type*} [Finite S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (F : S → ℝ) :
    (Measure.count : Measure S).tilted F = (uniformOn univ).tilted F := by
  have : Fintype S := .ofFinite S
  rw [uniformOn, ProbabilityTheory.cond, Measure.restrict_univ, Measure.tilted_smul_measure]
  · simp
  · simp

/-- **Every bijection between finite types preserves the uniform law.** -/
theorem measurePreserving_uniformOn_univ_equiv {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (e : α ≃ β) :
    MeasurePreserving e (uniformOn (univ : Set α)) (uniformOn (univ : Set β)) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  exact measurePreserving_of_forall_measure_singleton_eq e _ _ fun x => by
    simp [uniformOn_univ, Fintype.card_congr e]

/-- **Every bijection of `J → Ω` preserves the product of uniform laws** (`uniformOn_pi`). -/
theorem measurePreserving_pi_uniformOn_univ_equiv {J Ω : Type*} [Fintype J] [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : (J → Ω) ≃ (J → Ω)) :
    MeasurePreserving e (Measure.pi fun _ : J => uniformOn (univ : Set Ω))
      (Measure.pi fun _ : J => uniformOn (univ : Set Ω)) := by
  classical
  have := Fintype.ofFinite Ω
  rw [← uniformOn_pi, pi_univ]
  exact measurePreserving_uniformOn_univ_equiv e

end ProbabilityTheory
