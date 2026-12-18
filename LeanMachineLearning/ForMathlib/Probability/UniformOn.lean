/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import Mathlib.Probability.UniformOn
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Integrals against the uniform law on a finite type

* `integral_uniformOn_coe_finset`, `integral_uniformOn_univ`: integrating against `uniformOn
  univ` on a finite type is averaging,
  `∫ f ∂(uniformOn univ) = (card Ω)⁻¹ • ∑ x, f x`, for functions with values in any real Banach
  space.
* `integral_pi_uniformOn_univ`: the same for a product of uniform laws, which is the uniform law on
  the product (`uniformOn_pi`).
* `integral_uniformOn_univ_eq_expect`, `integral_pi_uniformOn_univ_eq_expect`: the same as a finite
  average `𝔼`, for functions valued in an `RCLike` field.
* `integral_units_uniformOn_eq`: the uniform random sign, `∫ f ∂(uniformOn univ) =
  2⁻¹ • (f 1 + f (-1))` on `ℤˣ`.
* `measurePreserving_uniformOn_univ_equiv`, `measurePreserving_pi_uniformOn_univ_equiv`: every
  bijection between finite types preserves the uniform law, in particular every bijection of
  `J → Ω` preserves the product of uniform laws.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Integration against the uniform law on a finite set is averaging.** -/
theorem integral_uniformOn_coe_finset {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (A : Finset Ω) (f : Ω → E) :
    ∫ x, f x ∂(uniformOn (A : Set Ω)) = (A.card : ℝ)⁻¹ • ∑ x ∈ A, f x := by
  have hint : IntegrableOn f (A : Set Ω) Measure.count := by
    rw [← biUnion_of_singleton (A : Set Ω), integrableOn_finite_biUnion A.finite_toSet]
    exact fun x _ => integrableOn_singleton (hx := by simp)
  rw [uniformOn, cond, integral_smul_measure, Measure.count_apply_finset,
    setIntegral_finset _ hint]
  simp [Measure.real]

/-- **Integration against the uniform law on a finite type is averaging.** -/
theorem integral_uniformOn_univ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → E) :
    ∫ x, f x ∂(uniformOn (univ : Set Ω)) = (Fintype.card Ω : ℝ)⁻¹ • ∑ x, f x := by
  rw [← Finset.coe_univ, integral_uniformOn_coe_finset, Finset.card_univ]

/-- **Integration against a product of uniform laws is averaging over the product.** -/
theorem integral_pi_uniformOn_univ {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (f : (ι → Ω) → E) :
    ∫ x, f x ∂(Measure.pi fun _ : ι => uniformOn (univ : Set Ω)) =
      (Fintype.card (ι → Ω) : ℝ)⁻¹ • ∑ x, f x := by
  rw [← uniformOn_pi, pi_univ, integral_uniformOn_univ]

/-- **Integration against the uniform law is the finite average** `𝔼`, for functions valued in
any `RCLike` field. -/
theorem integral_uniformOn_univ_eq_expect {Ω 𝕜 : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [RCLike 𝕜] (f : Ω → 𝕜) :
    ∫ x, f x ∂(uniformOn (univ : Set Ω)) = Finset.univ.expect f := by
  rw [integral_uniformOn_univ, Fintype.expect_eq_sum_div_card, RCLike.real_smul_eq_coe_mul]
  push_cast
  rw [inv_mul_eq_div]

/-- **Integration against a product of uniform laws is the finite average** over the product,
for functions valued in any `RCLike` field (for instance uniform signs, `Ω = ℤˣ`). -/
theorem integral_pi_uniformOn_univ_eq_expect {ι Ω 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [RCLike 𝕜] (f : (ι → Ω) → 𝕜) :
    ∫ x, f x ∂(Measure.pi fun _ : ι => uniformOn (univ : Set Ω)) = Finset.univ.expect f := by
  rw [← uniformOn_pi, pi_univ, integral_uniformOn_univ_eq_expect]

/-- **The uniform random sign** averages a function over `1` and `-1`. -/
theorem integral_units_uniformOn_eq (f : ℤˣ → E) :
    ∫ u, f u ∂(uniformOn (univ : Set ℤˣ)) = (2 : ℝ)⁻¹ • (f 1 + f (-1)) := by
  rw [integral_uniformOn_univ, Fintype.card_units_int, sum_units_int]
  norm_num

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
