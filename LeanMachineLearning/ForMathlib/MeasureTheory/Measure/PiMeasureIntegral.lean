/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Kernel.MeasurableIntegral
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture

/-!
# Integrals against a product of random measures

For a finite index type `S`, the map `X ↦ ∫ f d(⊗_s X s)` on `S → Measure α` is measurable on the
set of tuples of probability measures (`Measure.measurable_pi_family` gives the measurability of
`X ↦ ⊗_s X s` for probability measures). The set of tuples is not all of `S → Measure α`, so the
statement is an almost everywhere one for a measure on `S → Measure α` that is carried by tuples
of probability measures, for instance the law `⊗_s (P.map κ)` of i.i.d. random probability
measures `κ ω_s`.

## Main declarations

* `MeasureTheory.measurableSet_isProbabilityMeasure`: probability measures form a measurable set.
* `MeasureTheory.aestronglyMeasurable_integral_measure_pi`: `X ↦ ∫ f d(⊗_s X s)` is a.e. strongly
  measurable.
* `MeasureTheory.aemeasurable_comp_integral_measure_pi`: the same after composing finitely many of
  them with a measurable function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {α S J : Type*} [MeasurableSpace α] [Fintype S]

/-- The probability measures form a measurable subset of the space of measures. -/
theorem measurableSet_isProbabilityMeasure :
    MeasurableSet {m : Measure α | IsProbabilityMeasure m} := by
  have : {m : Measure α | IsProbabilityMeasure m} =
      (fun m : Measure α => m Set.univ) ⁻¹' {1} := by
    ext m; simp [isProbabilityMeasure_iff]
  rw [this]
  exact (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)

/-- **Integrals against a product of random probability measures are measurable.** If almost
every tuple `X` of measures consists of probability measures, then `X ↦ ∫ f d(⊗_s X s)` is almost
everywhere strongly measurable. -/
theorem aestronglyMeasurable_integral_measure_pi [Nonempty α] {μ₀ : Measure (S → Measure α)}
    (hμ₀ : ∀ᵐ X ∂μ₀, ∀ s, IsProbabilityMeasure (X s)) {f : (S → α) → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun X : S → Measure α => ∫ y, f y ∂Measure.pi X) μ₀ := by
  classical
  let fix : Measure α → Measure α := fun m =>
    if IsProbabilityMeasure m then m else Measure.dirac (Classical.arbitrary α)
  have hfix : Measurable fix :=
    Measurable.ite measurableSet_isProbabilityMeasure measurable_id measurable_const
  have hfixp : ∀ m, IsProbabilityMeasure (fix m) := fun m => by
    by_cases h : IsProbabilityMeasure m
    · simp only [fix, h, ite_true]
    · simp only [fix, h, ite_false]; infer_instance
  have : ∀ (s : S) (X : S → Measure α), IsProbabilityMeasure (fix (X s)) := fun _ _ => hfixp _
  let κ : Kernel (S → Measure α) (S → α) :=
    ⟨fun X => Measure.pi fun s => fix (X s),
      Measure.measurable_pi_family (ν := fun (s : S) (X : S → Measure α) => fix (X s)) fun s =>
        hfix.comp (measurable_pi_apply s)⟩
  have hsm : StronglyMeasurable fun X : S → Measure α => ∫ y, f y ∂κ X :=
    hf.stronglyMeasurable.integral_kernel
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [hμ₀] with X hX
  have : (fun s => fix (X s)) = X := funext fun s => by simp [fix, hX s]
  change ∫ y, f y ∂Measure.pi (fun s => fix (X s)) = ∫ y, f y ∂Measure.pi X
  rw [this]

/-- A measurable function of finitely many integrals against `⊗_s X s` is a.e. measurable in the
tuple `X` of random probability measures. -/
theorem aemeasurable_comp_integral_measure_pi [Nonempty α] [Finite J]
    {μ₀ : Measure (S → Measure α)} (hμ₀ : ∀ᵐ X ∂μ₀, ∀ s, IsProbabilityMeasure (X s))
    {f : J → (S → α) → ℝ} (hf : ∀ j, Measurable (f j)) {V : (J → ℝ) → ℝ} (hV : Measurable V) :
    AEMeasurable (fun X : S → Measure α => V fun j => ∫ y, f j y ∂Measure.pi X) μ₀ :=
  hV.comp_aemeasurable (aemeasurable_pi_iff.2 fun j =>
    (aestronglyMeasurable_integral_measure_pi hμ₀ (hf j)).aemeasurable)

end MeasureTheory
