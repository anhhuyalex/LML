/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

/-!
# Test functions that are Lipschitz for a general cost on a set of full measure

`enorm_integral_sub_le_transportCost` needs a function that is Lipschitz for the extended distance
of a pseudo-extended metric space on the whole space. Often the cost is a different one (an `ℓ¹` cost
on a coordinate subset, as in Talagrand's (6.68)) and the function is controlled only on a set of full
measure for both measures (the cube `[-1, 1]^ι` of magnetizations). The statement here is for an
arbitrary cost `c` and an arbitrary set.

## Main declarations

* `MeasureTheory.enorm_integral_sub_le_transportCost_of_lipschitzOn`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lipschitz test functions for a general cost, on a set of full measure.** If
`‖g x - g y‖ₑ ≤ K c(x, y)` for `x, y` in a set `s` of full `μ`- and `ν`-measure, `K ≠ 0`, and `g`
is integrable for both measures, then `‖∫ g dμ - ∫ g dν‖ₑ ≤ K · transportCost c μ ν`. -/
theorem enorm_integral_sub_le_transportCost_of_lipschitzOn {μ ν : Measure α} {c : α → α → ℝ≥0∞}
    {g : α → E} {K : ℝ≥0} (hK : K ≠ 0) {s : Set α} (hμ : ∀ᵐ x ∂μ, x ∈ s)
    (hν : ∀ᵐ x ∂ν, x ∈ s) (hg : ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ₑ ≤ K * c x y)
    (hgμ : Integrable g μ) (hgν : Integrable g ν) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ₑ ≤ K * transportCost c μ ν := by
  have h0 : (K : ℝ≥0∞) ≠ 0 := by simpa using hK
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.coe_ne_top)]
  refine le_iInf₂ fun π hπ => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  obtain ⟨h₁, h₂⟩ := hπ
  subst h₁ h₂
  have i₁ : Integrable (fun p : α × α => g p.1) π := hgμ.comp_measurable measurable_fst
  have i₂ : Integrable (fun p : α × α => g p.2) π := hgν.comp_measurable measurable_snd
  have a₁ : ∀ᵐ p ∂π, p.1 ∈ s := ae_of_ae_map measurable_fst.aemeasurable hμ
  have a₂ : ∀ᵐ p ∂π, p.2 ∈ s := ae_of_ae_map measurable_snd.aemeasurable hν
  rw [Measure.fst, Measure.snd, integral_map measurable_fst.aemeasurable hgμ.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hgν.aestronglyMeasurable, ← integral_sub i₁ i₂,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [a₁, a₂] with p hp₁ hp₂
  exact hg p.1 hp₁ p.2 hp₂

end MeasureTheory
