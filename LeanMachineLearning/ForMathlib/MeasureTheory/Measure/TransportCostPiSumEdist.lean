/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

/-!
# Product and diagonal couplings for the `ℓ¹` cost on `E ^ L`

For a finite index type `L` and a pseudo-extended-metric space `E`, the diagonal coupling of a law
on `L → E` with itself has cost zero, and the product coupling of two laws concentrated on a set of
diameter at most `c` has cost at most `c |L|`, for the cost `∑ ℓ, edist (x ℓ) (y ℓ)`.

## Main results

* `MeasureTheory.exists_coupling_pi_sum_edist_eq_zero`,
* `MeasureTheory.exists_coupling_pi_sum_edist_le_mul`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {L E : Type*} [Fintype L] [MeasurableSpace E] [PseudoEMetricSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- **The diagonal coupling on `E^L` has cost zero** for the `ℓ¹` cost `∑ ℓ, edist (x ℓ) (y ℓ)`. -/
theorem exists_coupling_pi_sum_edist_eq_zero (m : Measure (L → E)) :
    ∃ Γ : Measure ((L → E) × (L → E)), Γ.fst = m ∧ Γ.snd = m ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ = 0 := by
  have hm : Measurable fun x : L → E => (x, x) := measurable_id.prodMk measurable_id
  refine ⟨m.map fun x => (x, x), ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.snd, Measure.map_map measurable_snd hm]
    exact Measure.map_id
  · have hc : Measurable fun p : (L → E) × (L → E) => ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) :=
      Finset.measurable_sum _ fun ℓ _ => measurable_edist.comp
        (((measurable_pi_apply ℓ).comp measurable_fst).prodMk
          ((measurable_pi_apply ℓ).comp measurable_snd))
    rw [lintegral_map hc hm]
    simp

omit [OpensMeasurableSpace E] in
/-- **The product coupling on `E^L` has cost at most `c |L|`** if both laws are concentrated on a
set `C` of diameter at most `c`. -/
theorem exists_coupling_pi_sum_edist_le_mul (m₁ m₂ : Measure (L → E)) [IsProbabilityMeasure m₁]
    [IsProbabilityMeasure m₂] {C : Set E} {c : ℝ≥0∞} (hC : ∀ a ∈ C, ∀ b ∈ C, edist a b ≤ c)
    (h₁ : ∀ᵐ x ∂m₁, ∀ ℓ, x ℓ ∈ C) (h₂ : ∀ᵐ x ∂m₂, ∀ ℓ, x ℓ ∈ C) :
    ∃ Γ : Measure ((L → E) × (L → E)), Γ.fst = m₁ ∧ Γ.snd = m₂ ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ ≤ c * Fintype.card L := by
  refine ⟨m₁.prod m₂, Measure.fst_prod, Measure.snd_prod, ?_⟩
  have a1 : ∀ᵐ p ∂(m₁.prod m₂), ∀ ℓ, p.1 ℓ ∈ C :=
    (Measure.quasiMeasurePreserving_fst (μ := m₁) (ν := m₂)).ae h₁
  have a2 : ∀ᵐ p ∂(m₁.prod m₂), ∀ ℓ, p.2 ℓ ∈ C :=
    (Measure.quasiMeasurePreserving_snd (μ := m₁) (ν := m₂)).ae h₂
  calc ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂(m₁.prod m₂) ≤ ∫⁻ _p, (c * Fintype.card L : ℝ≥0∞)
        ∂(m₁.prod m₂) := by
        refine lintegral_mono_ae ?_
        filter_upwards [a1, a2] with p hp1 hp2
        calc ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ≤ ∑ _ℓ : L, c :=
              Finset.sum_le_sum fun ℓ _ => hC _ (hp1 ℓ) _ (hp2 ℓ)
          _ = c * Fintype.card L := by simp [mul_comm]
    _ = c * Fintype.card L := by simp

end MeasureTheory
