/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

/-!
# The product coupling for the `ℓ¹` cost on `E ^ L`

For a finite index type `L` and a pseudo-extended-metric space `E`, the product coupling of two laws
on `L → E` concentrated on a set of diameter at most `c` has cost at most `c |L|`, for the cost
`∑ ℓ, edist (x ℓ) (y ℓ)` (`MeasureTheory.exists_coupling_pi_sum_edist_le_mul`). The diagonal
coupling, of cost zero, is the case of a general cost:
`MeasureTheory.lintegral_diagonalCoupling_eq_zero`. For two random vectors `U`, `V` on the same
space with `E ‖U ℓ - V ℓ‖ ≤ B` for every `ℓ` the cost is at most `|L| B`
(`MeasureTheory.transportCost_map_sum_edist_le_of_integral_norm_sub_le`).
-/

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {L E : Type*} [Fintype L] [MeasurableSpace E] [PseudoEMetricSpace E]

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

/-- **The `ℓ¹` transport cost of two families of random vectors on the same space.** If each
coordinate satisfies `E ‖U ℓ - V ℓ‖ ≤ B`, then the laws of `U` and `V` are at transport cost at most
`|L| B` for the cost `∑ ℓ, ‖x ℓ - y ℓ‖`: use the joint law of `U` and `V` as coupling. -/
theorem transportCost_map_sum_edist_le_of_integral_norm_sub_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {U V : Ω → L → E} (hU : Measurable U) (hV : Measurable V)
    (hint : ∀ ℓ, Integrable (fun ω => U ω ℓ - V ω ℓ) P) {B : ℝ}
    (hB : ∀ ℓ, ∫ ω, ‖U ω ℓ - V ω ℓ‖ ∂P ≤ B) :
    transportCost (fun z : (L → E) × (L → E) => ∑ ℓ, edist (z.1 ℓ) (z.2 ℓ)) (P.map U) (P.map V) ≤
      ENNReal.ofReal (Fintype.card L * B) := by
  refine (transportCost_le_lintegral_of_hasLaw_of_hasLaw ⟨hU.aemeasurable, rfl⟩
    ⟨hV.aemeasurable, rfl⟩ (by fun_prop)).trans ?_
  rw [lintegral_finsetSum _ fun ℓ _ => by fun_prop, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ℓ _ => ?_
  simp only [eDist_eq_eNorm_sub]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint ℓ)]
  exact ENNReal.ofReal_le_ofReal (hB ℓ)

end MeasureTheory
