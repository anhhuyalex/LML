/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPiSumEdist

/-!
# Transport cost between mixtures over a countable index

Two mixtures `∑_k P{k} • μ_k` and `∑_k P{k} • ν_k` over a countable index `k` with the same weights
are at transport cost at most the weighted sum of bounds on the costs between `μ_k` and `ν_k`,
where a bound means a coupling with that cost. For laws of images of a product measure `P ⊗ ρ`
with a countable discrete first factor, the fibres are the laws given `k`.

## Main declarations

* `MeasureTheory.transportCost_sum_le_tsum`: mixtures of couplings.
* `MeasureTheory.map_prod_eq_sum_map_fibre`: the law of an image of `P ⊗ ρ`, `P` on a countable
  discrete space, is the mixture of the fibre laws.
* `MeasureTheory.transportCost_map_prod_le_lintegral_of_fibres`: the fibre-wise bound.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {κ α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Mixtures of couplings.** If for every `k` the measures `μ k` and `ν k` have a coupling of
cost at most `b k`, the sums `∑ μ k` and `∑ ν k` are at transport cost at most `∑ b k`. -/
theorem transportCost_sum_le_tsum (c : α → β → ℝ≥0∞) (μ : κ → Measure α)
    (ν : κ → Measure β) (b : κ → ℝ≥0∞)
    (h : ∀ k, ∃ Γ : Measure (α × β), Γ.fst = μ k ∧ Γ.snd = ν k ∧ ∫⁻ x, c x.1 x.2 ∂Γ ≤ b k) :
    transportCost c (Measure.sum μ) (Measure.sum ν) ≤ ∑' k, b k := by
  choose Γ h₁ h₂ h₃ using h
  have e₁ : (Measure.sum Γ).fst = Measure.sum μ := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.sum_apply _ (measurable_fst hs), Measure.sum_apply _ hs]
    exact tsum_congr fun k => by rw [← h₁ k, Measure.fst_apply hs]
  have e₂ : (Measure.sum Γ).snd = Measure.sum ν := by
    ext s hs
    rw [Measure.snd_apply hs, Measure.sum_apply _ (measurable_snd hs), Measure.sum_apply _ hs]
    exact tsum_congr fun k => by rw [← h₂ k, Measure.snd_apply hs]
  refine (transportCost_le e₁ e₂).trans ?_
  rw [lintegral_sum_measure]
  exact tsum_le_tsum h₃

variable {Ω₁ E : Type*} [MeasurableSpace κ] [MeasurableSpace Ω₁] [MeasurableSpace E]

/-- **The law of an image of `P ⊗ ρ` as a mixture of the fibre laws.** -/
theorem map_prod_eq_sum_map_fibre [Countable κ] [MeasurableSingletonClass κ] (P : Measure κ)
    (ρ : Measure Ω₁) [SFinite ρ] {G : κ × Ω₁ → E} (hG : Measurable G) :
    (P.prod ρ).map G = Measure.sum fun k => P {k} • ρ.map fun x => G (k, x) := by
  ext s hs
  rw [Measure.map_apply hG hs, Measure.prod_apply (hG hs), Measure.sum_apply _ hs,
    lintegral_countable']
  refine tsum_congr fun k => ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hs, mul_comm]
  rfl

/-- **The fibre-wise bound.** The laws of images `G (k, x)` and `G' (k, x')` of `P ⊗ ρ` and
`P ⊗ ρ'`, `P` on a countable discrete space, are at transport cost at most `∫ b dP` if for every
`k` the fibre laws have a coupling of cost at most `b k`. -/
theorem transportCost_map_prod_le_lintegral_of_fibres {Ω₂ F : Type*} [MeasurableSpace Ω₂]
    [MeasurableSpace F] [Countable κ] [MeasurableSingletonClass κ] (P : Measure κ)
    (ρ : Measure Ω₁) [SFinite ρ] (ρ' : Measure Ω₂) [SFinite ρ'] {G : κ × Ω₁ → E}
    (hG : Measurable G) {G' : κ × Ω₂ → F} (hG' : Measurable G') (c : E → F → ℝ≥0∞)
    (b : κ → ℝ≥0∞)
    (h : ∀ k, ∃ Γ : Measure (E × F), Γ.fst = ρ.map (fun x => G (k, x)) ∧
      Γ.snd = ρ'.map (fun x => G' (k, x)) ∧ ∫⁻ x, c x.1 x.2 ∂Γ ≤ b k) :
    transportCost c ((P.prod ρ).map G) ((P.prod ρ').map G') ≤ ∫⁻ k, b k ∂P := by
  rw [map_prod_eq_sum_map_fibre P ρ hG, map_prod_eq_sum_map_fibre P ρ' hG',
    lintegral_countable']
  refine (transportCost_sum_le_tsum c _ _ (fun k => b k * P {k}) fun k => ?_).trans_eq rfl
  obtain ⟨Γ, h₁, h₂, h₃⟩ := h k
  refine ⟨P {k} • Γ, ?_, ?_, ?_⟩
  · ext s hs
    rw [Measure.fst_apply hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← h₁,
      Measure.fst_apply hs]
  · ext s hs
    rw [Measure.snd_apply hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← h₂,
      Measure.snd_apply hs]
  · rw [lintegral_smul_measure, smul_eq_mul, mul_comm]
    exact mul_le_mul_left h₃ _

section SumEdist

variable {L : Type*} [Fintype L]

/-- The diagonal coupling of a measure with itself costs nothing for the `ℓ¹` cost. -/
theorem exists_coupling_sum_edist_eq_zero (m : Measure (L → ℝ)) :
    ∃ Γ : Measure ((L → ℝ) × (L → ℝ)), Γ.fst = m ∧ Γ.snd = m ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ = 0 :=
  exists_coupling_pi_sum_edist_eq_zero m

/-- **The product coupling of two laws concentrated on `[-1, 1]^L`** costs at most `2 |L|` for the
`ℓ¹` cost: every coordinate differs by at most two. -/
theorem exists_coupling_sum_edist_le_two (m₁ m₂ : Measure (L → ℝ)) [IsProbabilityMeasure m₁]
    [IsProbabilityMeasure m₂] (h₁ : ∀ᵐ x ∂m₁, ∀ ℓ, x ℓ ∈ Set.Icc (-1 : ℝ) 1)
    (h₂ : ∀ᵐ x ∂m₂, ∀ ℓ, x ℓ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ Γ : Measure ((L → ℝ) × (L → ℝ)), Γ.fst = m₁ ∧ Γ.snd = m₂ ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ ≤ 2 * Fintype.card L :=
  exists_coupling_pi_sum_edist_le_mul m₁ m₂ (C := Set.Icc (-1 : ℝ) 1) (c := 2)
    (fun a ha b hb => by
      rw [edist_dist, Real.dist_eq]
      calc ENNReal.ofReal |a - b| ≤ ENNReal.ofReal 2 :=
            ENNReal.ofReal_le_ofReal (by
              rw [abs_le]
              constructor <;> linarith [ha.1, ha.2, hb.1, hb.2])
        _ = 2 := by simp) h₁ h₂

end SumEdist

end MeasureTheory
