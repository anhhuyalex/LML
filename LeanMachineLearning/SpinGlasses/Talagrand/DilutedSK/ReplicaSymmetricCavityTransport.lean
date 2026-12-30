/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesClauseCount
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

/-!
# The change of the rate in Proposition 6.4.6

The law of the variables `w` of the removed sites is within `2 k P(Ω)` of the product of the laws
`T_{γ'}μ`, `γ' = lam C(N - k, q)`, and `T_{γ'}μ` is within `2 (γ - γ')` of `T_γ μ` by (6.61). With
`γ - γ' ≤ 2 k q γ / N` this gives the bound `4 k² q γ / N + 2 k P(Ω)` of Proposition 6.4.6.

## Main declarations

* `SpinGlasses.transportCost_le_pi_of_rate_removed_sites`: the change of the rate from `γ'` to `γ`,
  for a general spin space.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.6, (6.97).
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

/-- **The rate after the removal of `k` sites.** If `γ = lam C(N - 1, q)`, then
`γ = lam C(N - k, q) + δ` with `δ ≥ 0` and `N δ ≤ 2 k q γ`. -/
private theorem exists_rate_removed_sites_add_eq {N q k : ℕ} (hk : 1 ≤ k)
    {lam γ : ℝ≥0} (hγ : (lam : ℝ) * (N - 1).choose q = γ) :
    ∃ δ : ℝ≥0, γ = lam * ((N - k).choose q : ℕ) + δ ∧ (N : ℝ) * δ ≤ 2 * k * q * γ := by
  have hγ' : γ = lam * ((N - 1).choose q : ℕ) := NNReal.coe_injective (by push_cast; exact hγ.symm)
  have hle : lam * ((N - k).choose q : ℕ) ≤ γ := by
    rw [hγ']
    exact mul_le_mul_right (Nat.cast_le.2 (Nat.choose_le_choose q (by omega))) lam
  refine ⟨γ - lam * ((N - k).choose q : ℕ), (add_tsub_cancel_of_le hle).symm, ?_⟩
  have h := mul_le_mul_of_nonneg_left (mul_choose_pred_sub_choose_le (N := N) (q := q) hk)
    lam.coe_nonneg
  rw [NNReal.coe_sub hle, ← hγ]
  push_cast
  linear_combination h

/-- **The change of the rate in Proposition 6.4.6, for a general spin space.** Let `L` be the law of
the variables of the removed sites, with values in a metric space `X`, and let `Op γ` be a family of
laws on `X` with `d(Op γ', Op (γ' + δ)) ≤ 2 δ`. If `L` is within `ε` of the product of the laws
`Op γ'`, where `γ' = lam C(N - k, q)` is the rate of the clauses that meet the removed sites in one
given site, then `L` is within `4 k² q γ / N + ε` of the product of the laws `Op γ`. -/
theorem transportCost_le_pi_of_rate_removed_sites (q : ℕ) {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    (A : Finset ι) (lam γ : ℝ≥0) (hγ : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ)
    (hA : A.card < Fintype.card ι)
    {L : Measure ({j // ¬ j ∉ A} → X)} {Op : ℝ≥0 → Measure X} [∀ γ, IsProbabilityMeasure (Op γ)]
    {ε : ℝ≥0∞}
    (hL : ∀ γ' : ℝ≥0, (∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
        I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, lam = γ') →
      transportCost (fun z : ({j // ¬ j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => ∑ ℓ,
          edist (z.1 ℓ) (z.2 ℓ)) L
        (Measure.pi fun _ => Op γ') ≤ ε)
    (hOp : ∀ γ' δ : ℝ≥0,
        transportCost (fun z : X × X => edist z.1 z.2) (Op γ') (Op (γ' + δ)) ≤ 2 * δ) :
    transportCost (fun z : ({j // ¬ j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ)) L
      (Measure.pi fun _ => Op γ) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) + ε := by
  have hcardL : Fintype.card {j // ¬ j ∉ A} = A.card := by
    simp [Fintype.card_subtype]
  have hcardI : Fintype.card {j // j ∉ A} = Fintype.card ι - A.card := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ A), Fintype.card_subtype]
    simp
  rcases Nat.eq_zero_or_pos A.card with hk0 | hk
  · have hA0 : ∀ x, x ∉ A := fun x hx => by
      have := Finset.card_pos.2 ⟨x, hx⟩
      omega
    have hE : IsEmpty {j // ¬ j ∉ A} := ⟨fun ℓ => ℓ.property (hA0 ℓ.val)⟩
    exact (hL γ fun ℓ => (hE.false ℓ).elim).trans le_add_self
  obtain ⟨δ, hδ, hrate⟩ := exists_rate_removed_sites_add_eq hk hγ
  set γ' : ℝ≥0 := lam * ((Fintype.card ι - A.card).choose q : ℕ)
  have h1 := hL γ' fun ℓ => by
    rw [Finset.sum_const, card_filter_inter_eq_singleton q A (not_not.1 ℓ.property), hcardI]
    exact (nsmul_eq_mul _ _).trans (mul_comm _ _)
  have h2 : transportCost (fun z : ({j // ¬ j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => ∑ ℓ,
      edist (z.1 ℓ) (z.2 ℓ)) (Measure.pi fun _ : {j // ¬ j ∉ A} => Op γ')
      (Measure.pi fun _ : {j // ¬ j ∉ A} => Op γ) ≤ A.card * (2 * (δ : ℝ≥0∞)) := by
    refine (transportCost_pi_le (fun _ : {j // ¬ j ∉ A} => fun z : X × X => edist z.1 z.2)
      (fun _ => measurable_edist) (fun _ => Op γ') fun _ => Op γ).trans ?_
    refine (Finset.sum_le_sum fun ℓ _ => hδ ▸ hOp γ' δ).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, hcardL, nsmul_eq_mul]
  have : Nonempty X := nonempty_of_isProbabilityMeasure (Op 0)
  have hreal : (A.card : ℝ≥0∞) * (2 * (δ : ℝ≥0∞)) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) := by
    have e : (A.card : ℝ≥0∞) * (2 * (δ : ℝ≥0∞)) = ENNReal.ofReal (A.card * (2 * δ)) := by
      simp [ENNReal.ofReal_mul]
    rw [e]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by exact_mod_cast hk.trans hA)).2 ?_)
    linear_combination 2 * (A.card : ℝ) * hrate
  rw [add_comm]
  exact (transportCost_sum_edist_triangle L (Measure.pi fun _ : {j // ¬ j ∉ A} => Op γ') _).trans
    (add_le_add h1 (h2.trans hreal))

end SpinGlasses
