/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesCountsMixture
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesClauseCount

/-!
# Proposition 6.4.6

The magnetizations `w` of the removed sites, with independent means `X_i ~ μ` of the other sites,
have a law that is within `4 k² q γ / N + 2 k P(Ω)` of `T_γ μ ⊗ ⋯ ⊗ T_γ μ` for the `ℓ¹` transport
cost: the law of `w` is within `2 k P(Ω)` of the product of `T_{γ'}μ` (the removed sites are read
by independent Poisson counts of terms of rate `γ' = lam C(N - k, q)`,
`RemovedSitesCountsMixture`), and `T_{γ'}μ` is within `2 (γ - γ')` of `T_γ μ` by (6.61), with
`γ - γ' ≤ 2 k q γ / N`.

## Main declarations

* `SpinGlasses.transportCost_le_pi_of_rate_removed_sites`: the change of the rate from `γ'` to `γ`,
  for a general spin space.
* `SpinGlasses.transportCost_removedSitesField_le_cavityOperator`: Proposition 6.4.6.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.6, (6.97).
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

/-- **The change of the rate in Proposition 6.4.6, for a general spin space.** Let `L` be the law of
the variables of the removed sites, with values in a metric space `X`, and let `Op γ` be a family of
laws on `X` with `d(Op γ', Op (γ' + δ)) ≤ 2 δ`. If `L` is within `ε` of the product of the laws
`Op γ'`, where `γ' = lam C(N - k, q)` is the rate of the clauses that meet the removed sites in one
given site, then `L` is within `4 k² q γ / N + ε` of the product of the laws `Op γ`. -/
theorem transportCost_le_pi_of_rate_removed_sites (q : ℕ) {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    (A : Finset ι) (lam γ : ℝ≥0) (hγ : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ)
    (hA : A.card < Fintype.card ι) (hq : q + 1 < Fintype.card ι)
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
  set N := Fintype.card ι with hN
  set k := A.card with hk'
  have hγn : γ = lam * (((N - 1).choose q : ℕ) : ℝ≥0) := by
    apply NNReal.coe_injective
    push_cast
    exact hγ.symm
  set γ' : ℝ≥0 := lam * (((N - k).choose q : ℕ) : ℝ≥0) with hγ'def
  have hγ'sum : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, lam = γ' := by
    intro ℓ
    rw [Finset.sum_const, card_filter_inter_eq_singleton q A (not_not.1 ℓ.property), hcardI,
      nsmul_eq_mul, hγ'def, mul_comm]
  have hle : γ' ≤ γ := by
    rw [hγn, hγ'def]
    exact mul_le_mul_right (Nat.cast_le.2 (Nat.choose_le_choose q (by omega))) lam
  set δ : ℝ≥0 := γ - γ' with hδdef
  have hδ : γ = γ' + δ := (add_tsub_cancel_of_le hle).symm
  have h1 := hL γ' hγ'sum
  have h2 : transportCost (fun z : ({j // ¬ j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => ∑ ℓ,
      edist (z.1 ℓ) (z.2 ℓ))
      (Measure.pi fun _ : {j // ¬ j ∉ A} => Op γ')
      (Measure.pi fun _ : {j // ¬ j ∉ A} => Op γ) ≤
      A.card * (2 * (δ : ℝ≥0∞)) := by
    have := transportCost_pi_le (fun _ : {j // ¬ j ∉ A} => fun z : X × X => edist z.1 z.2)
      (fun _ => measurable_edist) (fun _ => Op γ')
      (fun _ => Op (γ' + δ))
    rw [← hδ] at this
    refine this.trans ?_
    calc ∑ _ℓ : {j // ¬ j ∉ A}, transportCost (fun z : X × X => edist z.1 z.2)
          (Op γ') (Op γ)
        ≤ ∑ _ℓ : {j // ¬ j ∉ A}, 2 * (δ : ℝ≥0∞) := Finset.sum_le_sum fun ℓ _ => by
          rw [hδ]
          exact hOp γ' δ
      _ = A.card * (2 * (δ : ℝ≥0∞)) := by
          rw [Finset.sum_const, Finset.card_univ, hcardL, nsmul_eq_mul]
  have : Nonempty X := nonempty_of_isProbabilityMeasure (Op 0)
  have htri := transportCost_sum_edist_triangle L
    (Measure.pi fun _ : {j // ¬ j ∉ A} => Op γ') (Measure.pi fun _ : {j // ¬ j ∉ A} => Op γ)
  refine htri.trans ?_
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    exact_mod_cast (by omega : 0 < N)
  have hrate : (N : ℝ) * δ ≤ 2 * k * q * γ := by
    have hδr : (δ : ℝ) = lam * ((N - 1).choose q : ℝ) - lam * ((N - k).choose q : ℝ) := by
      rw [hδdef, NNReal.coe_sub hle, hγn, hγ'def]
      push_cast
      ring
    have hγr : (γ : ℝ) = lam * ((N - 1).choose q : ℝ) := by rw [hγn]; push_cast; ring
    have := mul_choose_pred_sub_choose_le (N := N) (q := q) (k := k) hk (by omega) (by omega)
    have h0 : (0 : ℝ) ≤ lam := lam.val_nonneg
    rw [hδr, hγr]
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have hreal : (A.card : ℝ≥0∞) * (2 * (δ : ℝ≥0∞)) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) := by
    have e : (A.card : ℝ≥0∞) * (2 * (δ : ℝ≥0∞)) = ENNReal.ofReal (k * (2 * δ)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hNpos]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left hrate hk0]
  rw [add_comm]
  exact add_le_add (h2.trans hreal) h1

/-- **Proposition 6.4.6.** -/
theorem transportCost_removedSitesField_le_cavityOperator (q : ℕ)
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (A : Finset ι) (lam γ : ℝ≥0) (hγ : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ)
    (hA : A.card < Fintype.card ι) (hq : q + 1 < Fintype.card ι) (d : ℕ × (ℕ → T))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μ) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
        2 * A.card * dilutedDisorder ι (q + 1) ν lam
          (removedSitesBad (q + 1) A) := by
  have hcardL : Fintype.card {j // ¬ j ∉ A} = A.card := by
    simp [Fintype.card_subtype]
  exact transportCost_le_pi_of_rate_removed_sites q A lam γ hγ hA hq
    (Op := fun γ => dilutedFieldOperator θ ν γ μ)
    (fun γ' hγ' => by
      simpa only [hcardL] using transportCost_removedSitesField_le_pi_operator q hθm hθ ν hperm
        lam γ' A d hγ' μ hμ)
    fun γ' δ => transportCost_dilutedFieldOperator_poisson_le hθm ν γ' δ μ hμ

end SpinGlasses
