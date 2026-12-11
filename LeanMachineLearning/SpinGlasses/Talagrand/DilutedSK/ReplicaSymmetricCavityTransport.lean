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

## Main declaration

* `SpinGlasses.transportCost_removedSitesField_le_cavityOperator`: Proposition 6.4.6.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.6, (6.97).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

/-- **Proposition 6.4.6.** -/
theorem transportCost_removedSitesField_le_cavityOperator (q : ℕ)
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (A : Finset ι) (lam γ : ℝ≥0) (hγ : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ)
    (hA : A.card < Fintype.card ι) (hq : q + 1 < Fintype.card ι) (d : ℕ × (ℕ → T))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    transportCost (fun u u' : {j // ¬ j ∉ A} → ℝ => ∑ ℓ, edist (u ℓ) (u' ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μ) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
        2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A) := by
  have hcardL : Fintype.card {j // ¬ j ∉ A} = A.card := by
    simp [Fintype.card_subtype]
  have hcardI : Fintype.card {j // j ∉ A} = Fintype.card ι - A.card := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ A), Fintype.card_subtype]
    simp
  have hθ' : ∀ x, Measurable fun t => θ t x := fun x => hθm.comp measurable_prodMk_right
  rcases Nat.eq_zero_or_pos A.card with hk0 | hk
  · have hA0 : ∀ x, x ∉ A := fun x hx => by
      have := Finset.card_pos.2 ⟨x, hx⟩
      omega
    have hL : IsEmpty {j // ¬ j ∉ A} := ⟨fun ℓ => ℓ.2 (hA0 ℓ.1)⟩
    refine (transportCost_removedSitesField_le_pi_operator q hθm hθ ν hperm lam γ A d
      (fun ℓ => (hL.false ℓ).elim) μ hμ).trans ?_
    rw [hcardL, hk0]
    simp
  set N := Fintype.card ι with hN
  set k := A.card with hk'
  have hγn : γ = lam * (((N - 1).choose q : ℕ) : ℝ≥0) := by
    apply NNReal.coe_injective
    push_cast
    exact hγ.symm
  set γ' : ℝ≥0 := lam * (((N - k).choose q : ℕ) : ℝ≥0) with hγ'def
  have hγ'sum : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, lam = γ' := by
    intro ℓ
    rw [Finset.sum_const, card_filter_inter_eq_singleton q A (not_not.1 ℓ.2), hcardI,
      nsmul_eq_mul, hγ'def, mul_comm]
  have hle : γ' ≤ γ := by
    rw [hγn, hγ'def]
    exact mul_le_mul_right (Nat.cast_le.2 (Nat.choose_le_choose q (by omega))) lam
  set δ : ℝ≥0 := γ - γ' with hδdef
  have hδ : γ = γ' + δ := (add_tsub_cancel_of_le hle).symm
  have h1 := transportCost_removedSitesField_le_pi_operator q hθm hθ ν hperm lam γ' A d hγ'sum μ hμ
  have h2 : transportCost (fun u u' : {j // ¬ j ∉ A} → ℝ => ∑ ℓ, edist (u ℓ) (u' ℓ))
      (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ' μ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μ) ≤
      A.card * (2 * (δ : ℝ≥0∞)) := by
    have := transportCost_pi_le (fun _ : {j // ¬ j ∉ A} => fun x y : ℝ => edist x y)
      (fun _ => measurable_edist) (fun _ => dilutedFieldOperator θ ν γ' μ)
      (fun _ => dilutedFieldOperator θ ν (γ' + δ) μ)
    rw [← hδ] at this
    refine this.trans ?_
    calc ∑ _ℓ : {j // ¬ j ∉ A}, transportCost (fun x y : ℝ => edist x y)
          (dilutedFieldOperator θ ν γ' μ) (dilutedFieldOperator θ ν γ μ)
        ≤ ∑ _ℓ : {j // ¬ j ∉ A}, 2 * (δ : ℝ≥0∞) := Finset.sum_le_sum fun ℓ _ => by
          rw [hδ]
          exact transportCost_dilutedFieldOperator_poisson_le hθm ν γ' δ μ hμ
      _ = A.card * (2 * (δ : ℝ≥0∞)) := by
          rw [Finset.sum_const, Finset.card_univ, hcardL, nsmul_eq_mul]
  have htri := transportCost_sum_edist_triangle
    (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
    (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ' μ)
    (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μ)
  refine htri.trans ?_
  rw [hcardL] at h1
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
    have h0 : (0 : ℝ) ≤ lam := lam.2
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
  calc _ ≤ 2 * (A.card : ℝ≥0∞) * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A) + A.card * (2 * (δ : ℝ≥0∞)) := add_le_add h1 h2
    _ = A.card * (2 * (δ : ℝ≥0∞)) + 2 * (A.card : ℝ≥0∞) * Measure.pi
          (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A) := add_comm _ _
    _ ≤ _ := add_le_add_left hreal _

end SpinGlasses
