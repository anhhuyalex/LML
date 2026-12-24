/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSitesLaw
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPiSumEdist

/-!
# Lemma 6.4.3 as a transport cost (continuous spins)

Summing the estimates (6.160) of Proposition 6.6.7 over the removed sites bounds the `ℓ¹(L¹(η))`
transport cost between the laws of the Gibbs densities `(Y_ℓ)_{ℓ ∈ A}` and of the densities `v`
under the product of the marginals of the smaller system
(`exists_transportCost_gibbsSiteDensities_le`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.3 (6.80),
  Proposition 6.6.7.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₁ w₂

/-- **Lemma 6.4.3 (6.80) for continuous spins, as a transport cost.** -/
theorem exists_transportCost_gibbsSiteDensities_le (p : ℕ) (hp : 2 ≤ p) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] {T : Type w₂} [MeasurableSpace T]
      {θ : T → (Fin p → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι), A.card < Fintype.card ι →
        p < Fintype.card ι →
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η))] →
        ∀ (lam : ℝ≥0), (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        transportCost (fun z : ({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η) => ∑ ℓ,
            edist (z.1 ℓ) (z.2 ℓ))
          ((dilutedDisorder ι p ν lam).map
            fun ω ℓ => gibbsSiteDensity p θ η (fun I => (ω I).1) (fun I => (ω I).2) ℓ.val)
          ((dilutedDisorder ι p ν lam).map
            fun ω ℓ => marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1)
              (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
                ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
                  (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                    (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ) ≤
        ENNReal.ofReal (A.card * (K * ((A.card : ℝ) * ((lam : ℝ) *
              ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1))) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_integral_abs_marginal_sub_le.{u, w₁, w₂} p hp γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hU η _ _ _ _ _ h610 ι _ _ A hkN hpN _ lam hlam
  have hθ' : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hUm : Measurable fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ℓ : {j // ¬ j ∉ A}) =>
      gibbsSiteDensity p θ η (fun I => (ω I).1) (fun I => (ω I).2) ℓ.val := measurable_pi_iff.2
    fun ℓ => (measurable_pi_apply ℓ.val).comp (measurable_gibbsSiteDensity η hθm hθ')
  have hVm := measurable_marginalDensity_cavityDensity_marginals η hθm hθ A (0, fun _ => t₀)
  have hcard : (A.card : ℝ) = Fintype.card {j // ¬ j ∉ A} := by simp
  refine (transportCost_map_sum_edist_le_of_integral_norm_sub_le hUm hVm (fun ℓ => ?_)
    fun ℓ => ?_).trans_eq (by rw [← hcard])
  · -- two probability densities are at distance at most `2`
    refine Integrable.of_bound (((measurable_pi_apply ℓ).comp hUm).sub
      ((measurable_pi_apply ℓ).comp hVm)).aestronglyMeasurable 2 (ae_of_all _ fun ω => ?_)
    have h1 := gibbsSiteDensity_mem η (fun I => (ω I).1) (fun I => (ω I).2) hθm' hθ' ℓ.val
    rw [marginalDensity_cavityDensity_marginals_eq η hθm' hθ A (0, fun _ => t₀) ω ℓ]
    exact norm_sub_le_two_of_ae_nonneg_of_integral_eq_one h1.1 h1.2
      (removedSitesDensity_mem η A _ _ _ ℓ hθm' hθ).1
      (removedSitesDensity_mem η A _ _ _ ℓ hθm' hθ).2
  · refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans_le
      (hK hθm hSm hθ ν hU η h610 A hkN hpN lam hlam ℓ)
    set G := (Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
      (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))
    have : IsProbabilityMeasure G :=
      isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ A η ω
    have := isProbabilityMeasure_pi_map_eval G
    refine Eq.trans ?_ (norm_marginalDensity_sub_eq (integrable_cavityDensity hθm' hθ A η _ _ G)
      (integrable_cavityDensity hθm' hθ A η _ _ _) ℓ)
    rw [gibbsSiteDensity_eq_marginalDensity_cavityDensity η hθm' hθ _ _ A ℓ]
    rfl

end SpinGlasses
