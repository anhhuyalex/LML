/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSitesLaw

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
        transportCost (fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ))
          ((Measure.pi fun _ : {I : Finset ι // I.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
            fun ω ℓ => gibbsSiteDensity p θ η (fun I => (ω I).1) (fun I => (ω I).2) ℓ.1)
          ((Measure.pi fun _ : {I : Finset ι // I.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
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
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set P := Measure.pi fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hP
  set U : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → {j // ¬ j ∉ A} → Lp ℝ 1 η :=
    fun ω ℓ => gibbsSiteDensity p θ η (fun I => (ω I).1) (fun I => (ω I).2) ℓ.1 with hUdef
  set V : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → {j // ¬ j ∉ A} → Lp ℝ 1 η :=
    fun ω ℓ => marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1)
      (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
        ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ with hVdef
  have hUm : Measurable U := measurable_pi_iff.2 fun ℓ =>
    (measurable_pi_apply ℓ.1).comp (measurable_gibbsSiteDensity η hθm hθ)
  have hVm : Measurable V :=
    measurable_marginalDensity_cavityDensity_marginals η hθm hθ A (0, fun _ => t₀)
  have hcm : Measurable (Function.uncurry fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η =>
      ∑ ℓ, edist (u ℓ) (u' ℓ)) :=
    Finset.measurable_sum _ fun ℓ _ => measurable_edist.comp
      (((measurable_pi_apply ℓ).comp measurable_fst).prodMk
        ((measurable_pi_apply ℓ).comp measurable_snd))
  have hlam' : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ := hlam
  have hVmem : ∀ ω ℓ, 0 ≤ᵐ[η] V ω ℓ ∧ ∫ y, V ω ℓ y ∂η = 1 := fun ω ℓ => by
    simp only [hVdef]
    rw [marginalDensity_cavityDensity_marginals_eq η hθm' hθ A (0, fun _ => t₀) ω ℓ]
    exact removedSitesDensity_mem η A (0, fun _ => t₀) _ _ ℓ hθm' hθ
  have hnorm : ∀ ℓ : {j // ¬ j ∉ A}, ∀ ω, ‖U ω ℓ - V ω ℓ‖ ≤ 2 := fun ℓ ω => by
    have h1 := gibbsSiteDensity_mem η (fun I => (ω I).1) (fun I => (ω I).2) hθm' hθ ℓ.1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_eq_one_of_ae_nonneg_of_integral_eq_one h1.1 h1.2,
      norm_eq_one_of_ae_nonneg_of_integral_eq_one (hVmem ω ℓ).1 (hVmem ω ℓ).2]
    norm_num
  have hGp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
        (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2))) := fun ω =>
    isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ A η ω
  have hPMp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure (Measure.pi fun k : {j // j ∉ A} =>
        ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) := fun ω => by
    have := hGp ω
    have : ∀ k : {j // j ∉ A}, IsProbabilityMeasure (((Measure.pi fun _ : {j // j ∉ A} => η).tilted
        (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) := fun k =>
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance
    infer_instance
  have hpt : ∀ ℓ : {j // ¬ j ∉ A}, ∀ ω, ‖U ω ℓ - V ω ℓ‖ =
      ∫ y, |∫ ε', cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))) (Function.update ε' ℓ y)
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) -
        ∫ ε', cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          (Measure.pi fun k : {j // j ∉ A} =>
            ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
              (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))
          (Function.update ε' ℓ y) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)| ∂η := by
    intro ℓ ω
    have h1 := hGp ω
    have h2 := hPMp ω
    have hUeq : U ω ℓ = marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1)
        (fun I => (ω I).2) ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2)))) ℓ :=
      gibbsSiteDensity_eq_marginalDensity_cavityDensity η hθm' hθ _ _ A ℓ
    rw [hUeq]
    simp only [hVdef]
    rw [norm_sub_eq_integral_abs_sub]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_marginalDensity (integrable_cavityDensity hθm' hθ A η
      (fun I => (ω I).1) (fun I => (ω I).2) ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
        (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2)))) ℓ,
      coeFn_marginalDensity (integrable_cavityDensity hθm' hθ A η
      (fun I => (ω I).1) (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
        ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ] with y e1 e2
    rw [e1, e2]
  obtain ⟨Bv, hBv⟩ : ∃ Bv : ℝ, Bv = K * ((A.card : ℝ) *
        ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1) := ⟨_, rfl⟩
  have hℓ : ∀ ℓ : {j // ¬ j ∉ A}, ∫ ω, ‖U ω ℓ - V ω ℓ‖ ∂P ≤ Bv := fun ℓ => by
    rw [hBv]
    have h65 := hK hθm hSm hθ ν hU η h610 A hkN hpN lam hlam ℓ
    exact le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => hpt ℓ ω)) h65
  have hint : ∀ ℓ, Integrable (fun ω => ‖U ω ℓ - V ω ℓ‖) P := fun ℓ =>
    Integrable.of_bound (continuous_norm.measurable.comp (((measurable_pi_apply ℓ).comp hUm).sub
      ((measurable_pi_apply ℓ).comp hVm))).aestronglyMeasurable 2 (ae_of_all _ fun ω => by
      rw [norm_norm]; exact hnorm ℓ ω)
  refine (transportCost_le_lintegral (P := P) ⟨hUm.aemeasurable, rfl⟩ ⟨hVm.aemeasurable, rfl⟩
    hcm).trans ?_
  have hem : ∀ ℓ : {j // ¬ j ∉ A}, Measurable fun ω => edist (U ω ℓ) (V ω ℓ) := fun ℓ =>
    measurable_edist.comp (((measurable_pi_apply ℓ).comp hUm).prodMk
      ((measurable_pi_apply ℓ).comp hVm))
  rw [lintegral_finsetSum _ fun ℓ _ => hem ℓ]
  have hb : ∀ ℓ : {j // ¬ j ∉ A}, ∫⁻ ω, edist (U ω ℓ) (V ω ℓ) ∂P ≤ ENNReal.ofReal Bv := fun ℓ => by
    have h1 : ∫⁻ ω, edist (U ω ℓ) (V ω ℓ) ∂P = ENNReal.ofReal (∫ ω, ‖U ω ℓ - V ω ℓ‖ ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint ℓ) (ae_of_all _ fun ω => norm_nonneg _)]
      exact lintegral_congr fun ω => by rw [edist_dist, dist_eq_norm]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hℓ ℓ)
  calc ∑ ℓ, ∫⁻ ω, edist (U ω ℓ) (V ω ℓ) ∂P ≤ ∑ _ℓ : {j // ¬ j ∉ A}, ENNReal.ofReal Bv :=
        Finset.sum_le_sum fun ℓ _ => hb ℓ
    _ = _ := by
        have hc : Fintype.card {j // ¬ j ∉ A} = A.card := by simp
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hBv]

end SpinGlasses
