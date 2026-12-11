/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFullDisorderBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMixtureCoupling

/-!
# Lemma 6.4.3 as a transport cost

Summing the estimates of Lemma 6.4.3 over the `k` removed sites `ℓ ∈ A`, and coupling the
magnetization vector `u = (⟨σ_ℓ⟩)_{ℓ ∈ A}` with the vector `v` (the ratio under the product of the
marginals of the smaller system) through the same disorder, bounds the `ℓ¹` transport cost between
the laws of `u` and `v` (6.80).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.3, (6.80).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₂

/-- **Lemma 6.4.3, (6.80).** For `2 ≤ p < N` and `k = |A| < N`, under (6.10) and with rate
`γ = lam C(N - 1, p - 1) ≤ γ₀`, the `ℓ¹` transport cost between the laws of
`u = (⟨σ_ℓ⟩)_{ℓ ∈ A}` and of `v` is at most `k` times the per-site bound of
`exists_integral_abs_tilted_sub_cavityRatio_le`. -/
theorem exists_transportCost_magnetizations_le (p : ℕ) (hp : 2 ≤ p) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι), A.card < Fintype.card ι →
        p < Fintype.card ι → ∀ (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        transportCost (fun u u' : {j // ¬ j ∉ A} → ℝ => ∑ ℓ, edist (u ℓ) (u' ℓ))
          ((Measure.pi fun _ : {I : Finset ι // I.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
            fun ω ℓ => ∫ σ, ((σ ℓ.1 : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
              uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))
          ((Measure.pi fun _ : {I : Finset ι // I.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
            fun ω ℓ => cavityRatio p θ A (not_not.1 ℓ.2) (fun I => (ω I).1) (fun I => (ω I).2)
              (Measure.pi fun k : {j // j ∉ A} =>
                ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
                  (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                    (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ≤
        ENNReal.ofReal (A.card * (K * ((A.card : ℝ) * ((lam : ℝ) *
              ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, Real.exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1))) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_abs_tilted_sub_cavityRatio_le.{u, w₂} p hp γ₀
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hU h610 ι _ _ A hkN hpN lam hlam
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  set P := Measure.pi fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hP
  set U : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → {j // ¬ j ∉ A} → ℝ :=
    fun ω ℓ => ∫ σ, ((σ ℓ.1 : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
      uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) with hUdef
  set V : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → {j // ¬ j ∉ A} → ℝ :=
    fun ω ℓ => cavityRatio p θ A (not_not.1 ℓ.2) (fun I => (ω I).1) (fun I => (ω I).2)
      (Measure.pi fun k : {j // j ∉ A} =>
        ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) with hVdef
  have hUm : Measurable U := measurable_pi_iff.2 fun ℓ =>
    measurable_integral_tilted_dilutedEnergy p hθm (f := fun σ => ((σ ℓ.1 : ℤ) : ℝ))
      (measurable_of_finite _) _
  have hVm : Measurable V := measurable_cavityRatio_marginals p hθm A (0, fun _ => t₀)
  have hcm : Measurable (Function.uncurry fun u u' : {j // ¬ j ∉ A} → ℝ =>
      ∑ ℓ, edist (u ℓ) (u' ℓ)) :=
    Finset.measurable_sum _ fun ℓ _ => measurable_edist.comp
      (((measurable_pi_apply ℓ).comp measurable_fst).prodMk
        ((measurable_pi_apply ℓ).comp measurable_snd))
  have hVeq : ∀ ω ℓ, |V ω ℓ| ≤ 1 := fun ω ℓ => by
    have := congrFun (cavityRatio_marginals_eq_removedSitesField (θ := θ) p A (0, fun _ => t₀) ω) ℓ
    simp only [hVdef]
    rw [this]
    exact abs_removedSitesField_le_one p θ A _ _ _ ℓ
  have hUb : ∀ ω ℓ, |U ω ℓ| ≤ 1 := fun ω ℓ =>
    abs_integral_tilted_dilutedEnergy_le_one p (θ := θ) (fun I => ω I) ℓ.1
  have hint : ∀ ℓ, Integrable (fun ω => |U ω ℓ - V ω ℓ|) P := fun ℓ =>
    Integrable.of_bound (continuous_abs.measurable.comp (((measurable_pi_apply ℓ).comp hUm).sub
      ((measurable_pi_apply ℓ).comp hVm))).aestronglyMeasurable 2 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_le.1 (hUb ω ℓ)
      have h2 := abs_le.1 (hVeq ω ℓ)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have key : ∀ b : ℝ, (∀ ℓ : {j // ¬ j ∉ A}, ∫ ω, |U ω ℓ - V ω ℓ| ∂P ≤ b) →
      transportCost (fun u u' : {j // ¬ j ∉ A} → ℝ => ∑ ℓ, edist (u ℓ) (u' ℓ)) (P.map U)
        (P.map V) ≤ ENNReal.ofReal (A.card * b) := by
    intro b hb
    refine (transportCost_le_lintegral (P := P) ⟨hUm.aemeasurable, rfl⟩ ⟨hVm.aemeasurable, rfl⟩
      hcm).trans ?_
    have hem : ∀ ℓ : {j // ¬ j ∉ A}, Measurable fun ω => edist (U ω ℓ) (V ω ℓ) := fun ℓ =>
      measurable_edist.comp (((measurable_pi_apply ℓ).comp hUm).prodMk
        ((measurable_pi_apply ℓ).comp hVm))
    rw [lintegral_finsetSum _ fun ℓ _ => hem ℓ]
    have : ∀ ℓ : {j // ¬ j ∉ A}, ∫⁻ ω, edist (U ω ℓ) (V ω ℓ) ∂P ≤ ENNReal.ofReal b := fun ℓ => by
      have h1 : ∫⁻ ω, edist (U ω ℓ) (V ω ℓ) ∂P = ENNReal.ofReal (∫ ω, |U ω ℓ - V ω ℓ| ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint ℓ) (ae_of_all _ fun ω => abs_nonneg _)]
        exact lintegral_congr fun ω => by rw [edist_dist, Real.dist_eq]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (hb ℓ)
    calc ∑ ℓ, ∫⁻ ω, edist (U ω ℓ) (V ω ℓ) ∂P ≤ ∑ _ℓ : {j // ¬ j ∉ A}, ENNReal.ofReal b :=
          Finset.sum_le_sum fun ℓ _ => this ℓ
      _ = ENNReal.ofReal (A.card * b) := by
          have hc : Fintype.card {j // ¬ j ∉ A} = A.card := by simp
          rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact key _ fun ℓ => hK hθm hSm hθ ν hU h610 A hkN hpN (ℓ := ℓ.1) (not_not.1 ℓ.2) lam hlam

end SpinGlasses
