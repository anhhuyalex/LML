/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityApproximation
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityIsing
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity

/-!
# Lemma 6.4.3 for the full disorder (Ising spins)

The expected distance between the magnetization `⟨σ_ℓ⟩` of a removed site and the same ratio under
the product of the marginals of the Gibbs measure of the smaller system is bounded as in Lemma
6.4.3. For Ising spins this is a corollary of the general-spin estimate for the cavity density of
the removed spins (`exists_integral_integral_abs_cavityDensity_sub_le`): the magnetization ratio is
the integral of `ε_ℓ` against the cavity density, so the distance of two ratios is at most the `L¹`
distance of the densities (`abs_cavityRatio_sub_le_integral_abs_cavityDensity_sub`).

## Main declaration

* `SpinGlasses.exists_integral_abs_tilted_sub_cavityRatio_le`: Lemma 6.4.3 for the full disorder.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.3, (6.72)-(6.81).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₂

/-- **Lemma 6.4.3 (full disorder).** For `2 ≤ p < N`, a set `A` of `k < N` removed sites and
`ℓ ∈ A`, under (6.10) and with rate `γ = lam binom(N-1, p-1) ≤ γ₀`: the expected distance between
the magnetization `⟨σ_ℓ⟩` and the same ratio `v_ℓ` under the product of the marginals of the Gibbs
measure of the system on the other sites is at most
`K (kγ + (kγ)²) / (N - k) · E e^{2S} + 2 (k² (p-1) γ + k γ² + k² (p-1)² γ²) / (N - 1)`. -/
theorem exists_integral_abs_tilted_sub_cavityRatio_le (p : ℕ) (hp : 2 ≤ p) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι), A.card < Fintype.card ι →
        p < Fintype.card ι → ∀ {ℓ : ι} (hℓ : ℓ ∈ A) (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        ∫ ω, |(∫ σ, (((σ ℓ : ℤˣ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
              uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
            cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2)
              (Measure.pi fun k : {j // j ∉ A} =>
                ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
                  (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                    (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))|
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          K * ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_integral_abs_cavityDensity_sub_le.{u, 0, w₂} p hp γ₀
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hUi h610 ι _ _ A hkN hpN ℓ hℓ lam hlam
  have hK' := hK hθm hSm hθ ν hUi (uniformOn (Set.univ : Set ℤˣ)) h610 A hkN hpN lam hlam
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ?_
    (ae_of_all _ fun ω => ?_)) hK'
  · exact integrable_integral_abs_cavityDensity_sub hθm hθ A (uniformOn (Set.univ : Set ℤˣ)) _
  · simp only
    have hθm' : ∀ t, Measurable (θ t) := fun t => measurable_of_finite _
    have hGp : IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} =>
        uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ
          (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) :=
      isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p hθm' _ _).aemeasurable
        (C := ∑ I, ∑ k ∈ range (ω (restrictClause A I)).1, Sθ ((ω (restrictClause A I)).2 k))
        (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))
    have hPp : IsProbabilityMeasure (Measure.pi fun k : {j // j ∉ A} =>
        ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) := by
      have : ∀ k, IsProbabilityMeasure (((Measure.pi fun _ : {j // j ∉ A} =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ
            (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))).map
              (fun σ : {j // j ∉ A} → ℤˣ => σ k)) :=
        fun k => (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2
          inferInstance
      infer_instance
    rw [integral_tilted_dilutedEnergy_eq_cavityRatio p hθ (fun I => (ω I).1) (fun I => (ω I).2)
      A hℓ]
    have hGp' : IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} =>
        uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ
          ((fun I => (ω I).1) ∘ restrictClause A) ((fun I => (ω I).2) ∘ restrictClause A))) := hGp
    exact abs_cavityRatio_sub_le_integral_abs_cavityDensity_sub p hθ A hℓ _ _ _ _

end SpinGlasses
