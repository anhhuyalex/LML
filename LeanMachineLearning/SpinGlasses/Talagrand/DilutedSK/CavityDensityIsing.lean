/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units

/-!
# Ising spins: the magnetization ratio from the cavity density, and Lemma 6.4.3

For spins in `ℤˣ` with the uniform a priori law, `SpinGlasses.cavityRatio` (the magnetization
ratio (6.77) of the removed site `ℓ`) is the integral of `ε_ℓ` against the cavity density of
`SpinGlasses.cavityDensity` (`SpinGlasses.cavityRatio_eq_integral_mul_cavityDensity`), so the
distance of two magnetization ratios is at most the `L¹` distance of the cavity densities
(`SpinGlasses.abs_cavityRatio_sub_le_integral_abs_cavityDensity_sub`). Hence the Ising estimates of
Lemma 6.4.3 are corollaries of the estimates of `CavityDensityApproximation.lean` for general spins.
The file ends with this corollary for the full disorder: the expected distance between the
magnetization `⟨σ_ℓ⟩` of a removed site and the same ratio under the product of the marginals of
the Gibbs measure of the smaller system is bounded as in Lemma 6.4.3, by
`exists_integral_integral_abs_cavityDensity_sub_le`.

## Main declarations

* `SpinGlasses.cavityRatio_eq_integral_mul_cavityDensity`: the ratio as an integral of `ε_ℓ`.
* `SpinGlasses.exists_integral_abs_tilted_sub_cavityRatio_le`: Lemma 6.4.3 for the full disorder.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.3, (6.72)-(6.81).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

section CavityDensity

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- For Ising spins the magnetization ratio `cavityRatio` is the integral of `ε_ℓ` against the
cavity density. -/
theorem cavityRatio_eq_integral_mul_cavityDensity (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → ℤˣ)) [IsProbabilityMeasure μ] :
    cavityRatio p θ A hℓ r t μ = ∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) *
      cavityDensity p θ A (uniformOn (Set.univ : Set ℤˣ)) r t μ ε
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) := by
  have hθ' : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  exact integral_mul_exp_div_eq_integral_mul_cavityDensity (fun _ => measurable_of_finite _) hθ' A _
    r t μ (measurable_of_finite _) (M := 1) fun _ => Int.abs_units_cast_le_one _

/-- The magnetization ratios under two probability measures differ by at most the `L¹` distance of
the cavity densities. -/
theorem abs_cavityRatio_sub_le_integral_abs_cavityDensity_sub (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ₁ μ₂ : Measure ({j // j ∉ A} → ℤˣ)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    |cavityRatio p θ A hℓ r t μ₁ - cavityRatio p θ A hℓ r t μ₂| ≤
      ∫ ε, |cavityDensity p θ A (uniformOn (Set.univ : Set ℤˣ)) r t μ₁ ε -
        cavityDensity p θ A (uniformOn (Set.univ : Set ℤˣ)) r t μ₂ ε|
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) := by
  have hθm : ∀ t, Measurable (θ t) := fun t => measurable_of_finite _
  have hθ' := fun t x => le_of_abs_le (hθ t x)
  have h1 := integrable_cavityDensity hθm hθ' A (uniformOn (Set.univ : Set ℤˣ)) r t μ₁
  have h2 := integrable_cavityDensity hθm hθ' A (uniformOn (Set.univ : Set ℤˣ)) r t μ₂
  have hs : ∀ ε : {j // ¬ j ∉ A} → ℤˣ,
      |(((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ)| ≤ 1 := fun ε =>
    Int.abs_units_cast_le_one _
  rw [cavityRatio_eq_integral_mul_cavityDensity p hθ A hℓ r t μ₁,
    cavityRatio_eq_integral_mul_cavityDensity p hθ A hℓ r t μ₂, ← integral_sub]
  · refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (h1.sub h2).abs (ae_of_all _ fun ε => ?_))
    simp only
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hs ε)
  · exact h1.bdd_mul (measurable_of_finite _).aestronglyMeasurable (ae_of_all _ fun ε => by
      simpa using hs ε)
  · exact h2.bdd_mul (measurable_of_finite _).aestronglyMeasurable (ae_of_all _ fun ε => by
      simpa using hs ε)

end CavityDensity

section FullDisorder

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
          ∂dilutedDisorder ι p ν lam ≤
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
    have hGp := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ A
      (uniformOn (Set.univ : Set ℤˣ)) ω
    have hPp := isProbabilityMeasure_pi_map_eval ((Measure.pi fun _ : {j // j ∉ A} =>
      uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ
        (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2)))
    rw [integral_tilted_dilutedEnergy_eq_cavityRatio p hθ (fun I => (ω I).1) (fun I => (ω I).2)
      A hℓ]
    have hGp' : IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} =>
        uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ
          ((fun I => (ω I).1) ∘ restrictClause A) ((fun I => (ω I).2) ∘ restrictClause A))) := hGp
    exact abs_cavityRatio_sub_le_integral_abs_cavityDensity_sub p hθ A hℓ _ _ _ _

end FullDisorder

end SpinGlasses
