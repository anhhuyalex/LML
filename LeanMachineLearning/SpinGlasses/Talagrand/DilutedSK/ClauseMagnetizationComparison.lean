/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ProductApproximation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiCompInjective
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLipschitzOn
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverage
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio

/-!
# The Gibbs average of a clause seen through the magnetizations (Talagrand (6.113))

For a clause `I` of `p` sites and a positive observable `g` of its `p` spins, the Gibbs average
`⟨g(σ_I)⟩` is compared with `⟨g⟩_Y = ∑_s ∏_ℓ (1 + Y_ℓ s_ℓ) / 2 · g(s)` (the average of `g` for independent
spins of means `Y_ℓ = ⟨σ_{I(ℓ)}⟩`): first by the chain (6.44) of Proposition 6.2.7 (the spins of the
`p` sites are taken from `p` independent replicas, `DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le`),
then, for the law of the magnetizations `Y`, by Theorem 6.4.1 and a Lipschitz estimate for `log ⟨g⟩_y`
(Lemma 6.3.3).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {p : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- **The `p`-fold replica diagonal of a clause is the average for independent spins of the
magnetizations.** For independent replicas `τ k ~ G` of the Gibbs measure `G` and a clause with spins
`e ℓ`, `∫ g (τ (e ℓ) (e ℓ))_ℓ = ∑_s ∏_ℓ (1 + Y_{e ℓ} s_ℓ) / 2 · g(s)`, `Y_k = ⟨σ_k⟩`. -/
theorem integral_diag_clause_eq (θ : T → (Fin p → ℤˣ) → ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (e : Fin p ↪ ι)
    (g : (Fin p → ℤˣ) → ℝ) :
    ∫ τ : ι → ι → ℤˣ, g (fun ℓ => τ (e ℓ) (e ℓ)) ∂Measure.pi (fun _ : ι =>
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      ∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + (∫ σ, ((σ (e ℓ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((s ℓ : ℤ) : ℝ)) / 2) * g s := by
  classical
  set G := (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
    (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) with hG
  have hGp : IsProbabilityMeasure G := isProbabilityMeasure_tilted Integrable.of_finite
  set Y : ι → ℝ := fun k => ∫ σ, ((σ k : ℤ) : ℝ) ∂G with hY
  have hY1 : ∀ k, |Y k| ≤ 1 := fun k => abs_integral_tilted_dilutedEnergy_le_one p ω k
  have h1 := integral_diag_pi G (Φ := fun ρ : ι → ℤˣ => g (ρ ∘ e))
    (measurable_of_finite _).stronglyMeasurable
  simp only [Function.comp_def] at h1
  rw [h1]
  have h2 : ∀ k, G.map (fun σ : ι → ℤˣ => σ k) = spinLaw[Y k] := fun k =>
    map_tilted_dilutedEnergy_eq_spinLaw p ω k
  simp only [h2]
  have : ∀ k, IsProbabilityMeasure (spinLaw[Y k]) := fun k => isProbabilityMeasure_spinLaw (hY1 k)
  have hmp := measurePreserving_pi_comp_injective_of_ne (fun k => spinLaw[Y k]) e.injective
  have h3 : ∫ s, g s ∂Measure.pi (fun ℓ => spinLaw[Y (e ℓ)]) =
      ∫ ρ : ι → ℤˣ, g (fun ℓ => ρ (e ℓ)) ∂Measure.pi (fun k => spinLaw[Y k]) := by
    rw [← hmp.map_eq]
    exact integral_map (μ := Measure.pi fun k => spinLaw[Y k]) hmp.measurable.aemeasurable
      (measurable_of_finite g).aestronglyMeasurable
  rw [← h3, integral_pi_spinLaw (fun ℓ => hY1 (e ℓ))]

/-- **(6.113), first step: replacing the spins of a clause by spins of independent replicas.**
Let `g > 0` be an observable of the `p` spins of the clause `e`, with `e^{-S} ≤ g ≤ e^S`. Under
Property `C(N, γ₀, K₀, K₀)` (Theorem 6.2.2), for a system of `N` sites and rate `λ`,
`E |⟨g(σ_e)⟩ - ∑_s ∏_ℓ (1 + Y_ℓ s_ℓ) / 2 · g(s)| ≤ 2 p (p + 1) K₀ e^S / N`, where `Y_ℓ = ⟨σ_{e ℓ}⟩`.
This is the chain (6.44) of Proposition 6.2.7 for `f = 1`, `f' = g / e^S`. -/
theorem integral_abs_clause_gibbs_sub_diag_le [Nonempty ι] {θ : T → (Fin p → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} {γ₀ K₀ : ℝ}
    (h : DilutedPropertyC.{0, 0} p θ ν (uniformOn (Set.univ : Set ℤˣ)) N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) (hK₀ : 0 ≤ K₀) (e : Fin p ↪ ι)
    {g : (Fin p → ℤˣ) → ℝ} {S : ℝ} (hg0 : ∀ s, exp (-S) ≤ g s) (hgS : ∀ s, g s ≤ exp S) :
    ∫ ω, |(∫ ρ, g (fun ℓ => ρ (e ℓ)) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        ∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + (∫ σ, ((σ (e ℓ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((s ℓ : ℤ) : ℝ)) / 2) * g s|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * p * (p + 1) * K₀ * exp S / N := by
  have hM : 0 < exp S := exp_pos S
  have hg0' : ∀ s, 0 < g s := fun s => (exp_pos _).trans_le (hg0 s)
  set K : Finset ι := Finset.univ.map e with hKdef
  have hKc : K.card = p := by simp [hKdef]
  have hf'm : Measurable fun ρ : ι → ℤˣ => g (fun ℓ => ρ (e ℓ)) / exp S :=
    (measurable_of_finite _).div_const _
  have key := h.integral_abs_gibbs_ratio_sub_diag_le hθm hθ hN lam hlam (K := K)
    (f := fun _ => 1) (f' := fun ρ => g (fun ℓ => ρ (e ℓ)) / exp S) measurable_const hf'm
    (M := 1) (fun _ => le_rfl) (fun _ => zero_le_one) (fun ρ => by
      rw [abs_of_nonneg (div_nonneg (hg0' _).le hM.le), div_le_one hM]; exact hgS _)
    (fun _ _ _ => rfl) (fun ρ ρ' hρ => by
      simp only
      congr 2
      funext ℓ
      exact hρ _ (by simp [hKdef]))
    (Q := fun _ => 1) (fun _ _ => zero_le_one) (fun i hi ρ ρ' hρ => by
      refine ⟨?_, by simp⟩
      have h1 : 0 ≤ g (fun ℓ => ρ (e ℓ)) / exp S := div_nonneg (hg0' _).le hM.le
      have h2 : 0 ≤ g (fun ℓ => ρ' (e ℓ)) / exp S := div_nonneg (hg0' _).le hM.le
      have h3 : g (fun ℓ => ρ (e ℓ)) / exp S ≤ 1 := (div_le_one hM).2 (hgS _)
      have h4 : g (fun ℓ => ρ' (e ℓ)) / exp S ≤ 1 := (div_le_one hM).2 (hgS _)
      rw [abs_le]; constructor <;> simp <;> linarith)
  sorry

end SpinGlasses
