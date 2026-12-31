/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsLocalObservable
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PropertyC
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverageLipschitz
import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure

/-!
# The Gibbs average of a clause seen through the magnetizations (Talagrand (6.113))

For a clause `I` of `p` sites and a positive observable `g` of its `p` spins, the Gibbs average
`⟨g(σ_I)⟩` is compared with `⟨g⟩_Y = ∑_s ∏_ℓ (1 + Y_ℓ s_ℓ) / 2 · g(s)` (the average of `g` for
independent spins of means `Y_ℓ = ⟨σ_{I(ℓ)}⟩`), and `log ⟨g⟩_Y` with its mean for i.i.d. means. This
is the case `K = I`, `F(σ) = g(σ_I)` of the results on local observables (`GibbsLocalObservable`):
the average over the hypercube of a function of the spins of `I` only sees the means on `I`
(`sum_prod_one_add_mul_div_two_comp_injective`).
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {p : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

omit [MeasurableSpace T] in
/-- **The `p`-fold replica diagonal of a clause is the average for independent spins of the
magnetizations.** For independent replicas `τ k ~ G` of the Gibbs measure `G` and a clause with
spins `e ℓ`, `∫ g (τ (e ℓ) (e ℓ))_ℓ = ∑_s ∏_ℓ (1 + Y_{e ℓ} s_ℓ) / 2 · g(s)`, `Y_k = ⟨σ_k⟩`. -/
theorem integral_diag_clause_eq (θ : T → (Fin p → ℤˣ) → ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (e : Fin p ↪ ι)
    (g : (Fin p → ℤˣ) → ℝ) :
    ∫ τ : ι → ι → ℤˣ, g (fun ℓ => τ (e ℓ) (e ℓ)) ∂Measure.pi (fun _ : ι =>
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      ∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + (∫ σ, ((σ (e ℓ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((s ℓ : ℤ) : ℝ)) / 2) * g s := by
  rw [integral_diag_gibbs_eq_average θ ω fun ρ => g fun ℓ => ρ (e ℓ),
    sum_prod_one_add_mul_div_two_comp_injective _ e.injective]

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
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) (e : Fin p ↪ ι)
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
  have key := integral_abs_gibbs_sub_average_le h hθm hθ hN lam hlam (univ.map e)
    (F := fun ρ => g fun ℓ => ρ (e ℓ))
    (fun ρ ρ' hρ => congrArg g (funext fun ℓ => hρ _ (mem_map_of_mem e (mem_univ ℓ))))
    (fun _ => hg0 _) (fun _ => hgS _)
  simpa only [sum_prod_one_add_mul_div_two_comp_injective _ e.injective, card_map, card_univ,
    Fintype.card_fin, dilutedDisorder_def] using key

section Transport

/-- **`y ↦ log ⟨g⟩_y` is Lipschitz on the cube, so its mean is controlled by a transport cost.**
Let `g` be an observable of the `p` spins of the clause `e` with `e^{-S} ≤ g ≤ e^S`, and
`⟨g⟩_y = ∑_s ∏_ℓ (1 + y_ℓ s_ℓ) / 2 · g(s)`. For two probability measures `L`, `ρ` on `ι → ℝ`
concentrated on `[-1, 1]^ι`, with `ℓ¹` transport cost on the sites of `e` at most `c₀`,
`|∫ log ⟨g⟩_{m∘e} dL - ∫ log ⟨g⟩_{m∘e} dρ| ≤ 2 e^{2S} c₀` (Lemma 6.3.3). -/
theorem abs_integral_log_hypercube_sub_le_of_transportCost {p : ℕ} {ι : Type*} (e : Fin p ↪ ι)
    {g : (Fin p → ℤˣ) → ℝ} {S : ℝ} (hg0 : ∀ s, exp (-S) ≤ g s)
    (hgS : ∀ s, g s ≤ exp S) {L ρ : Measure (ι → ℝ)} [IsProbabilityMeasure L]
    [IsProbabilityMeasure ρ] (hL : ∀ᵐ m ∂L, ∀ i, |m i| ≤ 1) (hρ : ∀ᵐ m ∂ρ, ∀ i, |m i| ≤ 1)
    {c₀ : ℝ} (hc : transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ Finset.univ.map e,
        edist (z.1 i) (z.2 i)) L
      ρ ≤ ENNReal.ofReal c₀) (hc₀ : 0 ≤ c₀) :
    |∫ m, log (∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + m (e ℓ) * ((s ℓ : ℤ) : ℝ)) / 2) * g s) ∂L -
      ∫ m, log (∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + m (e ℓ) * ((s ℓ : ℤ) : ℝ)) / 2) * g s) ∂ρ| ≤
      2 * exp (2 * S) * c₀ := by
  refine (abs_integral_log_sub_le_of_transportCost (univ.map e) (C := 2 * exp S) (by fun_prop)
    (by positivity) (fun y hy => sum_prod_mul_mem_Icc (fun ℓ => hy (e ℓ)) hg0 hgS)
    (fun y y' hy hy' => ?_) hL hρ hc hc₀).trans_eq (by rw [two_mul S, exp_add]; ring)
  rw [sum_map]
  exact abs_sum_prod_mul_sub_le (fun ℓ => hy (e ℓ)) (fun ℓ => hy' (e ℓ)) (exp_pos S) fun s =>
    abs_le.2 ⟨by linarith [hg0 s, exp_pos S, exp_pos (-S)], hgS s⟩

end Transport

section Clause

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {ν : Measure T}

/-- **(6.113) for one clause and one observable.** Let `g` be an observable of the `p = q + 1`
spins of the clause `e` with `e^{-S} ≤ g ≤ e^S`, Property `C(N, γ₀, K₀, K₀)` hold, and the `ℓ¹`
transport cost between the law of the magnetizations on the sites of `e` and `μ^{⊗ι}` be at most
`c₀`. Then
`|E log ⟨g(σ_e)⟩ - ∫ log ⟨g⟩_y dμ^{⊗p}(y)| ≤ 2 p (p + 1) K₀ e^{2S} / N + 2 e^{2S} c₀`,
with `⟨g⟩_y = ∑_s ∏_ℓ (1 + y_ℓ s_ℓ) / 2 · g(s)`. -/
theorem abs_integral_log_clause_gibbs_sub_le [Nonempty ι] [IsProbabilityMeasure ν] {N : ℕ}
    {γ₀ K₀ : ℝ}
    (h : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ)) N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose q ≤ γ₀) (e : Fin (q + 1) ↪ ι)
    {g : (Fin (q + 1) → ℤˣ) → ℝ} {S : ℝ} (hg0 : ∀ s, exp (-S) ≤ g s) (hgS : ∀ s, g s ≤ exp S)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) {c₀ : ℝ}
    (hc : (transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ Finset.univ.map e,
        edist (z.1 i) (z.2 i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤ c₀) :
    |∫ ω, log (∫ ρ, g (fun ℓ => ρ (e ℓ)) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
      ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
        (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * g s) ∂Measure.pi (fun _ : Fin (q + 1) => μ)| ≤
      2 * (q + 1) * (q + 2) * K₀ * exp (2 * S) / N + 2 * exp (2 * S) * c₀ := by
  have key := abs_integral_log_gibbs_sub_le h hθm hθ hN lam hlam (univ.map e)
    (F := fun ρ => g fun ℓ => ρ (e ℓ))
    (fun ρ ρ' hρ => congrArg g (funext fun ℓ => hρ _ (mem_map_of_mem e (mem_univ ℓ))))
    (fun _ => hg0 _) (fun _ => hgS _) hμ hc
  have hmp := measurePreserving_pi_comp_injective μ e.injective
  have hΦm : Measurable fun y : Fin (q + 1) → ℝ => log (∑ s : Fin (q + 1) → ℤˣ,
      (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * g s) := by fun_prop
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hΦm.aestronglyMeasurable]
  simp only [sum_prod_one_add_mul_div_two_comp_injective _ e.injective, card_map, card_univ,
    Fintype.card_fin, dilutedDisorder_def] at key
  refine key.trans_eq ?_
  push_cast
  ring

end Clause

end SpinGlasses
