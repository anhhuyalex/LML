/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityGibbsAverage
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityTerms
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsAverageMeasurability
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ProductApproximation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiDiagonal

/-!
# Lemma 6.4.3: the magnetizations of the removed sites and the product-measure ratio

Removing a set `A` of sites, the magnetization `⟨σ_ℓ⟩`, `ℓ ∈ A`, is the ratio (6.77) over the system
on the sites outside `A`, with the weight `ℰ = exp E_cav` of the clauses meeting `A`. Talagrand's
Lemma 6.4.3 compares it with the same ratio under the product measure with the means of that system
(`u_ℓ` versus `v_ℓ`), by Proposition 6.2.7 applied to the terms `j` of `ℰ`, off the rare event `Ω`.

## Main declarations

* `SpinGlasses.integral_tilted_dilutedEnergy_eq_ratio_terms`: `⟨σ_ℓ⟩` as the ratio of
  Proposition 6.2.7 with the terms `j` of the clauses meeting `A`.
* `SpinGlasses.exists_integral_abs_ratio_terms_sub_diag_le`: Proposition 6.2.7 for these terms.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.3, (6.72)–(6.81).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₂

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- The spin of a site of `A` in a glued configuration is the glued spin. -/
theorem glue_apply_of_mem (A : Finset ι) (ρ : {j // j ∉ A} → ℤˣ) (ε : {j // ¬ j ∉ A} → ℤˣ)
    {i : ι} (hi : i ∈ A) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε) i =
      ε ⟨i, not_not.2 hi⟩ := by
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]

/-- **`⟨σ_ℓ⟩` as the ratio of Proposition 6.2.7 (6.72), (6.77), Ising spins.** For `ℓ ∈ A`, the
Gibbs average of `σ_ℓ` is the ratio of the averages, over the Gibbs measure of the system on the
sites outside `A` and the uniform spins of `A`, of `ε_ℓ ℰ` and `ℰ`, where `ℰ = exp ∑_j W_j` is the
sum over the terms `j = (I, a)` of the clauses meeting `A`, `W_j(ρ, ε) = θ (t I a)` of the glued
configuration. -/
theorem integral_tilted_dilutedEnergy_eq_ratio_terms (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A) :
    ∫ σ, (((σ ℓ : ℤˣ) : ℤ) : ℝ)
        ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ r t) =
      (∫ ρ, ∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) * exp (∑ j : (Σ I :
            {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
            θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
              (· ∉ A)).symm (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ))
        ∂(Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) /
      (∫ ρ, ∫ ε, exp (∑ j : (Σ I :
            {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
            θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
              (· ∉ A)).symm (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ))
        ∂(Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) := by
  have hθm : ∀ t, Measurable (θ t) := fun t => measurable_of_finite _
  have h := integral_tilted_dilutedEnergy_eq_cavity_div p hθm hθ
    (uniformOn (Set.univ : Set ℤˣ)) r t A (f := fun σ => (((σ ℓ : ℤˣ) : ℤ) : ℝ))
    (measurable_of_finite _) (C := 1) (fun σ => by
      rcases Int.units_eq_one_or (σ ℓ) with h | h <;> simp [h])
  rw [h]
  simp only [dilutedEnergy_cavity_eq_sum_terms, glue_apply_of_mem A _ _ hℓ]

/-- **Proposition 6.2.7 for the terms of the clauses meeting `A` (the core of Lemma 6.4.3).**
Fix the clauses that meet `A`, through counts `r` and parameters `t`, such that the sets
`I_j = I \ A` of their terms `j = (I, a)` are pairwise disjoint of size `p - 1` (off `Ω`). Then
for the random disorder of the system on the sites outside `A`, the ratio `⟨σ_ℓ⟩`-type average with
the weight `ℰ = exp ∑_j W_j` under the Gibbs measure and the same ratio under the product of copies
of the Gibbs measure read on the diagonal (the product measure with the means) differ in
expectation by at most `8 |R| (p-1)² K₀ / (N - k) ∑_j e^{2 S_j}`. -/
theorem exists_integral_abs_ratio_terms_sub_diag_le (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι) [Nonempty {j // j ∉ A}]
        {ℓ : ι} (hℓ : ℓ ∈ A) (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T),
        Pairwise (Function.onFun Disjoint fun j : (Σ I :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) =>
            j.1.1.1.subtype (· ∉ A)) →
        (∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
          (j.1.1.1.subtype (· ∉ A)).card = p - 1) →
        ∫ ω, |(∫ ρ, (∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) * exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
                (· ∉ A)).symm (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)))
            ∂(Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ ε, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
                (· ∉ A)).symm (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)))
            ∂(Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
          (∫ τ : {j // j ∉ A} → {j // j ∉ A} → ℤˣ,
            (∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) * exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
                (· ∉ A)).symm (fun k => τ k k, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)))
            ∂Measure.pi fun _ : {j // j ∉ A} =>
              (Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : {j // j ∉ A} → {j // j ∉ A} → ℤˣ,
            (∫ ε, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
                (· ∉ A)).symm (fun k => τ k k, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)))
            ∂Measure.pi fun _ : {j // j ∉ A} =>
              (Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
          ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          8 * Fintype.card (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A},
            Fin (r I.1)) *
            (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card {j // j ∉ A} *
            ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              exp (2 * Sθ (t j.1.1 j.2)) := by
  obtain ⟨K₀, hK₀⟩ := exists_integral_abs_gibbs_ratio_sub_diag_le.{u, u, 0, w₂, u} p γ₀
  refine ⟨K₀, fun {T} _ {θ} hθm {Sθ} hSm hθ ν _ hU h610 {ι} _ _ A _ {ℓ} hℓ lam hlam r t hJ hJc =>
    ?_⟩
  refine hK₀ (X := ℤˣ) (Y := {j // ¬ j ∉ A} → ℤˣ) hθm hSm hθ ν hU
    (uniformOn (Set.univ : Set ℤˣ))
    (Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) h610 lam hlam hJ hJc
    (W := fun j ρ ε => θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
      (· ∉ A)).symm (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
    (fun j => measurable_of_finite _) ?_ (S := fun j => Sθ (t j.1.1 j.2)) ?_
    (s := fun ε => (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ)) (measurable_of_finite _) ?_
  · intro j ρ ρ' ε hρ
    congr 1
    funext m
    simp only [Function.comp_apply]
    by_cases hm : j.1.1.1.orderEmbOfFin j.1.1.2 m ∈ A
    · rw [glue_apply_of_mem A ρ ε hm, glue_apply_of_mem A ρ' ε hm]
    · have := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => ℤˣ) (· ∉ A) ρ ε ⟨_, hm⟩
      have h' := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => ℤˣ) (· ∉ A) ρ' ε ⟨_, hm⟩
      simp only at this h'
      rw [this, h']
      exact hρ ⟨_, hm⟩ (Finset.mem_subtype.2 (Finset.orderEmbOfFin_mem _ _ m))
  · intro j ρ ε
    exact hθ _ _
  · intro ε
    rcases Int.units_eq_one_or (ε ⟨ℓ, not_not.2 hℓ⟩) with h | h <;> simp [h]

end SpinGlasses
