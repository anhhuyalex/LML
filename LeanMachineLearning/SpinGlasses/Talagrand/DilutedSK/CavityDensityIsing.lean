/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity

/-!
# Ising spins: the magnetization ratio is the cavity density integrated against `ε_ℓ`

For spins in `ℤˣ` with the uniform a priori law, `SpinGlasses.cavityRatio` (the magnetization
ratio (6.77) of the removed site `ℓ`) is the integral of `ε_ℓ` against the cavity density of
`SpinGlasses.cavityDensity` (`SpinGlasses.cavityRatio_eq_integral_mul_cavityDensity`), so the
distance of two magnetization ratios is at most the `L¹` distance of the cavity densities
(`SpinGlasses.abs_cavityRatio_sub_le_integral_abs_cavityDensity_sub`). Hence the Ising estimates of
Lemma 6.4.3 are corollaries of the estimates of
`DilutedSK/CavityDensityApproximation.lean` for general spins; the corollary for the full-disorder
estimate `exists_integral_abs_tilted_sub_cavityRatio_le` is in `docs/review_snippets/` (it is not
included here to avoid a duplicate of the proved statement).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- For Ising spins the magnetization ratio `cavityRatio` is the integral of `ε_ℓ` against the
cavity density. -/
theorem cavityRatio_eq_integral_mul_cavityDensity (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (μ : Measure ({j // j ∉ A} → ℤˣ)) [IsProbabilityMeasure μ] :
    cavityRatio p θ A hℓ r t μ = ∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) *
      cavityDensity p θ A (uniformOn (Set.univ : Set ℤˣ)) r t μ ε
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) :=
  integral_mul_exp_div_eq_integral_mul_cavityDensity (fun t => measurable_of_finite _) hθ A _ r t μ
    (measurable_of_finite _) (M := 1) fun ε => by
      rcases Int.units_eq_one_or (ε ⟨ℓ, not_not.2 hℓ⟩) with h | h <;> simp [h]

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
  have h1 := integrable_cavityDensity hθm hθ A (uniformOn (Set.univ : Set ℤˣ)) r t μ₁
  have h2 := integrable_cavityDensity hθm hθ A (uniformOn (Set.univ : Set ℤˣ)) r t μ₂
  have hs : ∀ ε : {j // ¬ j ∉ A} → ℤˣ,
      |(((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ)| ≤ 1 := fun ε => by
    rcases Int.units_eq_one_or (ε ⟨ℓ, not_not.2 hℓ⟩) with h | h <;> simp [h]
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

end SpinGlasses
