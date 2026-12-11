/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricRecursion

/-!
# Theorem 6.4.1, conditional on Proposition 6.4.6

The recursion (6.97) of `ReplicaSymmetricRecursion` and the model-free induction
`cost_le_of_poisson_recursion` give Talagrand's Theorem 6.4.1 in the form of transport costs: for
every system, every set of `k` sites and every fixed point `μ_γ` of `T_γ` on `[-1, 1]`, the `ℓ¹`
cost between the law of the magnetizations on the set and `μ_γ^{⊗k}` is at most
`2^{1-n} k + k³ A(n) / N`. The only unproved ingredient is the estimate of Proposition 6.4.6,
a hypothesis `h646`.

## Main declarations

* `SpinGlasses.exists_replicaSymmetricCost_le`: the bound for `replicaSymmetricCost`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 6.4.1, (6.65).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

universe w₂

/-- **Theorem 6.4.1 (6.65), conditional on Proposition 6.4.6.** Under (6.62) (here
`16 γ₀ p E S e^{4S} ≤ 1`), for `A(0) = A₀` large and `A(n + 1) = A₀ + 40 p³ (γ₀ + γ₀³) B A(n)`,
`B = 4 E S e^{2S}`: every `N`-site system of rate `γ ≤ γ₀`, set of `k` sites and fixed point `μ_γ`
are at transport cost at most `2^{1-n} k + k³ A(n) / N`, for all sets of at most `k` sites, through
`replicaSymmetricCost`. -/
theorem exists_replicaSymmetricCost_le (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      (∀ {ι : Type} [Fintype ι] [LinearOrder ι] (A : Finset ι) (lam γ : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ → γ ≤ γ₀ →
        A.card < Fintype.card ι → q + 1 < Fintype.card ι → ∀ (d : ℕ × (ℕ → T))
        {μs : Measure ℝ} [IsProbabilityMeasure μs], μs (Set.Icc (-1 : ℝ) 1) = 1 →
        transportCost (fun u u' : {j // ¬ j ∉ A} → ℝ => ∑ ℓ, edist (u ℓ) (u' ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
            (removedSitesBad (q + 1) A)) →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ A : ℕ → ℝ, A 0 = A₀ →
      (∀ n, A (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * A n) →
      ∀ (n N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
        replicaSymmetricCost θ ν γ N k ≤ 2 * (1 / 2) ^ n * k + k ^ 3 * A n / N := by
  obtain ⟨K, hK0, hK⟩ := exists_replicaSymmetricCost_recursion.{w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hU h610 h646 A₀ hA₀ hA₀' A hA0 hA n N k γ hγ hN
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have hint2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν := by
    refine hU.mono' (hSm.mul (Real.measurable_exp.comp
      (measurable_const.mul hSm))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 t) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hE2 : ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν :=
    integral_mono hint2 hU fun t => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  refine cost_le_of_poisson_recursion (p := q + 1) (by omega) (γ₀ := γ₀)
    (B := 4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) (A₀ := A₀) (by positivity) ?_
    (by push_cast; exact hA₀) hA0 hA
    (c := replicaSymmetricCost θ ν) (fun γ N k => replicaSymmetricCost_nonneg γ N k)
    (fun γ N k => replicaSymmetricCost_le hθm γ N k) ?_ n N k γ hγ hN
  · have h610' : 16 * (γ₀ : ℝ) * ((q : ℝ) + 1) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 := by
      simpa using h610
    push_cast
    have hγ₀ : (0 : ℝ) ≤ γ₀ := γ₀.2
    have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hE2 (by positivity : (0 : ℝ) ≤ 16 * γ₀ * ((q : ℝ) + 1))]
  · intro γ hγ N k hNk
    exact hK hθm hSm hθ ν hU h610 h646 A₀ hA₀ hA₀' γ hγ N k hNk

end SpinGlasses
