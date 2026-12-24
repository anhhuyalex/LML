/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.IsingSpinDensity

/-!
# Theorem 6.4.1 (6.65): the replica-symmetric solution of the diluted model

The `ℓ¹` transport cost between the law of the magnetizations of any `k` sites of an `N`-site
system of rate `γ ≤ γ₀` and `μ_γ^{⊗k}`, `μ_γ` a fixed point of `T_γ` on `[-1, 1]`, is at most
`2^{1-n} k + k³ A(n) / N`. This is the bound of Theorem 6.6.8 for a general spin space
(`exists_continuousSpinCost_le_of_law`), read for the signs with the uniform law through the
identification of a mean with its density (`replicaSymmetricCost_le_continuousSpinCost`); the
constants are the same. The clause parameters are assumed to have a law that is invariant under
permutations of the slots of `θ`: this is the only place where the symmetry of the clause law is
used (Talagrand's "by symmetry" in the proof of Proposition 6.4.6; for a non-invariant law the
statement fails, as the removed site occupies an arbitrary slot of the sorted clause).

## Main declaration

* `SpinGlasses.exists_replicaSymmetricCost_le_of_slot_invariant`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 6.4.1, (6.65).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal SpinDensity

namespace SpinGlasses

universe w₂

/-- **Theorem 6.4.1 (6.65).** Under (6.62) (here `16 γ₀ p E S e^{4S} ≤ 1`) and a law `ν.map θ` of
the clause parameters that is invariant under permutations of the slots of `θ`, for `A(0) = A₀`
large and `A(n + 1) = A₀ + 40 p³ (γ₀ + γ₀³) B A(n)`, `B = 4 E S e^{2S}`: every `N`-site system of
rate `γ ≤ γ₀`, set of `k` sites and fixed point `μ_γ` are at transport cost at most
`2^{1-n} k + k³ A(n) / N`, through `replicaSymmetricCost`. For `q = 0` (unary clauses, `p = 1`)
the cost vanishes (`replicaSymmetricCost_unary`: the magnetizations are exactly i.i.d.); no
`1 ≤ q` is needed. -/
theorem exists_replicaSymmetricCost_le_of_slot_invariant (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ) →
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ A : ℕ → ℝ, A 0 = A₀ →
      (∀ n, A (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * A n) →
      ∀ (n N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
        replicaSymmetricCost θ ν γ N k ≤ 2 * (1 / 2) ^ n * k + k ^ 3 * A n / N := by
  obtain ⟨K, hK0, hK⟩ := exists_continuousSpinCost_le_of_law.{0, w₂} q γ₀
  exact ⟨K, hK0, fun hθm _ hSm hθ ν _ hperm hU h610 A₀ hA₀ hA₀' A hA0 hA n N k γ hγ hN =>
    (replicaSymmetricCost_le_continuousSpinCost hθm hθ ν γ N k).trans
      (hK (fun _ => continuous_of_discreteTopology) hθm hSm hθ ν hperm hU _ h610 A₀ hA₀ hA₀' A hA0
        hA n N k γ hγ hN)⟩

end SpinGlasses
