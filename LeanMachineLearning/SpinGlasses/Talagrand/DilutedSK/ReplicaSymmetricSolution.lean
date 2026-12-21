/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricTheorem
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCavityTransport
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricUnary

/-!
# Theorem 6.4.1 (6.65): the replica-symmetric solution of the diluted model

Combining the conditional bound `exists_replicaSymmetricCost_le`, whose hypothesis `h646` is the
estimate of Proposition 6.4.6, with its proof `transportCost_removedSitesField_le_cavityOperator`,
the `ℓ¹` transport cost between the law of the magnetizations of any `k` sites of an `N`-site
system of rate `γ ≤ γ₀` and `μ_γ^{⊗k}`, `μ_γ` a fixed point of `T_γ` on `[-1, 1]`, is at most
`2^{1-n} k + k³ A(n) / N`. The clause parameters are assumed to have a law that is invariant under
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
open scoped ENNReal NNReal

namespace SpinGlasses

universe w₂

/-- **Theorem 6.4.1 (6.65).** Under (6.62) (here `16 γ₀ p E S e^{4S} ≤ 1`) and a law `ν.map θ` of
the clause parameters that is invariant under permutations of the slots of `θ`, for `A(0) = A₀`
large and `A(n + 1) = A₀ + 40 p³ (γ₀ + γ₀³) B A(n)`, `B = 4 E S e^{2S}`: every `N`-site system of
rate `γ ≤ γ₀`, set of `k` sites and fixed point `μ_γ` are at transport cost at most
`2^{1-n} k + k³ A(n) / N`, through `replicaSymmetricCost`. For `q = 0` (unary clauses, `p = 1`)
the cost vanishes (`replicaSymmetricCost_unary`: the magnetizations are exactly i.i.d.), and the
bound holds because its right-hand side is nonnegative; no `1 ≤ q` is needed. -/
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
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, le_rfl, ?_⟩
    intro T _ θ hθm Sθ hSm hθ ν _ _ _ _ A₀ hA₀ _ A hA0 hAsucc n N k γ _ _
    rw [replicaSymmetricCost_unary hθm ν]
    have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
    have hI : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
      integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
    have hγ : (0 : ℝ) ≤ γ₀ := γ₀.val_nonneg
    have hA₀0 : 0 ≤ A₀ := by norm_num at hA₀; linarith
    have hn := hA₀0.trans (le_of_succ_eq_add_mul (by positivity) hA₀0 hA0 hAsucc n)
    positivity
  obtain ⟨K, hK0, hK⟩ := exists_replicaSymmetricCost_le.{w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hperm hU h610
  exact hK hθm hSm hθ ν hU h610 (fun {ι} _ _ A lam γ hγ _ hA hq' d {μs} _ hμ =>
    transportCost_removedSitesField_le_cavityOperator q hθm hθ ν hperm A lam γ hγ hA hq' d μs hμ)

end SpinGlasses
