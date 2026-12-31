/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.IsingSpinDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousMarkLawCanonical
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PoissonCostRecursion

/-!
# Theorem 6.4.1: the replica-symmetric solution of the diluted model

The `ℓ¹` transport cost between the law of the magnetizations of any `k` sites of an `N`-site
system of rate `γ ≤ γ₀` and `μ_γ^{⊗k}`, `μ_γ` a fixed point of `T_γ` on `[-1, 1]`, is at most
`2^{1-n} k + k³ A(n) / N`. This is the bound of Theorem 6.6.8 for a general spin space
(`exists_continuousSpinCost_le_of_law`), read for the signs with the uniform law through the
identification of a mean with its density (`replicaSymmetricCost_le_continuousSpinCost`); the
constants are the same. The clause parameters are assumed to have a law that is invariant under
permutations of the slots of `θ`: this is the only place where the symmetry of the clause law is
used (Talagrand's "by symmetry" in the proof of Proposition 6.4.6; for a non-invariant law the
statement fails, as the removed site occupies an arbitrary slot of the sorted clause).

Under the condition (6.66) `40 p³ (γ₀ + γ₀³) B ≤ 1/2`, `B = 4 E S e^{2S}`, the sequence
`A(n + 1) = A₀ + 40 p³ (γ₀ + γ₀³) B A(n)` of `exists_replicaSymmetricCost_le_of_slot_invariant`
is bounded by `2 A₀`, and letting `n → ∞` the cost for `k` sites is at most `2 k³ A₀ / N` (the
book's (6.67)). The only hypothesis beyond the book's is the invariance of the law of the clause
parameters under permutations of the slots (`hperm`), used in Proposition 6.4.6.

## Main declarations

* `SpinGlasses.exists_replicaSymmetricCost_le_of_slot_invariant`: the bound for every `n`, (6.65).
* `SpinGlasses.exists_replicaSymmetricCost_le_div`: `replicaSymmetricCost ≤ K₁ k³ / N`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 6.4.1, (6.65).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal SpinDensity

namespace SpinGlasses

section Iteration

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

end Iteration

section Limit

universe w₂

/-- **Theorem 6.4.1 in the form `K k³ / N`.** Under (6.62) and (6.66)
(`40 p³ (γ₀ + γ₀³) · 4 E S e^{2S} ≤ 1/2`), and a law of the clause parameters invariant under
permutations of the slots (`hperm`), there is `K₁` with
`replicaSymmetricCost θ ν γ N k ≤ K₁ k³ / N` for all `γ ≤ γ₀`, `N ≥ p` and `k`. -/
theorem exists_replicaSymmetricCost_le_div (q : ℕ) (γ₀ : ℝ≥0) :
    ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ) →
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) ≤ 1 / 2 →
      ∃ K₁ : ℝ, ∀ (N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
        replicaSymmetricCost θ ν γ N k ≤ K₁ * (k : ℝ) ^ 3 / N := by
  obtain ⟨K, hK0, hK⟩ := exists_replicaSymmetricCost_le_of_slot_invariant.{w₂} q γ₀
  intro T _ θ hθm Sθ hSm hθ ν _ hperm hU h610 hsmall
  set E2 : ℝ := ∫ t, Real.exp (2 * Sθ t) ∂ν with hE2
  set A₀ : ℝ := max (4 * ((q : ℝ) + 1)) (2 * K * E2 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
    12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
    2 * (q + 1) * (γ₀ : ℝ)) with hA₀def
  have hA₀ : 4 * ((q : ℝ) + 1) ≤ A₀ := le_max_left _ _
  have hA₀' : 2 * K * E2 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
    12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
    2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ := le_max_right _ _
  set r : ℝ := 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
    (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) with hr
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have hr0 : 0 ≤ r := by
    have : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
      integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
    have hγ : (0 : ℝ) ≤ γ₀ := γ₀.val_nonneg
    positivity
  have hA₀0 : 0 ≤ A₀ := (by positivity : (0 : ℝ) ≤ 4 * ((q : ℝ) + 1)).trans hA₀
  let A : ℕ → ℝ := fun n => Nat.rec A₀ (fun _ a => A₀ + r * a) n
  refine ⟨2 * A₀, fun N k γ hγ hN => ?_⟩
  exact (le_two_mul_cube_mul_div_of_forall_le hA₀0 hr0 hsmall (A := A) rfl (fun _ => rfl) fun n =>
    hK hθm hSm hθ ν hperm hU h610 A₀ (by exact_mod_cast hA₀) hA₀' A rfl (fun _ => rfl) n N k γ hγ
      hN).trans_eq (by ring)

end Limit

end SpinGlasses
