/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Powers of product averages as replica sums

Let `μ` be a weight on the configurations `ι → S` (a Gibbs measure on a finite space). For a family
of functions `f j : S → R` indexed by a finite set `J` and a choice `i : J → ι` of sites, the
product average `G i = ∑_σ μ σ ∏_j f j (σ (i j))`. Its `n`th power is an average over `n`
replicas `τ : Fin n → ι → S`, and the sum over all choices of sites factorizes over `j`:

`∑_i (G i)^n = ∑_τ (∏_ℓ μ (τ ℓ)) ∏_j ∑_{x ∈ ι} ∏_ℓ f j (τ ℓ x)`.

This is the replica computation `⟨∏_j f_j(σ_{i_j})⟩^n = ⟨∏_ℓ ∏_j f_j(σ^ℓ_{i_j})⟩` and
`N^{-p} ∑_{i⃗} ∏_j A_j = ∏_j (N^{-1} ∑_i A_j)` in the proof of Lemma 6.5.5 of Talagrand's book
(Franz-Leone bound).

## Main declarations

* `Finset.sum_pow_sum_mul_prod_eq`: the identity above.
* `Finset.sum_pow_sum_mul_eq`: the one-site version `(∑_σ μ σ f (σ x))^n = ∑_τ (∏_ℓ μ (τ ℓ))
  ∏_ℓ f (τ ℓ x)`.
-/

@[expose] public section

open Finset Fintype

namespace Finset

variable {ι S J R : Type*} [Fintype ι] [Fintype S] [Fintype J] [DecidableEq ι] [DecidableEq J]
  [CommSemiring R]

/-- The `n`th power of an average is an average over `n` replicas. -/
theorem sum_pow_sum_mul_eq {X : Type*} [Fintype X] (μ g : X → R) (n : ℕ) :
    (∑ σ, μ σ * g σ) ^ n = ∑ τ : Fin n → X, (∏ l, μ (τ l)) * ∏ l, g (τ l) := by
  rw [sum_pow', piFinset_univ]
  simp only [prod_mul_distrib]

/-- **Replica form of the sum over sites of powers of product averages.** -/
theorem sum_pow_sum_mul_prod_eq (μ : (ι → S) → R) (f : J → S → R) (n : ℕ) :
    ∑ i : J → ι, (∑ σ, μ σ * ∏ j, f j (σ (i j))) ^ n =
      ∑ τ : Fin n → ι → S, (∏ l, μ (τ l)) * ∏ j, ∑ x, ∏ l, f j (τ l x) := by
  simp_rw [sum_pow_sum_mul_eq]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [← mul_sum]
  congr 1
  simp_rw [prod_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset J))]
  rw [← piFinset_univ]
  exact sum_prod_piFinset univ (fun j k => ∏ l, f j (τ l k))

end Finset
