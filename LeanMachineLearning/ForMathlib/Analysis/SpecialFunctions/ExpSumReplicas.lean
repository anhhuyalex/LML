/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sums over replicated configurations factorize

Krzakala--Zdeborová, Section 2.2.1, step (c) ("the sum of products is a product of sums"): for
`n` replicas of `N` sites with values in finite alphabets `S a i`, and weights `w a i τ` depending
on the replica `a`, the site `i` and the value `τ`,

`∑_s exp (∑ₐ ∑ᵢ w a i (s a i)) = ∏ᵢ ∏ₐ ∑_τ exp (w a i τ)`.

For `S = {±1}` and `w a i τ = (y a + h i) τ` the inner sum is `2 cosh (y a + h i)`
(`SpinGlasses.sum_exp_replicas_eq_prod`); for `q`-state (Potts) spins it is a sum of `q`
exponentials.
-/

@[expose] public section

namespace Real

/-- **Factorization of a sum over configurations** with a site-additive exponent:
`∑_{s : ∏ᵢ S i} exp (∑ᵢ w i (s i)) = ∏ᵢ ∑_τ exp (w i τ)`. The alphabet `S i` may depend on the
site. -/
theorem sum_exp_sum_eq_prod_sum {ι : Type*} {S : ι → Type*} [Fintype ι] [∀ i, Fintype (S i)]
    [DecidableEq ι] (w : ∀ i, S i → ℝ) :
    ∑ s : ∀ i, S i, Real.exp (∑ i, w i (s i)) = ∏ i, ∑ τ, Real.exp (w i τ) := by
  simp_rw [Real.exp_sum]
  exact (Fintype.prod_sum fun i τ => Real.exp (w i τ)).symm

/-- **Factorization of the replicated sum**, with a finite alphabet `S a i` for each replica `a` and
site `i`. -/
theorem sum_exp_sum_sum_eq_prod_prod_sum {κ ι : Type*} {S : κ → ι → Type*} [Fintype κ] [Fintype ι]
    [∀ a i, Fintype (S a i)] [DecidableEq κ] [DecidableEq ι] (w : ∀ a i, S a i → ℝ) :
    ∑ s : ∀ a i, S a i, Real.exp (∑ a, ∑ i, w a i (s a i)) =
      ∏ i, ∏ a, ∑ τ, Real.exp (w a i τ) := by
  rw [sum_exp_sum_eq_prod_sum (fun a (σ : ∀ i, S a i) => ∑ i, w a i (σ i)), Finset.prod_comm]
  exact Finset.prod_congr rfl fun a _ => sum_exp_sum_eq_prod_sum (w a)

end Real
