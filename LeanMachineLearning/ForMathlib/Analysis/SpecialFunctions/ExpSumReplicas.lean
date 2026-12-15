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
`n` replicas of `N` sites with values in a finite alphabet `S`, and weights `w a i τ` depending on
the replica `a`, the site `i` and the value `τ`,

`∑_{s : κ → ι → S} exp (∑ₐ ∑ᵢ w a i (s a i)) = ∏ᵢ ∏ₐ ∑_τ exp (w a i τ)`.

For `S = {±1}` and `w a i τ = (y a + h i) τ` the inner sum is `2 cosh (y a + h i)`
(`SpinGlasses.sum_exp_replicas_eq_prod`); for `q`-state (Potts) spins it is a sum of `q`
exponentials.
-/

@[expose] public section

namespace Real

/-- **Factorization of a sum over configurations** with a site-additive exponent:
`∑_{s : ι → S} exp (∑ᵢ w i (s i)) = ∏ᵢ ∑_τ exp (w i τ)`. -/
theorem sum_exp_sum_eq_prod_sum {ι S : Type*} [Fintype ι] [Fintype S] [DecidableEq ι]
    (w : ι → S → ℝ) :
    ∑ s : ι → S, Real.exp (∑ i, w i (s i)) = ∏ i, ∑ τ, Real.exp (w i τ) := by
  simp_rw [Real.exp_sum]
  have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset S))
    (fun i τ => Real.exp (w i τ))
  rw [Fintype.piFinset_univ] at this
  exact this.symm

/-- **Factorization of the replicated sum over a finite alphabet.** -/
theorem sum_exp_sum_sum_eq_prod_prod_sum {κ ι S : Type*} [Fintype κ] [Fintype ι] [Fintype S]
    [DecidableEq κ] [DecidableEq ι] (w : κ → ι → S → ℝ) :
    ∑ s : κ → ι → S, Real.exp (∑ a, ∑ i, w a i (s a i)) =
      ∏ i, ∏ a, ∑ τ, Real.exp (w a i τ) := by
  have e1 : ∀ s : κ → ι → S,
      Real.exp (∑ a, ∑ i, w a i (s a i)) = ∏ a, ∏ i, Real.exp (w a i (s a i)) := fun s => by
    simp only [Real.exp_sum]
  simp_rw [e1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset
    (ι → S))) (fun a σ => ∏ i, Real.exp (w a i (σ i)))]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← sum_exp_sum_eq_prod_sum (w a)]
  simp_rw [Real.exp_sum]

end Real
