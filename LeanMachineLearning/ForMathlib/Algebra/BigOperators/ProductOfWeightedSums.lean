/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# A product of weighted averages as a weighted average over configurations

For finite `J`, `S`, weights `r j : S → ℝ` and values `g j : S → ℝ`,
`∏_j ∑_s r_j(s) g_j(s) = ∑_{s : J → S} (∏_j r_j(s_j)) ∏_j g_j(s_j)`.
This is `Finset.prod_univ_sum` for the product weights `s ↦ ∏_j r_j(s_j)` on the configurations
`J → S`; it expresses the average `⟨∏_j f_j⟩_X` of a product of independent factors.
-/

@[expose] public section

open Finset

namespace Finset

variable {J S R : Type*} [Fintype J] [DecidableEq J] [Fintype S] [CommSemiring R]

/-- **A product of weighted sums is a weighted sum over configurations.** -/
theorem prod_sum_mul_eq_sum_prod_mul_prod (r g : J → S → R) :
    ∏ j, ∑ s, r j s * g j s = ∑ s : J → S, (∏ j, r j (s j)) * ∏ j, g j (s j) := by
  rw [prod_univ_sum, ← Fintype.piFinset_univ]
  exact sum_congr rfl fun s _ => by rw [prod_mul_distrib]

/-- The product weights `s ↦ ∏_j r_j(s_j)` of normalized weights are normalized. -/
theorem sum_prod_weights_eq_one (r : J → S → R) (hr : ∀ j, ∑ s, r j s = 1) :
    ∑ s : J → S, ∏ j, r j (s j) = 1 := by
  have := prod_sum_mul_eq_sum_prod_mul_prod r (fun _ _ => (1 : R))
  simpa [hr] using this.symm

end Finset
