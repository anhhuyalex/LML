/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Perturbation of monomials

The elementary inequality (6.197) of Talagrand's Section 6.7 for monomials
in bounded elements of a seminormed commutative ring.
-/

@[expose] public section

open Finset

namespace Finset

variable {J R : Type*} [Fintype J] [SeminormedCommRing R]

/-- **The elementary inequality (6.197) for monomials**, in a seminormed commutative ring. If the
norms of `a j` and `b j` are at most `C`, then
`‖∏_j a_j^{μ_j} - ∏_j b_j^{μ_j}‖ ≤ C^{∑ μ - 1} ∑_j μ_j ‖a_j - b_j‖`. -/
theorem norm_prod_pow_sub_prod_pow_le {a b : J → R} {C : ℝ} (ha : ∀ j, ‖a j‖ ≤ C)
    (hb : ∀ j, ‖b j‖ ≤ C) (μ : J → ℕ) :
    ‖∏ j, a j ^ μ j - ∏ j, b j ^ μ j‖ ≤ C ^ (∑ j, μ j - 1) * ∑ j, (μ j : ℝ) * ‖a j - b j‖ := by
  have h := TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub
    (univ : Finset (Σ j, Fin (μ j))) (a := fun l => a l.1) (b := fun l => b l.1)
    (fun l _ => ha l.1) (fun l _ => hb l.1)
  simpa [Fintype.prod_sigma, Fintype.sum_sigma] using h

end Finset
