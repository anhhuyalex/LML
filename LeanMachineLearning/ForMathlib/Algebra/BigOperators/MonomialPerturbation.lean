/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Perturbation of monomials

The elementary inequality (6.197) of Talagrand's Section 6.7 for monomials in bounded numbers.
-/

@[expose] public section

open Finset

namespace Finset

variable {J : Type*} [Fintype J]

/-- **Elementary inequality (6.197) for monomials.** For numbers `a j`, `b j` bounded by `C` in
absolute value and exponents `μ j`,
`|∏_j a_j^{μ_j} - ∏_j b_j^{μ_j}| ≤ C^{∑ μ - 1} ∑_j μ_j |a_j - b_j|`. -/
theorem abs_prod_pow_sub_prod_pow_le {a b : J → ℝ} {C : ℝ} (ha : ∀ j, |a j| ≤ C)
    (hb : ∀ j, |b j| ≤ C) (μ : J → ℕ) :
    |∏ j, a j ^ μ j - ∏ j, b j ^ μ j| ≤ C ^ (∑ j, μ j - 1) * ∑ j, (μ j : ℝ) * |a j - b j| := by
  have hprod : ∀ c : J → ℝ, ∏ j, c j ^ μ j = ∏ l : (Σ j, Fin (μ j)), c l.1 := fun c => by
    rw [Fintype.prod_sigma]
    simp [Finset.prod_const]
  have h := TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub
    (univ : Finset (Σ j, Fin (μ j))) (a := fun l => a l.1) (b := fun l => b l.1)
    (fun l _ => by simpa only [Real.norm_eq_abs] using ha l.1)
    (fun l _ => by simpa only [Real.norm_eq_abs] using hb l.1)
  simp only [Real.norm_eq_abs] at h
  rw [hprod a, hprod b]
  have hcard : (univ : Finset (Σ j, Fin (μ j))).card = ∑ j, μ j := by simp
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Fintype.sum_sigma]
  simp

end Finset
