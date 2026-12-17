/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul

/-!
# Dot products of tensor products of vectors

The tensor product of vectors `σ k`, `k ∈ κ`, has the coordinates `∏ k, σ k (i k)`, for a choice
`i` of one index for every `k`. The dot product of two tensor products is the product of the dot
products. For a tensor power this is a power of the dot product, which is why the polynomials in
the overlap are covariances of linear forms.

## Main declarations

* `dotProduct_prod_prod`: `(⨂ₖ σ k) ⬝ᵥ (⨂ₖ τ k) = ∏ₖ σ k ⬝ᵥ τ k`.
* `dotProduct_prod_prod_eq_pow`: `σ^{⊗κ} ⬝ᵥ τ^{⊗κ} = (σ ⬝ᵥ τ) ^ |κ|`.
-/

@[expose] public section

open scoped Matrix

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommSemiring R]

/-- The dot product of two tensor products of vectors is the product of the dot products. -/
theorem dotProduct_prod_prod {ι : κ → Type*} [∀ k, Fintype (ι k)] (σ τ : ∀ k, ι k → R) :
    (fun i : ∀ k, ι k => ∏ k, σ k (i k)) ⬝ᵥ (fun i => ∏ k, τ k (i k)) = ∏ k, σ k ⬝ᵥ τ k := by
  simp only [dotProduct, ← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- The dot product of the tensor powers of two vectors is a power of their dot product. -/
theorem dotProduct_prod_prod_eq_pow {ι : Type*} [Fintype ι] (σ τ : ι → R) :
    (fun i : κ → ι => ∏ k, σ (i k)) ⬝ᵥ (fun i => ∏ k, τ (i k)) = (σ ⬝ᵥ τ) ^ Fintype.card κ := by
  rw [dotProduct_prod_prod fun _ => σ, Finset.prod_const, Finset.card_univ]
