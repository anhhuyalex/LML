/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt

/-!
# Dot products of tensor products of vectors

The tensor product of vectors `σ k`, `k ∈ κ`, has the coordinates `∏ k, σ k (i k)`, for a choice
`i` of one index for every `k`. The dot product of two tensor products is the product of the dot
products. For a tensor power this is a power of the dot product, which is why the polynomials in
the overlap are covariances of linear forms.

## Main declarations

* `dotProduct_prod_prod`: `(⨂ₖ σ k) ⬝ᵥ (⨂ₖ τ k) = ∏ₖ σ k ⬝ᵥ τ k`.
* `dotProduct_prod_prod_eq_pow`: `σ^{⊗κ} ⬝ᵥ τ^{⊗κ} = (σ ⬝ᵥ τ) ^ |κ|`.
* `dotProduct_prod_mul_prod_mul`: the same for `(c σ)^{⊗κ}` and `(d τ)^{⊗κ}`.
* `dotProduct_prod_inv_sqrt_mul`: for real vectors and `c = d = n^{-1/2}`, the value is
  `(n⁻¹ σ ⬝ᵥ τ) ^ |κ|`.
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

/-- The dot product of the tensor powers of two multiples of vectors. -/
theorem dotProduct_prod_mul_prod_mul {ι : Type*} [Fintype ι] (c d : R) (σ τ : ι → R) :
    (fun i : κ → ι => ∏ k, c * σ (i k)) ⬝ᵥ (fun i => ∏ k, d * τ (i k)) =
      (c * d * (σ ⬝ᵥ τ)) ^ Fintype.card κ := by
  refine (dotProduct_prod_prod_eq_pow (c • σ) (d • τ)).trans ?_
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc]
  rw [mul_left_comm]

/-- The dot product of the tensor powers of `n^{-1/2} σ` and `n^{-1/2} τ` is a power of the
normalized dot product `n⁻¹ σ ⬝ᵥ τ`. For `n = |ι|` this is a power of the overlap. -/
theorem dotProduct_prod_inv_sqrt_mul {ι : Type*} [Fintype ι] {n : ℝ} (hn : 0 ≤ n) (σ τ : ι → ℝ) :
    (fun i : κ → ι => ∏ k, (√n)⁻¹ * σ (i k)) ⬝ᵥ (fun i => ∏ k, (√n)⁻¹ * τ (i k)) =
      (n⁻¹ * (σ ⬝ᵥ τ)) ^ Fintype.card κ := by
  rw [dotProduct_prod_mul_prod_mul, Real.inv_sqrt_mul_self hn]
