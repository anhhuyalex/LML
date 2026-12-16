/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring

/-!
# Quadratic forms of a symmetrized array and Gram sums

Over a commutative ring `R`, for an array `g : ι × ι → R` the symmetrization
`A_{ij} = σ (g_{ij} + g_{ji})` has the replicated quadratic form
`∑ₐ xᵃ ⬝ A xᵃ = 2 ∑_{ij} σ (∑ₐ xᵃᵢ xᵃⱼ) g_{ij}`, linear in `g`; and the sum of squares of its
coefficients is the sum of squared Gram entries, `∑_{ij} (∑ₐ xᵃᵢ xᵃⱼ)² = ∑_{a,b} (xᵃ ⬝ xᵇ)²`.

* `sum_dotProduct_mulVec_symmetrize`
* `sum_sq_sum_mul_eq_sum_dotProduct_sq`
-/

@[expose] public section

open Finset
open scoped Matrix

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]

/-- The replicated quadratic form of a symmetrized array is linear in the array. -/
theorem sum_dotProduct_mulVec_symmetrize (σ : R) (x : κ → ι → R) (g : ι × ι → R) :
    ∑ a, x a ⬝ᵥ ((Matrix.of fun i j => σ * (g (i, j) + g (j, i))) *ᵥ x a) =
      2 * ∑ p : ι × ι, (σ * ∑ a, x a p.1 * x a p.2) * g p := by
  have hT : ∀ a, ∑ i, ∑ j, x a i * (σ * g (j, i) * x a j) =
      ∑ i, ∑ j, x a i * (σ * g (i, j) * x a j) := fun a => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∀ a, x a ⬝ᵥ ((Matrix.of fun i j => σ * (g (i, j) + g (j, i))) *ᵥ x a) =
      2 * ∑ i, ∑ j, x a i * (σ * g (i, j) * x a j) := fun a => by
    have hsplit : ∀ i j, x a i * (σ * (g (i, j) + g (j, i)) * x a j) =
        x a i * (σ * g (i, j) * x a j) + x a i * (σ * g (j, i) * x a j) := fun i j => by ring
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, hsplit,
      Finset.sum_add_distrib]
    rw [hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h2, ← Finset.mul_sum]
  congr 1
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

/-- The sum of the squared coefficients of the replicated weight is the sum of the squared
replica overlaps: `∑_{ij} (∑ₐ xᵃᵢ xᵃⱼ)² = ∑_{a,b} (xᵃ ⬝ xᵇ)²`. -/
theorem sum_sq_sum_mul_eq_sum_dotProduct_sq (x : κ → ι → R) :
    ∑ p : ι × ι, (∑ a, x a p.1 * x a p.2) ^ 2 = ∑ a, ∑ b, (x a ⬝ᵥ x b) ^ 2 := by
  set F : ι → ι → κ → κ → R := fun i j a b => x a i * x a j * (x b i * x b j) with hF
  have hL : ∑ p : ι × ι, (∑ a, x a p.1 * x a p.2) ^ 2 = ∑ i, ∑ j, ∑ a, ∑ b, F i j a b := by
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum, hF]
  have hR : ∑ a, ∑ b, (x a ⬝ᵥ x b) ^ 2 = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := by
    simp only [sq, dotProduct, Finset.sum_mul_sum, hF]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR]
  calc ∑ i, ∑ j, ∑ a, ∑ b, F i j a b
      = ∑ i, ∑ a, ∑ j, ∑ b, F i j a b := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, F i j a b := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, F i j a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
