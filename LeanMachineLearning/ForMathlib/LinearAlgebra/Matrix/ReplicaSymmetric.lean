/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.LinearCombination

/-!
# Replica symmetric matrices

The inverse and determinant of a rank one perturbation of a scalar matrix, and of the replica
symmetric matrix bordered by one row and column, which is the covariance in the replica
computation: `[[ρ, m 1ᵀ], [m 1, (r - q) I + q J]]` with `J` the all-ones matrix, over any finite
nonempty set of replicas.

## Main results

* `Matrix.smul_one_add_vecMulVec_mul_eq_one`, `Matrix.det_smul_one_add_vecMulVec`: the
  Sherman–Morrison formula and the determinant lemma for `a I + u wᵀ`.
* `Matrix.inv_fromBlocks_replicaSymmetric`: the inverse of the bordered matrix.
* `Matrix.det_fromBlocks_replicaSymmetric`: its determinant.

## References

* B. Loureiro, lecture notes on the statistical physics of supervised learning, Exercise 2.
-/

@[expose] public section

open Finset

namespace Matrix

variable {n ι K : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Field K]

/-- **Sherman–Morrison**: the inverse of `a I + u wᵀ`. -/
theorem smul_one_add_vecMulVec_mul_eq_one {a : K} (u w : n → K) (ha : a ≠ 0)
    (h : a + w ⬝ᵥ u ≠ 0) :
    (a • 1 + vecMulVec u w) * (a⁻¹ • (1 - (a + w ⬝ᵥ u)⁻¹ • vecMulVec u w)) = 1 := by
  have hsq : vecMulVec u w * vecMulVec u w = (w ⬝ᵥ u) • vecMulVec u w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have h0 : a⁻¹ * (1 - (a + w ⬝ᵥ u)⁻¹ * a - (a + w ⬝ᵥ u)⁻¹ * w ⬝ᵥ u) = 0 := by
    field_simp
    ring
  calc (a • 1 + vecMulVec u w) * (a⁻¹ • (1 - (a + w ⬝ᵥ u)⁻¹ • vecMulVec u w))
      = 1 + (a⁻¹ * (1 - (a + w ⬝ᵥ u)⁻¹ * a - (a + w ⬝ᵥ u)⁻¹ * w ⬝ᵥ u)) •
          vecMulVec u w := by
        simp only [mul_smul_comm, add_mul, mul_sub, smul_mul_assoc, Matrix.one_mul,
          Matrix.mul_one, hsq]
        match_scalars <;> field_simp
        ring
    _ = 1 := by rw [h0, zero_smul, add_zero]

/-- **The matrix determinant lemma** for `a I + u wᵀ`. -/
theorem det_smul_one_add_vecMulVec [Nonempty n] {a : K} (u w : n → K) (ha : a ≠ 0) :
    (a • 1 + vecMulVec u w).det = a ^ (Fintype.card n - 1) * (a + w ⬝ᵥ u) := by
  have h : a • 1 + vecMulVec u w =
      a • (1 + replicateCol Unit (a⁻¹ • u) * replicateRow Unit w) := by
    rw [← vecMulVec_eq, smul_add, smul_vecMulVec, smul_inv_smul₀ ha]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card n = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [h, det_smul, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, hk,
    Nat.add_sub_cancel, pow_succ, mul_assoc, mul_add, mul_one, mul_inv_cancel_left₀ ha]

/-- **The inverse of the bordered replica symmetric matrix** (Loureiro, equations (4.35)–(4.36)),
with `Δ = ρ (r + (s - 1) q) - s m²` and `s` the number of replicas. -/
theorem inv_fromBlocks_replicaSymmetric {ρ m r q Δ : K}
    (hΔ : Δ = ρ * (r + (Fintype.card ι - 1) * q) - Fintype.card ι * m ^ 2)
    (hrq : r - q ≠ 0) (h0 : Δ ≠ 0) :
    (fromBlocks (of fun _ _ : Unit => ρ) (of fun _ (_ : ι) => m) (of fun (_ : ι) _ => m)
        ((r - q) • 1 + of fun _ _ => q))⁻¹ =
      fromBlocks (of fun _ _ => (r + (Fintype.card ι - 1) * q) / Δ) (of fun _ _ => -m / Δ)
        (of fun _ _ => -m / Δ)
        ((r - q)⁻¹ • 1 + of fun _ _ => (m ^ 2 - ρ * q) / ((r - q) * Δ)) := by
  refine inv_eq_right_inv ?_
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> ext i j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, of_apply,
      Matrix.one_apply, smul_eq_mul, card_singleton, one_smul,
      Matrix.zero_apply, univ_unique, sum_const, card_univ, nsmul_eq_mul,
      add_mul, mul_add, sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  · field_simp
    linear_combination (-1 : K) * hΔ
  · field_simp
    linear_combination m * hΔ
  · field_simp
    ring
  · split_ifs <;> field_simp <;> linear_combination q * hΔ

/-- **The determinant of the bordered replica symmetric matrix** (Loureiro, equation (4.37)). -/
theorem det_fromBlocks_replicaSymmetric [Nonempty ι] {ρ m r q : K} (hρ : ρ ≠ 0)
    (hrq : r - q ≠ 0) :
    (fromBlocks (of fun _ _ : Unit => ρ) (of fun _ (_ : ι) => m) (of fun (_ : ι) _ => m)
        ((r - q) • 1 + of fun _ _ => q)).det =
      (r - q) ^ (Fintype.card ι - 1) *
        (ρ * (r + (Fintype.card ι - 1) * q) - Fintype.card ι * m ^ 2) := by
  let A : Matrix Unit Unit K := of fun _ _ => ρ
  have hA : A * (of fun _ _ => ρ⁻¹) = 1 := by
    ext
    simp [A, Matrix.mul_apply, mul_inv_cancel₀ hρ]
  let _ : Invertible A := invertibleOfRightInverse _ _ hA
  have hinv : ⅟A = of fun _ _ => ρ⁻¹ := invOf_eq_right_inv hA
  have hS : (r - q) • 1 + (of fun _ _ => q) - (of fun (_ : ι) (_ : Unit) => m) * ⅟A *
        (of fun _ (_ : ι) => m) =
      (r - q) • 1 + vecMulVec (fun _ => q - m ^ 2 / ρ) fun _ => 1 := by
    rw [hinv]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, of_apply, vecMulVec_apply,
      univ_unique, sum_singleton, mul_one]
    ring
  rw [det_fromBlocks₁₁, hS, det_smul_one_add_vecMulVec _ _ hrq, det_unique]
  simp only [of_apply, dotProduct, one_mul, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

end Matrix
