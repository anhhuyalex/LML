/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Contractions with the covariance of a Wishart matrix

The fluctuations of a sample covariance with population matrix `K` have the covariance
`K_ax K_by + K_ay K_bx` between the entries `(a, b)` and `(x, y)`. Writing `W_ab` for the matrix
`(x, y) ↦ K_ax K_by + K_ay K_bx` and `E_ab` for the matrix units, these are the contractions of
`E_ab ⊗ W_ab` over `a, b` that occur when a smooth function of such a matrix is expanded to
second order (Wick's theorem).

## Main results

* `Matrix.sum_sum_mul_single_mul_apply_mul_wishart_apply`: the product of an entry of
  `L E_ab N` and an entry of `P W_ab Q`.
* `Matrix.sum_sum_mul_single_mul_wishart_mul`, `Matrix.sum_sum_mul_wishart_mul_single_mul`: the
  matrix products in both orders.
* `Matrix.sum_sum_trace_wishart_mul_smul_mul_single_mul`: the contraction with a trace.
-/

public section

namespace Matrix

variable {R B l m n o : Type*} [CommSemiring R] [Fintype B]

private lemma mul_wishart_mul_apply (k : Matrix B B R) (hk : kᵀ = k) (P : Matrix l B R)
    (Q : Matrix B o R) (a b : B) (i : l) (j : o) :
    (P * of (fun x y => k a x * k b y + k a y * k b x) * Q) i j
      = (P * k) i a * (k * Q) b j + (P * k) i b * (k * Q) a j := by
  have h : of (fun x y => k a x * k b y + k a y * k b x)
      = vecMulVec (fun x => k x a) (k b) + vecMulVec (fun x => k x b) (k a) := by
    ext x y
    have hs : ∀ u v, k u v = k v u := fun u v => by
      rw [← transpose_apply k, hk]
    simp only [of_apply, Matrix.add_apply, vecMulVec_apply]
    rw [hs x a, hs x b]
    ring
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, mul_vecMulVec, mul_vecMulVec,
    vecMulVec_mul, vecMulVec_mul, vecMulVec_apply, vecMulVec_apply]
  rfl

variable [DecidableEq B]

private lemma mul_single_one_mul_apply (L : Matrix m B R) (N : Matrix B n R) (a b : B) (i : m)
    (j : n) : (L * single a b (1 : R) * N) i j = L i a * N b j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp
  · exact fun x _ hx => by rw [mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]
  · simp

/-- The product of an entry of `L E_ab N` and an entry of `P W_ab Q`, summed over `a, b`. -/
theorem sum_sum_mul_single_mul_apply_mul_wishart_apply (k : Matrix B B R) (hk : kᵀ = k)
    (L : Matrix m B R) (N : Matrix B n R) (P : Matrix l B R) (Q : Matrix B o R) (i : m) (j : n)
    (i' : l) (j' : o) :
    ∑ a, ∑ b, (L * single a b (1 : R) * N) i j
        * (P * of (fun x y => k a x * k b y + k a y * k b x) * Q) i' j'
      = (L * k * Pᵀ) i i' * (Nᵀ * k * Q) j j' + (L * k * Q) i j' * (P * k * N) i' j := by
  have h1 : ∀ a, (P * k) i' a = (k * Pᵀ) a i' := fun a => by
    rw [← transpose_apply (P * k), transpose_mul, hk]
  rw [Matrix.mul_assoc L k Pᵀ, Matrix.mul_assoc L k Q, Matrix.mul_assoc Nᵀ k Q]
  simp only [mul_single_one_mul_apply, mul_wishart_mul_apply k hk, h1, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Matrix.mul_apply (M := L), Matrix.mul_apply (M := Nᵀ), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [transpose_apply]; ring
  · rw [Matrix.mul_apply (M := L), Matrix.mul_apply (M := P * k), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [h1]; ring

/-- `∑ L E_ab N W_ab Q = L K Nᵀ K Q + tr (N K) L K Q`. -/
theorem sum_sum_mul_single_mul_wishart_mul (k : Matrix B B R) (hk : kᵀ = k) (L : Matrix m B R)
    (N : Matrix B B R) (Q : Matrix B o R) :
    ∑ a, ∑ b, L * single a b (1 : R) * N * of (fun x y => k a x * k b y + k a y * k b x) * Q
      = L * k * Nᵀ * k * Q + (N * k).trace • (L * k * Q) := by
  ext i j
  have h : ∀ a b, (L * single a b (1 : R) * N
      * of (fun x y => k a x * k b y + k a y * k b x) * Q) i j
      = ∑ z, (L * single a b (1 : R) * (1 : Matrix B B R)) i z
        * (N * of (fun x y => k a x * k b y + k a y * k b x) * Q) z j := fun a b => by
    rw [Matrix.mul_one, Matrix.mul_assoc (L * single a b 1 * N),
      Matrix.mul_assoc (L * single a b 1), Matrix.mul_apply]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.sum_apply, h]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  simp only [sum_sum_mul_single_mul_apply_mul_wishart_apply k hk, transpose_one,
    Finset.sum_add_distrib, Matrix.add_apply]
  simp only [Matrix.one_mul]
  congr 1
  · rw [Matrix.mul_assoc (L * k * Nᵀ), Matrix.mul_apply]
  · simp only [Matrix.mul_one, Matrix.smul_apply, trace, diag_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- `∑ L W_ab N E_ab Q = L K Nᵀ K Q + tr (N K) L K Q`. -/
theorem sum_sum_mul_wishart_mul_single_mul (k : Matrix B B R) (hk : kᵀ = k) (L : Matrix m B R)
    (N : Matrix B B R) (Q : Matrix B o R) :
    ∑ a, ∑ b, L * of (fun x y => k a x * k b y + k a y * k b x) * N * single a b (1 : R) * Q
      = L * k * Nᵀ * k * Q + (N * k).trace • (L * k * Q) := by
  ext i j
  have h : ∀ a b, (L * of (fun x y => k a x * k b y + k a y * k b x) * N * single a b (1 : R)
      * Q) i j
      = ∑ z, ((1 : Matrix B B R) * single a b (1 : R) * Q) z j
        * (L * of (fun x y => k a x * k b y + k a y * k b x) * N) i z := fun a b => by
    rw [Matrix.one_mul, Matrix.mul_assoc (L * _ * N), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  simp only [Matrix.sum_apply, h]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  simp only [sum_sum_mul_single_mul_apply_mul_wishart_apply k hk, Finset.sum_add_distrib,
    Matrix.add_apply]
  simp only [Matrix.one_mul]
  have h1 : ∀ z, (k * Lᵀ) z i = (L * k) i z := fun z => by
    rw [← transpose_apply (k * Lᵀ), transpose_mul, hk, transpose_transpose]
  have h2 : ∀ z, (Qᵀ * k * N) j z = (Nᵀ * k * Q) z j := fun z => by
    rw [← transpose_apply (Qᵀ * k * N), transpose_mul, transpose_mul, hk, transpose_transpose,
      Matrix.mul_assoc]
  congr 1
  · rw [show L * k * Nᵀ * k * Q = L * k * (Nᵀ * k * Q) by simp only [Matrix.mul_assoc],
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [h1, h2]
  · rw [trace_mul_comm, Matrix.smul_apply, trace, smul_eq_mul, Finset.sum_mul]
    rfl

/-- `∑ (L E_ab N) tr (W_ab M) = 2 L K M K N` for symmetric `M`. -/
theorem sum_sum_trace_wishart_mul_smul_mul_single_mul (k : Matrix B B R) (hk : kᵀ = k)
    (L : Matrix m B R) (N : Matrix B n R) (M : Matrix B B R) (hM : Mᵀ = M) :
    ∑ a, ∑ b, (of (fun x y => k a x * k b y + k a y * k b x) * M).trace
        • (L * single a b (1 : R) * N)
      = 2 • (L * k * M * k * N) := by
  ext i j
  have h : ∀ a b, (of (fun x y => k a x * k b y + k a y * k b x) * M).trace
      * (L * single a b (1 : R) * N) i j
      = ∑ z, (L * single a b (1 : R) * N) i j
        * ((1 : Matrix B B R) * of (fun x y => k a x * k b y + k a y * k b x) * M) z z :=
    fun a b => by
      rw [Matrix.one_mul, trace, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  simp only [sum_sum_mul_single_mul_apply_mul_wishart_apply k hk, Finset.sum_add_distrib]
  simp only [Matrix.one_mul, transpose_one, Matrix.mul_one]
  have h1 : ∑ z, (L * k) i z * (Nᵀ * k * M) j z = (L * k * M * k * N) i j := by
    have hs : ∀ z, (Nᵀ * k * M) j z = (M * k * N) z j := fun z => by
      rw [← transpose_apply (M * k * N), transpose_mul, transpose_mul, hk, hM, Matrix.mul_assoc]
    rw [show L * k * M * k * N = L * k * (M * k * N) by simp only [Matrix.mul_assoc],
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [hs]
  have h2 : ∑ z, (L * k * M) i z * (k * N) z j = (L * k * M * k * N) i j := by
    rw [show L * k * M * k * N = L * k * M * (k * N) by simp only [Matrix.mul_assoc],
      Matrix.mul_apply]
  rw [h1, h2, two_nsmul]

end Matrix
