/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Entries of a sandwiched matrix `M Γ Mᵀ`

The entries of `M Γ Mᵀ` are the bilinear forms `Γ` evaluated on the rows of `M`. This is the
row-wise form of the covariance propagation rule `Cov (M x) = M Cov (x) Mᵀ`. For a Gram matrix
`B = K Kᵀ`, Cauchy–Schwarz bounds the squared Frobenius norm by the squared trace. The same
argument bounds scaled cross-Gram matrices (`sum_sq_const_mul_sum_mul_le`) and bilinear forms by
the Frobenius norm of their matrix (`abs_sum_sum_mul_mul_le`). The file also has an orthogonal
matrix that mixes two given coordinates (`exists_mul_transpose_eq_one_mulVec_pair`).
-/

@[expose] public section

open Matrix

namespace Matrix

variable {p n R : Type*} [Fintype n] [CommSemiring R]

/-- **Entries of `M Γ Mᵀ`.** `(M Γ Mᵀ)ⱼₖ = Mⱼ ⬝ (Γ Mₖ)`, where `Mⱼ` is the `j`-th row of `M`. -/
theorem mul_mul_transpose_apply_eq_dotProduct_mulVec (M : Matrix p n R) (Γ : Matrix n n R)
    (j k : p) : (M * Γ * Mᵀ) j k = M j ⬝ᵥ (Γ *ᵥ M k) := by
  simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact mul_assoc _ _ _

section Ordered

variable [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]

/-- The squared Frobenius norm of a cross-Gram matrix is bounded by the product of the
total squared norms of its two families. The families may have different index types. Valid over
any linearly ordered commutative semiring with `ExistsAddOfLE` (e.g. `ℕ`, `ℚ`, `ℝ`). -/
theorem sum_sq_mul_transpose_le_sum_sq_mul_sum_sq {p q n : Type*}
    [Fintype p] [Fintype q] [Fintype n] (A : Matrix p n R) (B : Matrix q n R) :
    ∑ i, ∑ j, ((A * Bᵀ) i j) ^ 2 ≤
      (∑ i, ∑ k, A i k ^ 2) * ∑ j, ∑ k, B j k ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * ∑ k, B j k ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (B j)
    _ = _ := by rw [Finset.sum_mul_sum]

/-- Cauchy--Schwarz for contraction of a matrix against a rank-one tensor.
This form separates the two vector radii from the matrix's squared Frobenius norm. Valid over any
linearly ordered commutative semiring with `ExistsAddOfLE`. -/
theorem sq_sum_mul_mul_le {p q : Type*} [Fintype p] [Fintype q]
    (x : p → R) (y : q → R) (A : Matrix p q R) :
    (∑ i, ∑ j, x i * y j * A i j) ^ 2 ≤
      (∑ i, x i ^ 2) * (∑ j, y j ^ 2) * ∑ i, ∑ j, A i j ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (p × q))
    (fun ij => x ij.1 * y ij.2) (fun ij => A ij.1 ij.2)
  simp only [Fintype.sum_prod_type, mul_pow] at hcs
  simpa only [Finset.sum_mul_sum] using hcs

/-- **A Gram matrix has Frobenius norm at most its trace.** For `B = K Kᵀ`,
`∑ᵢⱼ Bᵢⱼ² ≤ (tr B)²`: by Cauchy–Schwarz `Bᵢⱼ² ≤ Bᵢᵢ Bⱼⱼ`. Valid over any linearly ordered
commutative semiring with `ExistsAddOfLE`. -/
theorem sum_sq_mul_transpose_le_trace_sq {p n : Type*} [Fintype p] [Fintype n]
    (K : Matrix p n R) :
    ∑ i, ∑ j, ((K * Kᵀ) i j) ^ 2 ≤ ((K * Kᵀ).trace) ^ 2 := by
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq] using
    sum_sq_mul_transpose_le_sum_sq_mul_sum_sq K K

/-- **Scaled cross-Gram matrices.** For families `σ i ∈ R^U`, `τ i ∈ R^V` (`i ∈ I`) of squared
norms at most `A` and `B`, the matrix `c ∑ᵢ σ i τ iᵀ` has squared Frobenius norm at most
`(c |I|)² A B`. -/
theorem sum_sq_const_mul_sum_mul_le {I U V : Type*} [Fintype I] [Fintype U] [Fintype V]
    (σ : I → U → R) (τ : I → V → R) (c : R) {A B : R} (hA : 0 ≤ A)
    (hσ : ∀ i, ∑ u, σ i u ^ 2 ≤ A) (hτ : ∀ i, ∑ v, τ i v ^ 2 ≤ B) :
    ∑ u, ∑ v, (c * ∑ i, σ i u * τ i v) ^ 2 ≤ (c * Fintype.card I) ^ 2 * (A * B) := by
  have hcross := sum_sq_mul_transpose_le_sum_sq_mul_sum_sq (fun u i => σ i u) (fun v i => τ i v)
  have hσsum : ∑ u, ∑ i, σ i u ^ 2 ≤ Fintype.card I * A := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => hσ i).trans_eq (by simp)
  have hτsum : ∑ v, ∑ i, τ i v ^ 2 ≤ Fintype.card I * B := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => hτ i).trans_eq (by simp)
  calc
    _ = c ^ 2 * ∑ u, ∑ v, (∑ i, σ i u * τ i v) ^ 2 := by
      simp_rw [mul_pow]
      simp only [Finset.mul_sum]
    _ ≤ c ^ 2 * ((∑ u, ∑ i, σ i u ^ 2) * ∑ v, ∑ i, τ i v ^ 2) :=
      mul_le_mul_of_nonneg_left hcross (sq_nonneg c)
    _ ≤ c ^ 2 * ((Fintype.card I * A) * (Fintype.card I * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hσsum hτsum
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)) (sq_nonneg c)
    _ = (c * Fintype.card I) ^ 2 * (A * B) := by ring

end Ordered

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **A bilinear form is bounded by the Frobenius norm of its matrix.** If `∑ Δ² ≤ ε²`,
`∑ x² ≤ a²` and `∑ w² ≤ b²` with `ε, a, b ≥ 0`, then `|∑ᵤᵥ Δᵤᵥ xᵤ wᵥ| ≤ ε a b`. -/
theorem abs_sum_sum_mul_mul_le {U V : Type*} [Fintype U] [Fintype V]
    (Δ : U → V → R) (x : U → R) (w : V → R) {ε a b : R}
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔ : ∑ u, ∑ v, Δ u v ^ 2 ≤ ε ^ 2)
    (hx : ∑ u, x u ^ 2 ≤ a ^ 2) (hw : ∑ v, w v ^ 2 ≤ b ^ 2) :
    |∑ u, ∑ v, Δ u v * (x u * w v)| ≤ ε * a * b := by
  have hrew : ∑ u, ∑ v, Δ u v * (x u * w v) = ∑ u, ∑ v, x u * w v * Δ u v :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [hrew]
  refine abs_le.2 (abs_le_of_sq_le_sq' ((sq_sum_mul_mul_le x w Δ).trans ?_)
    (mul_nonneg (mul_nonneg hε ha) hb))
  calc (∑ u, x u ^ 2) * (∑ v, w v ^ 2) * ∑ u, ∑ v, Δ u v ^ 2 ≤ a ^ 2 * b ^ 2 * ε ^ 2 :=
        mul_le_mul (mul_le_mul hx hw (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
          hΔ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (sq_nonneg a) (sq_nonneg b))
    _ = (ε * a * b) ^ 2 := by ring

end OrderedRing

/-- The dot product of `A x` and `A y` is the bilinear form of the Gram matrix:
`(A x) ⬝ (A y) = x ⬝ (Aᵀ A) y` (over any commutative semiring). -/
theorem mulVec_dotProduct_mulVec {p n : Type*} [Fintype p] [Fintype n] (A : Matrix p n R)
    (x y : n → R) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * A) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]

/-- A matrix with `Aᵀ A = 1` (an isometry, e.g. an orthogonal matrix) preserves dot products:
`(A x) ⬝ (A y) = x ⬝ y` (over any commutative semiring). -/
theorem mulVec_dotProduct_mulVec_of_transpose_mul_self {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq n] (A : Matrix p n R) (hA : Aᵀ * A = 1) (x y : n → R) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [mulVec_dotProduct_mulVec, hA, one_mulVec]

/-- The squared norm of `A x` is the quadratic form of the Gram matrix: `‖A x‖² = x ⬝ (Aᵀ A) x`
(over any commutative semiring). -/
theorem mulVec_dotProduct_mulVec_self {p n : Type*} [Fintype p] [Fintype n] (A : Matrix p n R)
    (x : n → R) : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) :=
  mulVec_dotProduct_mulVec A x x

/-- **An orthogonal matrix that mixes two coordinates.** If `c² + s² = 1` and `a ≠ b`, there is a
symmetric reflection matrix that maps the coordinates `(y a, y b)` to
`(c y a + s y b, s y a - c y b)` and keeps all other coordinates. -/
theorem exists_mul_transpose_eq_one_mulVec_pair {κ R : Type*} [Fintype κ]
    [DecidableEq κ] [CommRing R] {a b : κ} (hab : a ≠ b) {c s : R} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ A : Matrix κ κ R, A * Aᵀ = 1 ∧ (∀ y, (A *ᵥ y) a = c * y a + s * y b) ∧
      ∀ y, (A *ᵥ y) b = s * y a - c * y b := by
  let f : κ → κ → R := fun i => if i = a then c • Pi.single a 1 + s • Pi.single b 1 else
    if i = b then s • Pi.single a 1 - c • Pi.single b 1 else Pi.single i 1
  have fa : f a = c • Pi.single a 1 + s • Pi.single b 1 := by simp [f]
  have fb : f b = s • Pi.single a 1 - c • Pi.single b 1 := by simp [f, hab.symm]
  have fi {i : κ} (ha : i ≠ a) (hb : i ≠ b) : f i = Pi.single i 1 := by simp [f, ha, hb]
  refine ⟨.of f, ?_, fun y => ?_, fun y => ?_⟩
  · ext i j
    refine Eq.trans (b := f i ⬝ᵥ f j) rfl ?_
    rw [Matrix.one_apply]
    have hi : i = a ∨ i = b ∨ i ≠ a ∧ i ≠ b := by tauto
    have hj : j = a ∨ j = b ∨ j ≠ a ∧ j ≠ b := by tauto
    rcases hi with rfl | rfl | ⟨ha, hb⟩ <;> rcases hj with rfl | rfl | ⟨ha', hb'⟩
    · simpa [fa, hab, hab.symm, sq] using h
    · simp [fa, fb, hab, hab.symm, mul_comm]
    · simp [fa, fi ha' hb', ha', hb', ha'.symm]
    · simp [fa, fb, hab, hab.symm, mul_comm]
    · simpa [fb, hab, hab.symm, sq, add_comm] using h
    · simp [fb, fi ha' hb', ha', hb', hb'.symm]
    · simp [fa, fi ha hb, ha, hb]
    · simp [fb, fi ha hb, ha, hb]
    · simp [fi ha hb, fi ha' hb', Pi.single_apply, eq_comm]
  · refine Eq.trans (b := f a ⬝ᵥ y) rfl ?_
    simp [fa, add_dotProduct]
  · refine Eq.trans (b := f b ⬝ᵥ y) rfl ?_
    simp [fb, sub_dotProduct]

end Matrix
