/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalProjection
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The Gram Projector `Φ (Φᵀ Φ)⁻¹ Φᵀ`

The orthogonal projector onto the column span of a feature matrix `Φ` (e.g. the `m` forward features
`φ(h_k^α)` in the deep NTK), and the exact decomposition of a back-propagated vector
`Vᵀ u = Φ c + (V Pᗮ)ᵀ u` with `c = (Φᵀ Φ)⁻¹ (V Φ)ᵀ u`. The first summand depends on the weight
matrix `V` only through `V Φ`; the second is the residual used in the conditional Chebyshev bounds
of `Initialization/GaussianConditioning.lean`.
-/

@[expose]
public section

open scoped Matrix

namespace Matrix

/-- The orthogonal projector `Φ (Φᵀ Φ)⁻¹ Φᵀ` onto the column span of `Φ`. -/
noncomputable def gramProjector {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (Φ : Matrix n m ℝ) : Matrix n n ℝ :=
  Φ * (Φᵀ * Φ)⁻¹ * Φᵀ

/-- The defining formula of `gramProjector`, for rewriting. -/
theorem gramProjector_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (Φ : Matrix n m ℝ) : gramProjector Φ = Φ * (Φᵀ * Φ)⁻¹ * Φᵀ := rfl

/-- The Gram projector is symmetric, `P_Φᵀ = P_Φ`, for every `Φ` (as `(ΦᵀΦ)⁻¹` is symmetric). -/
theorem gramProjector_transpose {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (Φ : Matrix n m ℝ) : (gramProjector Φ)ᵀ = gramProjector Φ := by
  have hsymm : ((Φᵀ * Φ)⁻¹)ᵀ = (Φᵀ * Φ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [gramProjector_def]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm,
    Matrix.mul_assoc]

/-- `gramProjector Φ` is an orthogonal projector (`IsStarProjection`) for *every* `Φ`: if `Φᵀ Φ`
is invertible this is the usual computation, and when `Φᵀ Φ` is singular the matrix inverse is `0`
and `gramProjector Φ = 0`. This is what lets the projector be used as a measurable function of
the past without a case split on invertibility. -/
theorem isOrthogonalProjection_gramProjector {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (Φ : Matrix n m ℝ) : IsStarProjection (gramProjector Φ) := by
  by_cases h : IsUnit (Φᵀ * Φ).det
  · refine (isStarProjection_matrix_real_iff _).2 ⟨gramProjector_transpose Φ, ?_⟩
    rw [gramProjector_def]
    have hinv : (Φᵀ * Φ) * (Φᵀ * Φ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
    calc Φ * (Φᵀ * Φ)⁻¹ * Φᵀ * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ)
        = Φ * (Φᵀ * Φ)⁻¹ * ((Φᵀ * Φ) * (Φᵀ * Φ)⁻¹) * Φᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Φ * (Φᵀ * Φ)⁻¹ * Φᵀ := by rw [hinv, Matrix.mul_one]
  · have hz : gramProjector Φ = 0 := by
      rw [gramProjector_def]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ h]
      simp
    rw [hz]
    exact IsStarProjection.zero _

/-- If `ΦᵀΦ` is invertible, the Gram projector fixes the features: `P_Φ Φ = Φ`. -/
theorem gramProjector_mul_self {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (Φ : Matrix n m ℝ) (h : IsUnit (Φᵀ * Φ).det) :
    gramProjector Φ * Φ = Φ := by
  rw [gramProjector_def]
  have hinv : (Φᵀ * Φ)⁻¹ * (Φᵀ * Φ) = 1 := Matrix.nonsing_inv_mul _ h
  calc Φ * (Φᵀ * Φ)⁻¹ * Φᵀ * Φ = Φ * ((Φᵀ * Φ)⁻¹ * (Φᵀ * Φ)) := by
        simp only [Matrix.mul_assoc]
    _ = Φ := by rw [hinv, Matrix.mul_one]

/-- For invertible `Φᵀ Φ`, a weight matrix acts on the features only through its projected part:
`V Φ = (V P) Φ`. -/
theorem mul_eq_mul_gramProjector_mul {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {k : Type*} (V : Matrix k n ℝ) (Φ : Matrix n m ℝ)
    (h : IsUnit (Φᵀ * Φ).det) : V * Φ = (V * gramProjector Φ) * Φ := by
  rw [Matrix.mul_assoc, gramProjector_mul_self Φ h]

/-- **Decomposition of a back-propagated vector.** For `P = Φ (Φᵀ Φ)⁻¹ Φᵀ`, any weight matrix
`V : Matrix k n ℝ` (the layer widths need not agree) and vector `u : k → ℝ`,
`Vᵀ u = Φ c + (V Pᗮ)ᵀ u` with `c = (Φᵀ Φ)⁻¹ (V Φ)ᵀ u`: the projected part depends on `V` only
through `V Φ`. -/
theorem transpose_mulVec_eq_gramProjector_add {k n m : Type*} [Fintype k] [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] (Φ : Matrix n m ℝ) (V : Matrix k n ℝ)
    (u : k → ℝ) :
    Vᵀ *ᵥ u = Φ *ᵥ ((Φᵀ * Φ)⁻¹ *ᵥ ((V * Φ)ᵀ *ᵥ u)) +
      (V * (1 - gramProjector Φ))ᵀ *ᵥ u := by
  have hP := gramProjector_transpose Φ
  have h1 : (V * (1 - gramProjector Φ))ᵀ *ᵥ u =
      Vᵀ *ᵥ u - gramProjector Φ *ᵥ (Vᵀ *ᵥ u) := by
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, hP,
      Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec]
  have h2 : gramProjector Φ *ᵥ (Vᵀ *ᵥ u) = Φ *ᵥ ((Φᵀ * Φ)⁻¹ *ᵥ ((V * Φ)ᵀ *ᵥ u)) := by
    rw [gramProjector_def]
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1, h2]
  abel

/-- **Residual of the Gram projector.** `(1 - P_Φ) y = y - Φ (Φᵀ Φ)⁻¹ Φᵀ y`, i.e. the residual of
the least-squares fit of `y` on the columns of `Φ`. -/
theorem one_sub_gramProjector_mulVec {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (Φ : Matrix n m ℝ) (y : n → ℝ) :
    (1 - gramProjector Φ) *ᵥ y = y - Φ *ᵥ (((Φᵀ * Φ)⁻¹ * Φᵀ) *ᵥ y) := by
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, gramProjector, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- **The Gram projector has trace equal to the number of columns.** If `Φᵀ Φ` is invertible,
`Tr P_Φ = card m` (the rank of `Φ`), by cyclic invariance of the trace. -/
theorem trace_gramProjector {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (Φ : Matrix n m ℝ) (h : IsUnit (Φᵀ * Φ).det) :
    (gramProjector Φ).trace = (Fintype.card m : ℝ) := by
  rw [gramProjector, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ h, Matrix.trace_one]

/-- **Pythagoras for the Gram projector residual.** `‖(1 - P_Φ) y‖² = ‖y‖² - yᵀ P_Φ y`. No
invertibility of `Φᵀ Φ` is needed: `P_Φ` is an orthogonal projector for every `Φ`. -/
theorem dotProduct_one_sub_gramProjector_mulVec_self {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (Φ : Matrix n m ℝ) (y : n → ℝ) :
    ((1 - gramProjector Φ) *ᵥ y) ⬝ᵥ ((1 - gramProjector Φ) *ᵥ y) =
      y ⬝ᵥ y - y ⬝ᵥ (gramProjector Φ *ᵥ y) := by
  have hP := isOrthogonalProjection_gramProjector Φ
  have h1 : IsStarProjection (1 - gramProjector Φ) := hP.one_sub
  have hsq : (1 - gramProjector Φ) * (1 - gramProjector Φ) = 1 - gramProjector Φ :=
    ((isStarProjection_matrix_real_iff _).1 h1).2
  rw [← Matrix.dotProduct_transpose_mulVec, h1.transpose_eq, Matrix.mulVec_mulVec, hsq,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]


/-- **Least squares.** If `Φᵀ Φ` is invertible, the squared residual `yᵀ (1 - P_Φ) y` is at most
`‖y - Φ z‖²` for every `z`. -/
theorem dotProduct_one_sub_gramProjector_mulVec_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (Φ : Matrix n m ℝ) (h : IsUnit (Φᵀ * Φ).det) (y : n → ℝ)
    (z : m → ℝ) :
    y ⬝ᵥ ((1 - gramProjector Φ) *ᵥ y) ≤ (y - Φ *ᵥ z) ⬝ᵥ (y - Φ *ᵥ z) := by
  set w := y - Φ *ᵥ z with hw
  have hQ : (1 - gramProjector Φ) *ᵥ w = (1 - gramProjector Φ) *ᵥ y := by
    rw [hw, mulVec_sub, mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, gramProjector_mul_self Φ h,
      sub_self, zero_mulVec, sub_zero]
  have hsq (v : n → ℝ) : ((1 - gramProjector Φ) *ᵥ v) ⬝ᵥ ((1 - gramProjector Φ) *ᵥ v) =
      v ⬝ᵥ ((1 - gramProjector Φ) *ᵥ v) := by
    rw [dotProduct_one_sub_gramProjector_mulVec_self, sub_mulVec, one_mulVec, dotProduct_sub]
  have hP : (gramProjector Φ *ᵥ w) ⬝ᵥ (gramProjector Φ *ᵥ w) = w ⬝ᵥ (gramProjector Φ *ᵥ w) := by
    have hidem : gramProjector Φ * gramProjector Φ = gramProjector Φ :=
      (isOrthogonalProjection_gramProjector Φ).isIdempotentElem
    rw [← Matrix.dotProduct_transpose_mulVec, gramProjector_transpose, mulVec_mulVec, hidem]
  have h0 : 0 ≤ w ⬝ᵥ (gramProjector Φ *ᵥ w) :=
    hP ▸ Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← hsq, ← hQ, hsq, sub_mulVec, one_mulVec, dotProduct_sub]
  linarith

/-- The Gram projector only depends on the span of the columns: relabelling the columns by an
equivalence does not change it. -/
theorem gramProjector_submatrix_equiv {n m m' : Type*} [Fintype n] [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (A : Matrix n m ℝ) (e : m' ≃ m) :
    gramProjector (A.submatrix id e) = gramProjector A := by
  have hG : (A.submatrix id e)ᵀ * (A.submatrix id e) = (Aᵀ * A).submatrix e e := by
    ext a b
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  ext i k
  simp only [gramProjector, hG, Matrix.inv_submatrix_equiv, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.transpose_apply, id]
  rw [← Equiv.sum_comp e (fun b => (∑ a, A i a * (Aᵀ * A)⁻¹ a b) * A k b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp e (fun a => A i a * (Aᵀ * A)⁻¹ a (e b))]

/-- **Equivariance of the Gram projector.** For a matrix `U` with orthonormal columns
(`Uᵀ U = 1`, e.g. an orthogonal matrix), `P_{U Φ} = U P_Φ Uᵀ`: the Gram matrix is unchanged,
`(U Φ)ᵀ (U Φ) = Φᵀ Φ`. -/
theorem gramProjector_orthonormal_mul {n n' m : Type*} [Fintype n] [Fintype n'] [Fintype m]
    [DecidableEq n]
    [DecidableEq m] (U : Matrix n' n ℝ) (hU : Uᵀ * U = 1) (Φ : Matrix n m ℝ) :
    gramProjector (U * Φ) = U * gramProjector Φ * Uᵀ := by
  have hG : (U * Φ)ᵀ * (U * Φ) = Φᵀ * Φ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  rw [gramProjector_def, gramProjector_def, hG]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

universe u

/-- **The spectral theorem for an orthogonal projection matrix**: `P = U D Uᵀ` with `U` orthogonal
and `D` diagonal with entries `0` and `1`, because `P` is idempotent. -/
private theorem exists_eq_mul_diagonal_zero_one_mul_transpose {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsStarProjection P) :
    ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ),
      P = U * Matrix.diagonal d * Uᵀ ∧ Uᵀ * U = 1 ∧ ∀ k, d k = 0 ∨ d k = 1 := by
  have hidem : P * P = P := ((isStarProjection_matrix_real_iff _).1 hP).2
  have hH : P.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.transpose_eq
  obtain ⟨U, d, hspec, hUU⟩ : ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ),
      P = U * Matrix.diagonal d * Uᵀ ∧ Uᵀ * U = 1 := by
    refine ⟨(hH.eigenvectorUnitary : Matrix ι ι ℝ), hH.eigenvalues, ?_, ?_⟩
    · simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  have hD : Uᵀ * P * U = Matrix.diagonal d := by
    rw [hspec]
    calc Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hDD : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    calc _ = Uᵀ * P * (U * Uᵀ) * P * U := by rw [← hD]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * (P * P) * U := by
        rw [mul_eq_one_comm.1 hUU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hidem, hD]
  refine ⟨U, d, hspec, hUU, fun k => ?_⟩
  have := congrFun (congrFun hDD k) k
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  exact (IsIdempotentElem.iff_eq_zero_or_one (p := d k)).1 this

/-- **Orthogonal projections factor through orthonormal rows.** An orthogonal projection matrix
`P` is `Oᵀ O` for a matrix `O` with orthonormal rows (`O Oᵀ = 1`), indexed by a type `κ` with
`card κ = Tr P`.

Proof: the spectral theorem gives `P = U D Uᵀ` with `U` orthogonal; idempotence forces the
eigenvalues in `D` to be `0` or `1`, and `O` keeps the rows of `Uᵀ` with eigenvalue `1`. -/
theorem exists_orthonormal_rows_of_isStarProjection {ι : Type u} [Fintype ι]
    (P : Matrix ι ι ℝ) (hP : IsStarProjection P) :
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (O : Matrix κ ι ℝ),
      O * Oᵀ = 1 ∧ Oᵀ * O = P ∧ (Fintype.card κ : ℝ) = P.trace := by
  classical
  obtain ⟨U, d, hspec, hUU, h01⟩ := exists_eq_mul_diagonal_zero_one_mul_transpose hP
  have hsum : ∀ (f : ι → ℝ), ∑ s : {k // d k = 1}, f s.val = ∑ k, d k * f k := fun f => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => d k = 1) (fun k => by simp) f,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases h01 k with h | h <;> simp [h]
  refine ⟨{k // d k = 1}, inferInstance, inferInstance, Matrix.of fun s i => U i s.val, ?_, ?_, ?_⟩
  · ext s t
    have := congrFun (congrFun hUU s.val) t.val
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] at this ⊢
    rw [show (∑ i, U i s.val * U i t.val) = _ from this]
    simp [Matrix.one_apply, Subtype.ext_iff]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hij : P i j = ∑ k, U i k * d k * U j k := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [hij, hsum (fun k => U i k * U j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · have : P.trace = ∑ k, d k := by
      rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        Matrix.trace_diagonal]
    rw [this]
    have := hsum (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    exact this

/-- The row-space projector of a design `X` is `Xᵀ (X Xᵀ)⁻¹ X`. -/
theorem gramProjector_transpose_eq {m n₀ : Type*} [Fintype m] [Fintype n₀] [DecidableEq m]
    (X : Matrix m n₀ ℝ) :
    gramProjector Xᵀ = Xᵀ * (X * Xᵀ)⁻¹ * X := by
  simp [gramProjector]

/-- The row-space projector acts trivially on the design: `X P_X = X`. -/
theorem mul_gramProjector_transpose {m n₀ : Type*} [Fintype m] [Fintype n₀] [DecidableEq m]
    (X : Matrix m n₀ ℝ) (hX : IsUnit (X * Xᵀ).det) :
    X * gramProjector Xᵀ = X := by
  have h := gramProjector_mul_self Xᵀ (by simpa using hX)
  have := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, gramProjector_transpose] using this

/-- The residual projector annihilates the design: `X (1 - P_X) = 0`. -/
theorem mul_one_sub_gramProjector_transpose {m n₀ : Type*} [Fintype m] [Fintype n₀]
    [DecidableEq m] [DecidableEq n₀] (X : Matrix m n₀ ℝ) (hX : IsUnit (X * Xᵀ).det) :
    X * (1 - gramProjector Xᵀ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mul_gramProjector_transpose X hX, sub_self]

section Ridge

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **The push-through identity** `t (F Fᵀ + t)⁻¹ = 1 - F (Fᵀ F + t)⁻¹ Fᵀ`. -/
theorem smul_inv_mul_transpose_add_smul_one (F : Matrix n m ℝ) {t : ℝ} (ht : 0 < t) :
    t • (F * Fᵀ + t • (1 : Matrix n n ℝ))⁻¹ =
      1 - F * (Fᵀ * F + t • (1 : Matrix m m ℝ))⁻¹ * Fᵀ := by
  have hG : (Fᵀ * F + t • (1 : Matrix m m ℝ)).PosDef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self F
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact Matrix.PosDef.posSemidef_add h (Matrix.PosDef.one.smul ht)
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hG.isUnit
  set K := (Fᵀ * F + t • (1 : Matrix m m ℝ))⁻¹ with hK
  have key : (F * Fᵀ + t • (1 : Matrix n n ℝ)) * F = F * (Fᵀ * F + t • 1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have h : (F * Fᵀ + t • (1 : Matrix n n ℝ)) * (t⁻¹ • (1 - F * K * Fᵀ)) = 1 := by
    have h2 : (F * Fᵀ + t • (1 : Matrix n n ℝ)) * (F * K * Fᵀ) = F * Fᵀ := by
      simp only [← Matrix.mul_assoc]
      simp only [key, Matrix.mul_assoc F, hK, mul_nonsing_inv _ hu, Matrix.mul_one]
    simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, h2, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  rw [inv_eq_right_inv h, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private lemma trace_mul_inv_sub_inv_add_smul_one {G : Matrix m m ℝ} (hG : G.PosDef) {t : ℝ}
    (ht : 0 ≤ t) : (G * (G⁻¹ - (G + t • 1)⁻¹)).trace = t * ((G + t • 1)⁻¹).trace := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hG.isUnit
  have hKu := (Matrix.isUnit_iff_isUnit_det _).1
    (hG.add_posSemidef (Matrix.PosSemidef.one.smul ht)).isUnit
  set K := (G + t • (1 : Matrix m m ℝ))⁻¹ with hK
  have h2 : G * K = 1 - t • K := by
    have h3 : (G + t • 1) * K = 1 := mul_nonsing_inv _ hKu
    rwa [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← eq_sub_iff_add_eq] at h3
  have e : G * (G⁻¹ - K) = t • K := by
    rw [Matrix.mul_sub, mul_nonsing_inv _ hu, h2, sub_sub_cancel]
  rw [e, trace_smul, smul_eq_mul]

/-- **The ridge residual against the least squares residual.** For features `F` of full column
rank and `0 ≤ C ≤ h`, replacing the projector onto the complement of the column space by
`t (F Fᵀ + t)⁻¹` raises `tr (C ·)` by at most `h t tr (Fᵀ F)⁻¹`. -/
theorem trace_mul_smul_inv_sub_trace_mul_one_sub_gramProjector_mem_Icc (F : Matrix n m ℝ)
    (hF : IsUnit (Fᵀ * F).det) {C : Matrix n n ℝ} (hC : C.PosSemidef) {h t : ℝ}
    (hCh : (h • (1 : Matrix n n ℝ) - C).PosSemidef) (ht : 0 < t) :
    (C * (t • (F * Fᵀ + t • (1 : Matrix n n ℝ))⁻¹)).trace - (C * (1 - gramProjector F)).trace ∈
      Set.Icc 0 (h * t * ((Fᵀ * F)⁻¹).trace) := by
  set G := Fᵀ * F with hG
  have hGpsd : G.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self F
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hGpd : G.PosDef := hGpsd.posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hF)
  have htpsd : (t • (1 : Matrix m m ℝ)).PosSemidef := .smul .one ht.le
  set K := (G + t • (1 : Matrix m m ℝ))⁻¹ with hK
  set D := G⁻¹ - K with hD
  have hDpsd : D.PosSemidef := hGpd.inv_sub_inv_posSemidef htpsd
  set M := Fᵀ * C * F with hM
  have hMpsd : M.PosSemidef := by
    have h := hC.conjTranspose_mul_mul_same F
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hdiff : (C * (t • (F * Fᵀ + t • (1 : Matrix n n ℝ))⁻¹)).trace -
      (C * (1 - gramProjector F)).trace = (M * D).trace := by
    have e : t • (F * Fᵀ + t • 1)⁻¹ - (1 - gramProjector F) = F * D * Fᵀ := by
      simp only [smul_inv_mul_transpose_add_smul_one F ht, gramProjector_def, ← hG, ← hK, hD,
        Matrix.mul_sub, Matrix.sub_mul]
      abel
    simp only [← trace_sub, ← Matrix.mul_sub, e, ← Matrix.mul_assoc, trace_mul_comm _ Fᵀ, hM]
  rw [hdiff]
  refine ⟨hMpsd.trace_mul_nonneg hDpsd, ?_⟩
  have hsub : (h • G - M).PosSemidef := by
    have e : h • G - M = Fᵀ * (h • 1 - C) * F := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hG, hM]
    have h' := hCh.conjTranspose_mul_mul_same F
    rw [conjTranspose_eq_transpose_of_trivial] at h'
    rwa [e]
  have h1 := hsub.trace_mul_nonneg hDpsd
  simp only [Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, sub_nonneg] at h1
  have hGD : (G * D).trace = t * K.trace := trace_mul_inv_sub_inv_add_smul_one hGpd ht.le
  have hKle : K.trace ≤ (G⁻¹).trace := by
    have h2 := hDpsd.trace_nonneg
    rwa [hD, trace_sub, sub_nonneg] at h2
  have hh : 0 ≤ h * (G * D).trace := (hMpsd.trace_mul_nonneg hDpsd).trans h1
  rcases le_or_gt 0 h with h0 | h0
  · rw [hGD] at h1
    exact h1.trans (by rw [mul_assoc]; gcongr)
  · have hn : IsEmpty n := by
      refine ⟨fun i => ?_⟩
      have h2 := hCh.diag_nonneg (i := i)
      have h3 := hC.diag_nonneg (i := i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
      linarith
    have hm : IsEmpty m := by
      refine ⟨fun j => ?_⟩
      have h2 := hGpd.diag_pos (i := j)
      simp [hG, Matrix.mul_apply] at h2
    simp

end Ridge

end Matrix

end
