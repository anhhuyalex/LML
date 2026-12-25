/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import LeanMachineLearning.Optimization.ConvexOpt.Basic

/-!
# Lasso and Diagonal Linear Network Objectives

This file defines the base objectives for the lasso regularization path analysis.
-/

@[expose] public section

namespace Lasso

open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-- Cast a coordinate function into the Euclidean `L₂` model used throughout this folder. -/
noncomputable def euclideanOf (x : ι → ℝ) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm x

omit [Fintype ι] in
/-- The defining formula of `euclideanOf`, for rewriting. -/
theorem euclideanOf_def (x : ι → ℝ) :
    euclideanOf x =
      (WithLp.equiv 2 (ι → ℝ)).symm x := rfl

/--
The canonical continuous linear equivalence between the concrete `EuclideanSpace ℝ ι` model
used throughout this folder and the underlying function space `ι → ℝ`. Exposed once here so
that this construction (and `continuous_euclidean_apply` below) don't need to be rebuilt at
each call site that needs, e.g., continuity of a map built from coordinate projections.
-/
noncomputable def euclideanToPiEquiv : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv

omit [Fintype ι] in
/-- Coordinate projection `x ↦ x i` is continuous on `EuclideanSpace ℝ ι`. -/
lemma continuous_euclidean_apply (i : ι) :
    Continuous (fun x : EuclideanSpace ℝ ι => x i) :=
  PiLp.continuous_apply 2 (fun _ : ι => ℝ) i

/--
Unfold an inner product against an `euclideanOf`-built vector into a coordinate sum. This is
the recurring first step ("unfold `euclideanOf`, rewrite via
`EuclideanSpace.inner_eq_star_dotProduct`, unfold `dotProduct`") in many coordinatewise
identities throughout this folder; stated once here so those proofs can `rw` this instead of
repeating the three-step unfold.
-/
lemma inner_euclideanOf_eq_sum (f : ι → ℝ) (h : EuclideanSpace ℝ ι) :
    inner ℝ (euclideanOf f) h = ∑ i, f i * h i := by
  dsimp [euclideanOf]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  dsimp [dotProduct]
  simp [mul_comm]

/-- The all-ones vector. This is the vector denoted `𝟙` in `docs/Lasso.md`. -/
noncomputable def ones : EuclideanSpace ℝ ι :=
  euclideanOf (fun _ => 1)

/-- Coordinatewise nonnegativity. -/
def Nonnegative (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ i, 0 ≤ x i

/-- Coordinatewise positivity. -/
def Positive (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ i, 0 < x i

/-- Coordinatewise nonvanishing. Used for the nondegenerate DLN initializations. -/
def NonzeroCoordinates (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ i, x i ≠ 0

/-- Coordinatewise product. -/
noncomputable def hadamard (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  euclideanOf (fun i => x i * y i)

/-- Coordinatewise square. -/
noncomputable def coordinateSquare (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  euclideanOf (fun i => x i * x i)

omit [Fintype ι] in
/-- `coordinateSquare` is continuous. -/
lemma continuous_coordinateSquare :
    Continuous (coordinateSquare : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
  (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp <| continuous_pi fun i =>
    (continuous_euclidean_apply i).mul (continuous_euclidean_apply i)

omit [Fintype ι] in
/-- `hadamard` is commutative. -/
lemma hadamard_comm (x y : EuclideanSpace ℝ ι) : hadamard x y = hadamard y x := by
  ext i; simp [hadamard, euclideanOf]; ring

omit [Fintype ι] in
/-- `hadamard` is additive in its first argument. -/
lemma hadamard_add_left (x y v : EuclideanSpace ℝ ι) :
    hadamard (x + y) v = hadamard x v + hadamard y v := by
  ext i; simp [hadamard, euclideanOf]; ring

omit [Fintype ι] in
/-- `hadamard` is subtractive in its first argument. -/
lemma hadamard_sub_left (x y v : EuclideanSpace ℝ ι) :
    hadamard (x - y) v = hadamard x v - hadamard y v := by
  ext i; simp [hadamard, euclideanOf]; ring

omit [Fintype ι] in
/-- `hadamard` commutes with scalar multiplication in its first argument. -/
lemma hadamard_smul_left (c : ℝ) (x v : EuclideanSpace ℝ ι) :
    hadamard (c • x) v = c • hadamard x v := by
  ext i; simp [hadamard, euclideanOf, smul_eq_mul]; ring

/-- `hadamard · v` bundled as a linear map, for composing with derivative/continuity lemmas
that expect a `LinearMap` (mirrors `matVecLM` below). -/
noncomputable def hadamardLM (v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun := fun h => hadamard h v
  map_add' := fun x y => hadamard_add_left x y v
  map_smul' := fun c x => by
    simp only [RingHom.id_apply]
    exact hadamard_smul_left c x v

/-- The vector `M x`, cast back into `EuclideanSpace`. -/
noncomputable def matVec (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  euclideanOf (M.mulVec x)

/-- The quadratic form `⟪x, M x⟫` of a positive semidefinite matrix is nonnegative: this is
`Matrix.PosSemidef.dotProduct_mulVec_nonneg` for vectors of `EuclideanSpace ℝ ι`. -/
lemma inner_matVec_self_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ inner ℝ x (matVec M x) := by
  simpa [matVec, euclideanOf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    hM.dotProduct_mulVec_nonneg x.ofLp

/--
The condition `r ∈ Span M` from the paper, represented as membership in the range
of the linear map `x ↦ M x`.
-/
def InMatrixSpan (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) : Prop :=
  ∃ y : EuclideanSpace ℝ ι, matVec M y = r

/--
The standing assumptions from Chapters 1--4 of `docs/Lasso.md`.
Keeping this bundled makes later theorem statements harder to accidentally weaken:
`M` is symmetric positive semidefinite, `r` lies in the span/range of `M`, and the explicit
weight decay `lambda` is nonnegative.
-/
structure ProblemData (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) :
    Prop where
  psd : M.PosSemidef
  r_mem_span : InMatrixSpan M r
  lambda_nonneg : 0 ≤ lambda

/--
The quadratic loss function parameterized by a positive semidefinite matrix `M`
and vector `r`.
-/
noncomputable def quadraticLoss
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ x (matVec M x) - inner ℝ r x

/-- The lasso objective incorporating implicit regularization parameterized by `μ`. -/
noncomputable def lassoObjective
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  quadraticLoss M r x + (lambda + 1 / μ) * ‖(WithLp.equiv 1 (ι → ℝ)).symm x‖

/--
The positive lasso objective is the same expression as `lassoObjective`, but it is
intended to be minimized over `Nonnegative x`.
-/
noncomputable def positiveLassoObjective
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  lassoObjective M r lambda μ x

/--
The smooth part of the positive lasso objective used in Chapter 4:
`\widetilde L(x) = \ell(x) + lambda * <1, x>`.
-/
noncomputable def tiltedLoss
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  quadraticLoss M r x + lambda * inner ℝ ones x

/-- The diagonal linear network (DLN) objective with explicit weight decay `lambda`. -/
noncomputable def dlnObjective
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (u v : EuclideanSpace ℝ ι) : ℝ :=
  quadraticLoss M r (hadamard u v) + (lambda / 2) * (‖u‖^2 + ‖v‖^2)

/-- The positive DLN objective for the `u ∘ u` case with explicit weight decay `lambda`. -/
noncomputable def posDlnObjective
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (u : EuclideanSpace ℝ ι) : ℝ :=
  quadraticLoss M r (coordinateSquare u) + lambda * ‖u‖^2

/-- The entropy mirror map `h(x) = 1/4 * Σᵢ (xᵢ log xᵢ - xᵢ)`. -/
noncomputable def entropyMirror (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, (x i * Real.log (x i) - x i)

/--
The Bregman divergence associated with `entropyMirror`, written in the explicit
coordinate form used in Eq. (4.2). This definition is meant for positive
coordinates; Chapter 4 extends it to zero coordinates by continuity.
-/
noncomputable def entropyBregman (x y : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, (x i * Real.log (x i / y i) - x i + y i)

/-- A selected minimizer of the lasso objective at inverse regularization `μ`. -/
def IsLassoMinimizer
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  IsMinOn (lassoObjective M r lambda μ) Set.univ x

/-- A selected minimizer of the positive lasso objective at inverse regularization `μ`. -/
def IsPositiveLassoMinimizer
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  Nonnegative x ∧ IsMinOn (positiveLassoObjective M r lambda μ) {x | Nonnegative x} x

/-- The augmented block matrix for reducing the signed lasso to positive lasso. -/
noncomputable def augmentedMatrix (M : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks M (-M) (-M) M

omit [Fintype ι] in
/-- The defining formula of `augmentedMatrix`, for rewriting. -/
theorem augmentedMatrix_def (M : Matrix ι ι ℝ) :
    augmentedMatrix M =
      Matrix.fromBlocks M (-M) (-M) M := rfl

/-- The augmented vector for reducing the signed lasso to positive lasso. -/
noncomputable def augmentedVector (r : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  (WithLp.equiv 2 _).symm (Sum.elim r (-r))

/-- Matrix-vector multiplication for augmented matrix. -/
lemma augmentedMatrix_matVec
    (M : Matrix ι ι ℝ) (a b : EuclideanSpace ℝ ι) :
    matVec (augmentedMatrix M) (euclideanOf (Sum.elim a b)) =
      euclideanOf (Sum.elim (matVec M a - matVec M b) (-matVec M a + matVec M b)) := by
  ext j
  dsimp [augmentedMatrix, matVec, euclideanOf]
  cases j with
  | inl i => simp [Matrix.mulVec, dotProduct]; ring
  | inr i => simp [Matrix.mulVec, dotProduct]

/-- Inner product splits over Sum.elim. -/
lemma inner_sumElim (a b c d : EuclideanSpace ℝ ι) :
    inner ℝ (euclideanOf (Sum.elim a b)) (euclideanOf (Sum.elim c d)) =
      inner ℝ a c + inner ℝ b d := by
  simp [euclideanOf, PiLp.inner_apply, Fintype.sum_sum_type]

/-- Inner product with augmented vector. -/
lemma inner_augmentedVector_sumElim
    (r a b : EuclideanSpace ℝ ι) :
    inner ℝ (augmentedVector r) (euclideanOf (Sum.elim a b)) =
      inner ℝ r a - inner ℝ r b := by
  have h : augmentedVector r = euclideanOf (Sum.elim r (-r : EuclideanSpace ℝ ι)) := rfl
  rw [h, inner_sumElim, inner_neg_left, sub_eq_add_neg]

omit [Fintype ι] in
/-- The augmented block matrix is symmetric whenever the base matrix is. -/
lemma augmentedMatrix_isSymm (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    (augmentedMatrix M).IsSymm := by
  rw [augmentedMatrix_def]
  exact hM.fromBlocks (by rw [Matrix.transpose_neg, hM.eq]) hM

omit [Fintype ι] in
/-- Coordinatewise components of the augmented vector. -/
lemma augmentedVector_apply_inl (r : EuclideanSpace ℝ ι) (i : ι) :
    augmentedVector r (Sum.inl i) = r i := by
  simp [augmentedVector]

omit [Fintype ι] in
lemma augmentedVector_apply_inr (r : EuclideanSpace ℝ ι) (i : ι) :
    augmentedVector r (Sum.inr i) = -r i := by
  simp [augmentedVector]

omit [Fintype ι] in
/-- `coordinateSquare` distributes over a `Sum.elim` split. -/
lemma coordinateSquare_sumElim (a b : EuclideanSpace ℝ ι) :
    coordinateSquare (euclideanOf (Sum.elim a b)) =
      euclideanOf (Sum.elim (coordinateSquare a) (coordinateSquare b)) := by
  ext j
  cases j with
  | inl i => simp [coordinateSquare, euclideanOf]
  | inr i => simp [coordinateSquare, euclideanOf]

omit [Fintype ι] in
/-- The algebraic identity behind Section 5.1.2 of `docs/Lasso.md`:
`p_pos = (u+v)/2`, `p_neg = (u-v)/2` satisfy `p_pos^2 - p_neg^2 = u ∘ v`. -/
lemma coordinateSquare_half_add_sub_eq_hadamard (u v : EuclideanSpace ℝ ι) :
    coordinateSquare ((1/2 : ℝ) • (u + v)) - coordinateSquare ((1/2 : ℝ) • (u - v)) =
      hadamard u v := by
  ext i
  simp [coordinateSquare, euclideanOf, hadamard, smul_eq_mul]
  ring

/-- Matrix-vector multiplication is additive in the concrete Euclidean wrapper. -/
lemma matVec_add
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    matVec M (x + y) = matVec M x + matVec M y := by
  ext i
  simp [matVec, euclideanOf, Matrix.mulVec_add]

/-- Matrix-vector multiplication is subtractive in the concrete Euclidean wrapper. -/
lemma matVec_sub
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    matVec M (x - y) = matVec M x - matVec M y := by
  ext i
  simp [matVec, euclideanOf, Matrix.mulVec_sub]

/-- Matrix-vector multiplication commutes with scalar multiplication. -/
lemma matVec_smul_eq
    (M : Matrix ι ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    matVec M (c • x) = c • matVec M x := by
  ext i
  simp [matVec, euclideanOf, Matrix.mulVec_smul]

/-- `matVec M` bundled as a linear map, for composing with continuity/derivative lemmas that
expect a `LinearMap` (e.g. `LinearMap.continuous_of_finiteDimensional`,
`LinearMap.isBigO_comp`) instead of the raw function together with `matVec_add`/`matVec_smul_eq`
separately. -/
noncomputable def matVecLM (M : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun := matVec M
  map_add' := matVec_add M
  map_smul' := matVec_smul_eq M

/-- `matVec M` is continuous, being linear on a finite-dimensional space. -/
lemma continuous_matVec (M : Matrix ι ι ℝ) : Continuous (matVec M) :=
  (matVecLM M).continuous_of_finiteDimensional

/-- Symmetry of `M` transfers the matrix from the second inner-product argument to the first. -/
lemma inner_matVec_comm_of_isSymm
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (matVec M y) = inner ℝ (matVec M x) y := by
  simp only [matVec, euclideanOf, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.equiv_symm_apply]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]
  exact dotProduct_comm _ _

/-- Completing the square in a quadratic loss when `M y = r`. -/
lemma quadraticLoss_complete_square
    (M : Matrix ι ι ℝ) (r x y : EuclideanSpace ℝ ι)
    (hM : M.IsSymm) (hy : matVec M y = r) :
    inner ℝ (x - y) (matVec M (x - y)) =
      2 * quadraticLoss M r x + inner ℝ y (matVec M y) := by
  have h_cross₁ : inner ℝ x (matVec M y) = inner ℝ r x := by
    rw [hy, real_inner_comm]
  have h_cross₂ : inner ℝ y (matVec M x) = inner ℝ r x := by
    rw [inner_matVec_comm_of_isSymm M hM y x, hy]
  rw [matVec_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  rw [h_cross₁, h_cross₂]
  dsimp [quadraticLoss]
  ring

/-- The quadratic loss of a scalar multiple, in homogeneous coordinates. -/
lemma quadraticLoss_smul
    (M : Matrix ι ι ℝ) (r x : EuclideanSpace ℝ ι) (c : ℝ) :
    quadraticLoss M r (c • x) =
      (1 / 2 : ℝ) * c ^ 2 * inner ℝ x (matVec M x) - c * inner ℝ r x := by
  simp only [quadraticLoss, matVec_smul_eq, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Cauchy-Schwarz inequality for the seminorm induced by a positive semidefinite matrix `M`:
`⟨x, My⟩² ≤ ⟨x, Mx⟩ * ⟨y, My⟩`. -/
lemma inner_matVec_sq_le_mul
    (M : Matrix ι ι ℝ) (hM : M.PosSemidef) (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (matVec M y) ^ 2 ≤ inner ℝ x (matVec M x) * inner ℝ y (matVec M y) := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ ι) :=
    LinearMap.mk₂ ℝ (fun x y => inner ℝ x (matVec M y)) (fun x y z => inner_add_left x y _)
      (fun c x y => real_inner_smul_left x _ c)
      (fun x y z => by rw [matVec_add, inner_add_right])
      (fun c x y => by rw [matVec_smul_eq, real_inner_smul_right, smul_eq_mul])
  have hB : LinearMap.IsSymm B := LinearMap.isSymm_def.2 fun v w =>
    (inner_matVec_comm_of_isSymm M hM.isHermitian.isSymm v w).trans (real_inner_comm _ _)
  exact LinearMap.BilinForm.apply_sq_le_of_symm B (inner_matVec_self_nonneg hM) hB x y

/--
The squared norm of `M x` is controlled by the quadratic form of a positive
semidefinite matrix.  The trace is a convenient finite-dimensional constant.
-/
lemma matVec_norm_sq_le_trace_mul
    (M : Matrix ι ι ℝ) (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    ‖matVec M x‖ ^ 2 ≤ (∑ i, M i i) * inner ℝ x (matVec M x) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := inner_matVec_sq_le_mul M hM (EuclideanSpace.single i 1) x
  have hi : matVec M (EuclideanSpace.single i 1) i = M i i := by simp [matVec, euclideanOf]
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, hi] using h

end Lasso

end
