/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.TransferMatrix
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignCubeChaos
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Transfer matrices of layered Ising systems in the Walsh basis

Consider `m + 1` layers of signs `ι → ℤˣ`, each layer with the same weight `w`, and consecutive
layers coupled by `exp (∑ i, h i * σ i * τ i)`. In the basis of Walsh characters the coupling
between
layers is diagonal, with entries `∏ i, 2 cosh (h i) * ∏ i ∈ S, tanh (h i)`, and a layer weight
`∏ exp (K χ_A)` is a product of the matrices `cosh K + sinh K (S ↦ S ∆ A)`.

## Main results

* `ProbabilityTheory.walshMatrix_transpose_mul_self`: the characters are orthogonal.
* `ProbabilityTheory.diagonal_exp_mul_walshMatrix`: a multi-spin bond in the Walsh basis.
* `ProbabilityTheory.diagonal_exp_sum_mul_walshMatrix`: the weight of finitely many such bonds,
  which supplies the matrix `D` in the next result.
* `ProbabilityTheory.sum_prod_exp_layered_eq`: the partition function of the layered system is
  `2 ^ |ι|` times a matrix element between empty sets.
* `ProbabilityTheory.sum_prod_exp_uniform_layered_eq`: the case of a uniform coupling between
  layers, which covers cylinders of every dimension.

## References

* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
* The statement for the square lattice with periodic rows is `p2U_cyl_amp` of
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence> at commit
  `3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4`, file `Ising/PaperII/Planar/Onsager/Cyl.lean`, whose
  authors agreed to the reuse. The proof here is written for arbitrary layers.
-/

public section

open Finset Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of Walsh characters, from sets of sites to sign configurations. -/
def walshMatrix (ι : Type*) : Matrix (ι → ℤˣ) (Finset ι) ℝ :=
  of fun σ S ↦ walsh S σ

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem walshMatrix_apply (σ : ι → ℤˣ) (S : Finset ι) : walshMatrix ι σ S = walsh S σ := by
  rw [walshMatrix, of_apply]

/-- **Orthogonality of the Walsh characters** as a matrix identity. -/
theorem walshMatrix_transpose_mul_self :
    (walshMatrix ι)ᵀ * walshMatrix ι = (2 : ℝ) ^ Fintype.card ι • 1 := by
  ext S T
  have h := expect_walsh_mul_walsh S T
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by simp)] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply, walshMatrix_apply, h]
  simp [mul_comm]

omit [DecidableEq ι] in
/-- A Walsh expansion determines its coefficients. -/
theorem walshMatrix_mulVec_injective : Function.Injective (walshMatrix ι).mulVec := by
  classical
  intro f g h
  have h' := congrArg ((walshMatrix ι)ᵀ *ᵥ ·) h
  simp only [mulVec_mulVec _ (walshMatrix ι)ᵀ, walshMatrix_transpose_mul_self, smul_mulVec,
    one_mulVec] at h'
  exact smul_right_injective _ (pow_ne_zero _ two_ne_zero) h'

/-- **A spin product between two Walsh expansions** shifts the coefficients of one of them by the
symmetric difference. -/
theorem sum_walsh_mul_walshMatrix_mulVec (B : Finset ι) (f g : Finset ι → ℝ) :
    ∑ σ, walsh B σ * (walshMatrix ι *ᵥ f) σ * (walshMatrix ι *ᵥ g) σ =
      (2 : ℝ) ^ Fintype.card ι * ∑ S, f (symmDiff B S) * g S := by
  have h (σ : ι → ℤˣ) : walsh B σ * (walshMatrix ι *ᵥ f) σ =
      (walshMatrix ι *ᵥ fun S ↦ f (symmDiff B S)) σ := by
    simp only [mulVec, dotProduct, walshMatrix_apply, mul_sum]
    refine Fintype.sum_equiv ((symmDiff_right_involutive B).toPerm _) _ _ fun S ↦ ?_
    simp [Function.Involutive.toPerm, ← walsh_mul_walsh, mul_assoc]
  simp_rw [h]
  change (walshMatrix ι *ᵥ fun S ↦ f (symmDiff B S)) ⬝ᵥ (walshMatrix ι *ᵥ g) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, walshMatrix_transpose_mul_self,
    smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma exp_mul_walsh (K : ℝ) (A : Finset ι) (σ : ι → ℤˣ) :
    Real.exp (K * walsh A σ) = Real.cosh K + Real.sinh K * walsh A σ := by
  have h : walsh A σ = 1 ∨ walsh A σ = -1 := mul_self_eq_one_iff.1 (walsh_mul_self A σ)
  rcases h with h | h <;> simp [h, Real.cosh_add_sinh, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- **A multi-spin bond in the Walsh basis**: multiplication by `exp (K χ_A)` is
`cosh K + sinh K (S ↦ S ∆ A)`. -/
theorem diagonal_exp_mul_walshMatrix (K : ℝ) (A : Finset ι) :
    diagonal (fun σ ↦ Real.exp (K * walsh A σ)) * walshMatrix ι =
      walshMatrix ι * (Real.cosh K • 1 + Real.sinh K •
        ((symmDiff_left_involutive A).toPerm _).permMatrix ℝ) := by
  ext σ S
  have hperm : (walshMatrix ι * ((symmDiff_left_involutive A).toPerm _).permMatrix ℝ) σ S =
      walsh A σ * walsh S σ := by
    rw [walsh_mul_walsh, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, walshMatrix_apply, id,
      symmDiff_comm]
    rfl
  rw [diagonal_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, hperm, walshMatrix_apply, exp_mul_walsh, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **The in-layer weight of any spin-product interaction** `∑ b, K b * ∏_{i ∈ A b} σ i`, taken
over a list of bonds `b`, is in the Walsh basis the product of the one-bond matrices. The sets
`A b` are arbitrary: external fields, pair bonds in any dimension and multi-body terms. -/
theorem diagonal_exp_sum_mul_walshMatrix {β : Type*} (K : β → ℝ) (A : β → Finset ι) (l : List β) :
    diagonal (fun σ ↦ Real.exp (l.map fun b ↦ K b * walsh (A b) σ).sum) * walshMatrix ι =
      walshMatrix ι * (l.map fun b ↦ Real.cosh (K b) • 1 + Real.sinh (K b) •
        ((symmDiff_left_involutive (A b)).toPerm _).permMatrix ℝ).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Real.exp_add]
    rw [← diagonal_mul_diagonal, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      diagonal_exp_mul_walshMatrix, Matrix.mul_assoc]

/-- The coupling between two layers is diagonal in the Walsh basis. -/
theorem of_exp_mul_walshMatrix (h : ι → ℝ) :
    (of fun σ τ : ι → ℤˣ ↦ Real.exp (∑ i, h i * (σ i : ℝ) * (τ i : ℝ))) * walshMatrix ι =
      walshMatrix ι * diagonal fun S ↦
        (∏ i, 2 * Real.cosh (h i)) * ∏ i ∈ S, Real.tanh (h i) := by
  ext σ S
  have hsign : ∀ (i : ι) (f : ℝ → ℝ), (σ i = 1 ∨ σ i = -1) → f (h i * (σ i : ℝ)) =
      f (h i) ∨ f (h i * (σ i : ℝ)) = f (-h i) := by
    rintro i f (hi | hi) <;> simp [hi]
  have htanh : ∀ i, Real.tanh (h i * (σ i : ℝ)) = Real.tanh (h i) * (σ i : ℝ) := fun i ↦ by
    rcases Int.units_eq_one_or (σ i) with hi | hi <;> simp [hi, Real.tanh_neg]
  have hcosh : ∀ i, Real.cosh (h i * (σ i : ℝ)) = Real.cosh (h i) := fun i ↦ by
    rcases Int.units_eq_one_or (σ i) with hi | hi <;> simp [hi, Real.cosh_neg]
  have hsum := Real.sum_prod_units_mul_exp_sum_eq S fun i ↦ h i * (σ i : ℝ)
  have hlog : Real.exp (∑ i, Real.log (Real.cosh (h i))) = ∏ i, Real.cosh (h i) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ ↦ Real.exp_log (Real.cosh_pos _)
  simp only [htanh, hcosh, hlog, prod_mul_distrib] at hsum
  rw [Matrix.mul_apply, mul_diagonal, walshMatrix_apply]
  calc ∑ τ, (of fun σ τ : ι → ℤˣ ↦ Real.exp (∑ i, h i * (σ i : ℝ) * (τ i : ℝ))) σ τ *
        walshMatrix ι τ S
      = ∑ τ : ι → ℤˣ, (∏ i ∈ S, (τ i : ℝ)) * Real.exp (∑ i, (τ i : ℝ) * (h i * (σ i : ℝ))) := by
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [Matrix.of_apply, walshMatrix_apply, mul_comm, walsh]
        simp_rw [mul_comm ((τ _ : ℤ) : ℝ)]
    _ = _ := by
        rw [hsum, prod_mul_distrib, prod_const, card_univ, walsh]
        ring

/-- **The partition function of a layered Ising system in the Walsh basis.** Here `D` is the layer
weight in the Walsh basis; by `diagonal_exp_mul_walshMatrix` it is a product of one matrix for each
bond of the layer. -/
theorem sum_prod_exp_layered_eq (h : ι → ℝ) (w : (ι → ℤˣ) → ℝ) (D : Matrix (Finset ι) (Finset ι) ℝ)
    (hD : diagonal w * walshMatrix ι = walshMatrix ι * D) (m : ℕ) :
    ∑ s : Fin (m + 1) → ι → ℤˣ, (∏ y, w (s y)) *
        ∏ y : Fin m, Real.exp (∑ i, h i * (s y.castSucc i : ℝ) * (s y.succ i : ℝ)) =
      2 ^ Fintype.card ι * (Dᵀ * (diagonal (fun S ↦
        (∏ i, 2 * Real.cosh (h i)) * ∏ i ∈ S, Real.tanh (h i)) * D) ^ m) ∅ ∅ := by
  set L : Matrix (ι → ℤˣ) (ι → ℤˣ) ℝ :=
    of fun σ τ ↦ Real.exp (∑ i, h i * (σ i : ℝ) * (τ i : ℝ)) with hL
  set Λ : Matrix (Finset ι) (Finset ι) ℝ :=
    diagonal fun S ↦ (∏ i, 2 * Real.cosh (h i)) * ∏ i ∈ S, Real.tanh (h i) with hΛ
  -- the transfer matrix is intertwined with `Λ * D` by the characters
  have hstep : L * diagonal w * walshMatrix ι = walshMatrix ι * (Λ * D) := by
    rw [Matrix.mul_assoc, hD, ← Matrix.mul_assoc, of_exp_mul_walshMatrix, Matrix.mul_assoc]
  have hpow : ∀ k, (L * diagonal w) ^ k * walshMatrix ι = walshMatrix ι * (Λ * D) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have hone : walshMatrix ι *ᵥ Pi.single ∅ 1 = 1 := by
    ext σ
    simp [walsh]
  have hw : w = (walshMatrix ι * D) *ᵥ Pi.single ∅ 1 := by
    rw [← hD, ← mulVec_mulVec, hone]
    ext σ
    simp [mulVec_diagonal]
  have hpath := sum_mul_prod_mul_eq_dotProduct_pow_mulVec (L * diagonal w) w 1 m
  have hlhs : ∀ s : Fin (m + 1) → ι → ℤˣ, w (s 0) *
      (∏ y : Fin m, (L * diagonal w) (s y.castSucc) (s y.succ)) * (1 : (ι → ℤˣ) → ℝ) (s (Fin.last
        m))
        = (∏ y, w (s y)) * ∏ y : Fin m, L (s y.castSucc) (s y.succ) := fun s ↦ by
    simp only [mul_diagonal, prod_mul_distrib, Pi.one_apply, mul_one, Fin.prod_univ_succ (n := m)
      fun y ↦ w (s y)]
    ring
  rw [sum_congr rfl fun s _ ↦ hlhs s] at hpath
  simp only [hL, Matrix.of_apply] at hpath
  rw [hpath, ← hL, ← hone, mulVec_mulVec, hpow]
  conv_lhs => rw [hw]
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_mulVec, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (walshMatrix ι)ᵀ, walshMatrix_transpose_mul_self, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, vecMul_smul, smul_dotProduct, smul_eq_mul]
  rw [← dotProduct_mulVec, single_one_dotProduct, mulVec_single_one, col_apply]
  -- a diagonal entry does not see the transpose
  rw [← Matrix.transpose_apply (Dᵀ * (Λ * D) ^ m), transpose_mul, transpose_transpose]

/-- Multiplication by a function of the spins is a symmetric matrix in the Walsh basis. -/
theorem transpose_eq_of_diagonal_mul_walshMatrix {w : (ι → ℤˣ) → ℝ}
    {D : Matrix (Finset ι) (Finset ι) ℝ} (hD : diagonal w * walshMatrix ι = walshMatrix ι * D) :
    Dᵀ = D := by
  have h : (walshMatrix ι)ᵀ * diagonal w * walshMatrix ι = (2 : ℝ) ^ Fintype.card ι • D := by
    rw [Matrix.mul_assoc, hD, ← Matrix.mul_assoc, walshMatrix_transpose_mul_self, Matrix.smul_mul,
      Matrix.one_mul]
  have ht := congrArg transpose h
  rw [transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose, transpose_smul,
    ← Matrix.mul_assoc, h] at ht
  exact (smul_right_injective _ (pow_ne_zero _ (two_ne_zero' ℝ)) ht).symm

/-- **Layers coupled by a uniform nearest-neighbour bond `K`.** For any weight `w` inside a layer,
the partition function of `m + 1` layers is `2 ^ |ι| (2 cosh K) ^ (|ι| m)` times the vacuum entry
of `D (T D) ^ m`, where `T` weights a state `S` by `tanh K ^ |S|`. With `ι` a discrete torus this
is the cylinder of any dimension. -/
theorem sum_prod_exp_uniform_layered_eq (K : ℝ) (w : (ι → ℤˣ) → ℝ)
    (D : Matrix (Finset ι) (Finset ι) ℝ) (hD : diagonal w * walshMatrix ι = walshMatrix ι * D)
    (m : ℕ) :
    ∑ s : Fin (m + 1) → ι → ℤˣ, (∏ y, w (s y)) *
        ∏ y : Fin m, Real.exp (∑ i, K * (s y.castSucc i : ℝ) * (s y.succ i : ℝ)) =
      2 ^ Fintype.card ι * (2 * Real.cosh K) ^ (Fintype.card ι * m) *
        (D * (diagonal (fun S : Finset ι ↦ Real.tanh K ^ S.card) * D) ^ m) ∅ ∅ := by
  have hT : (diagonal fun S : Finset ι ↦
        (∏ _i : ι, 2 * Real.cosh K) * ∏ _i ∈ S, Real.tanh K) =
      (2 * Real.cosh K) ^ Fintype.card ι • diagonal fun S : Finset ι ↦ Real.tanh K ^ S.card := by
    simp only [prod_const, card_univ, ← diagonal_smul, Pi.smul_def, smul_eq_mul]
  rw [sum_prod_exp_layered_eq (fun _ ↦ K) w D hD, transpose_eq_of_diagonal_mul_walshMatrix hD, hT,
    Matrix.smul_mul, smul_pow, Matrix.mul_smul, ← pow_mul, Matrix.smul_apply, smul_eq_mul,
    mul_assoc]

end ProbabilityTheory
