/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LogDet
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Gaussian process regression as a function of the kernel

Fix a ridge `c > 0` and targets `Y`, and let the kernel `t : B → B → ℝ` on a batch `B` vary. Train
and test points are given by maps `e₁ : p → B` and `e₂ : q → B`. With `A = t(e₁, e₁)`,
`R = t(e₁, e₂)` and `Γ = A + c`, the posterior mean is `Rᵀ Γ⁻¹ Y` and, up to a constant, the
marginal likelihood is `det Γ ^ (-|o| / 2) exp(-tr(Yᵀ Γ⁻¹ Y) / (2 σ²))`. This file gives their
derivatives in the kernel, their bounds on positive semidefinite kernels, and the contraction of
the mean's Hessian with a Wishart covariance. These are standard matrix calculus identities.

## Main results

* `Matrix.fderiv_regression_mean`, `Matrix.fderiv_fderiv_regression_mean`
* `Matrix.fderiv_regression_likelihood`
* `Matrix.sum_mul_wishart_mul_apply`
-/

public section

open Filter
open scoped Topology Matrix

namespace Matrix

variable {l m n : Type*} [Fintype m]

section Regression

variable {B p q o : Type*} [Fintype B] [Fintype p] [DecidableEq p] [Fintype o]
  (e₁ : p → B) (e₂ : q → B) (Y : Matrix p o ℝ) {c : ℝ} {t : B → B → ℝ}

omit [Fintype p] in
/-- The regularized train kernel is a smooth function of the kernel. -/
theorem contDiffAt_submatrix_add_smul_one_apply (c : ℝ) (t : B → B → ℝ) (x y : p) :
    ContDiffAt ℝ 2 (fun s : B → B → ℝ => ((Matrix.of s).submatrix e₁ e₁ + c • 1) x y) t := by
  simp only [Matrix.add_apply, submatrix_apply, of_apply]
  exact (contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id (e₁ x)) (e₁ y)).add contDiffAt_const

omit [Fintype B] [Fintype p] [DecidableEq p] in
private lemma hasDerivAt_line_apply (u : B → B → ℝ) (a b : B) :
    HasDerivAt (fun s : ℝ => (t + s • u) a b) (u a b) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u a b)).const_add (t a b)

omit [Fintype B] [Fintype p] in
private lemma hasDerivWithinAt_submatrix_line_apply (u : B → B → ℝ) (x y : p) :
    HasDerivWithinAt (fun s : ℝ => ((Matrix.of (t + s • u)).submatrix e₁ e₁ + c • 1) x y)
      ((Matrix.of u).submatrix e₁ e₁ x y) Set.univ 0 := by
  simp only [Matrix.add_apply, submatrix_apply, of_apply]
  exact ((hasDerivAt_line_apply u (e₁ x) (e₁ y)).add_const _).hasDerivWithinAt

omit [Fintype B] in
/-- The entries of the resolvent along a line of kernels. -/
theorem hasDerivAt_inv_submatrix_apply (u : B → B → ℝ)
    (ht : IsUnit ((Matrix.of t).submatrix e₁ e₁ + c • 1).det) (x y : p) :
    HasDerivAt (fun s : ℝ => ((Matrix.of (t + s • u)).submatrix e₁ e₁ + c • 1)⁻¹ x y)
      ((-(((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * (Matrix.of u).submatrix e₁ e₁
        * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹) : Matrix p p ℝ) x y) 0 := by
  have h := hasDerivWithinAt_inv_of_entries (hasDerivWithinAt_submatrix_line_apply e₁ u)
    (by rwa [zero_smul, add_zero]) x y
  rw [zero_smul, add_zero] at h
  exact h.hasDerivAt univ_mem

omit [Fintype B] [Fintype p] in
private lemma continuous_submatrix_add_smul_one (c : ℝ) :
    Continuous fun s : B → B → ℝ => (Matrix.of s).submatrix e₁ e₁ + c • 1 := by
  refine continuous_matrix fun i k => ?_
  simp only [Matrix.add_apply, submatrix_apply, of_apply]
  fun_prop

omit [Fintype B] in
/-- The resolvent of the train kernel is measurable in the kernel. -/
theorem measurable_inv_submatrix_add_smul_one_apply [Finite B] (c : ℝ) (x y : p) :
    Measurable fun s : B → B → ℝ => ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ x y := by
  have h := continuous_submatrix_add_smul_one e₁ c
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact h.matrix_det.measurable.inv.mul (h.matrix_adjugate.matrix_elem x y).measurable

variable [DecidableEq B]

omit [Fintype o] [Fintype B] [DecidableEq B] in
/-- The posterior mean is measurable in the kernel. -/
theorem measurable_regression_mean [Finite B] (c : ℝ) (μ : q) (j : o) :
    Measurable fun s : B → B → ℝ => ((Matrix.of s).submatrix e₂ e₁
      * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j := by
  simp only [Matrix.mul_apply, submatrix_apply, of_apply]
  have h := measurable_inv_submatrix_add_smul_one_apply e₁ c
  exact Finset.measurable_sum _ fun y _ => (Finset.measurable_sum _ fun x _ =>
    (by fun_prop : Measurable fun s : B → B → ℝ => s (e₂ μ) (e₁ x)).mul (h x y)).mul_const _

omit [Fintype B] [DecidableEq B] in
/-- The posterior covariance is measurable in the kernel. -/
theorem measurable_regression_covariance [Finite B] (c : ℝ) (μ ν : q) :
    Measurable fun s : B → B → ℝ => ((Matrix.of s).submatrix e₂ e₂
      - (Matrix.of s).submatrix e₂ e₁ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹
        * (Matrix.of s).submatrix e₁ e₂) μ ν := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, of_apply]
  have h := measurable_inv_submatrix_add_smul_one_apply e₁ c
  refine (by fun_prop : Measurable fun s : B → B → ℝ => s (e₂ μ) (e₂ ν)).sub
    (Finset.measurable_sum _ fun y _ => (Finset.measurable_sum _ fun x _ =>
      (by fun_prop : Measurable fun s : B → B → ℝ => s (e₂ μ) (e₁ x)).mul (h x y)).mul
        (by fun_prop : Measurable fun s : B → B → ℝ => s (e₁ y) (e₂ ν)))

omit [Fintype B] [DecidableEq B] in
/-- The marginal likelihood is measurable in the kernel. -/
theorem measurable_regression_likelihood [Finite B] (c n σ2 : ℝ) :
    Measurable fun s : B → B → ℝ => ((Matrix.of s).submatrix e₁ e₁ + c • 1).det ^ (-n / 2)
      * Real.exp (-(Yᵀ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2)) := by
  have h := continuous_submatrix_add_smul_one e₁ c
  refine (h.matrix_det.measurable.pow_const _).mul
    (Real.measurable_exp.comp (Measurable.div_const (Measurable.neg ?_) _))
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun y _ =>
    (Finset.measurable_sum _ fun x _ => ?_).mul_const _
  exact (measurable_inv_submatrix_add_smul_one_apply e₁ c x y).const_mul _

omit [Fintype o] [DecidableEq B] in
/-- The posterior mean is a `C²` function of the kernel. -/
theorem contDiffAt_regression_mean (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (μ : q) (j : o) :
    ContDiffAt ℝ 2 (fun s : B → B → ℝ => ((Matrix.of s).submatrix e₂ e₁
      * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) t := by
  simp only [Matrix.mul_apply, submatrix_apply, of_apply]
  refine ContDiffAt.sum fun y _ => (ContDiffAt.sum fun x _ => ?_).mul contDiffAt_const
  exact (contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id (e₂ μ)) (e₁ x)).mul
    (ContDiffAt.matrix_inv_apply
      (fun i k => contDiffAt_submatrix_add_smul_one_apply e₁ c t i k) ht x y)

omit [Fintype o] [DecidableEq B] in
/-- The posterior covariance is a `C²` function of the kernel. -/
theorem contDiffAt_regression_covariance
    (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0) (μ ν : q) :
    ContDiffAt ℝ 2 (fun s : B → B → ℝ => ((Matrix.of s).submatrix e₂ e₂
      - (Matrix.of s).submatrix e₂ e₁ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹
        * (Matrix.of s).submatrix e₁ e₂) μ ν) t := by
  have h : ∀ a b, ContDiffAt ℝ 2 (fun s : B → B → ℝ => s a b) t := fun a b =>
    contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, of_apply]
  refine (h _ _).sub (ContDiffAt.sum fun y _ => (ContDiffAt.sum fun x _ => ?_).mul (h _ _))
  exact (h _ _).mul (ContDiffAt.matrix_inv_apply
    (fun i k => contDiffAt_submatrix_add_smul_one_apply e₁ c t i k) ht x y)

omit [Fintype B] [DecidableEq B] [Fintype p] [DecidableEq p] in
private lemma hasDerivWithinAt_block {ι κ : Type*} (f : ι → B) (g : κ → B) (u : B → B → ℝ)
    (x : ι) (y : κ) :
    HasDerivWithinAt (fun s : ℝ => (Matrix.of (t + s • u)).submatrix f g x y)
      ((Matrix.of u).submatrix f g x y) Set.univ 0 :=
  (hasDerivAt_line_apply u (f x) (g y)).hasDerivWithinAt

omit [Fintype B] [DecidableEq B] in
private lemma hasDerivWithinAt_inv_block (u : B → B → ℝ)
    (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0) (x y : p) :
    HasDerivWithinAt (fun s : ℝ => ((Matrix.of (t + s • u)).submatrix e₁ e₁ + c • 1)⁻¹ x y)
      ((-(((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * (Matrix.of u).submatrix e₁ e₁
        * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹) : Matrix p p ℝ) x y) Set.univ 0 :=
  (hasDerivAt_inv_submatrix_apply e₁ u (isUnit_iff_ne_zero.2 ht) x y).hasDerivWithinAt

/-- The derivative along a line of `E_test - t(test, train) Γ⁻¹ E_train`, where `E` denotes the
coordinate inclusions, is `-(it) u G` with `G = E_train Γ⁻¹ E_trainᵀ`. -/
private lemma hasDerivAt_left_residual_apply (u : B → B → ℝ)
    (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0) (μ : q) (b : B) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let P := fun s : B → B → ℝ => (1 : Matrix B B ℝ).submatrix e₂ id
      - (Matrix.of s).submatrix e₂ e₁ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * E₁ᵀ
    HasDerivAt (fun s : ℝ => P (t + s • u) μ b)
      ((-(P t * Matrix.of u * (E₁ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * E₁ᵀ)) :
        Matrix q B ℝ) μ b) 0 := by
  intro E₁ P
  have h := hasDerivWithinAt_mul_of_entries (hasDerivWithinAt_mul_of_entries
    (hasDerivWithinAt_block (t := t) e₂ e₁ u) (hasDerivWithinAt_inv_block e₁ u ht))
    (B := fun _ => E₁ᵀ) (B' := 0) (fun _ _ => hasDerivWithinAt_const _ _ _) μ b
  have h' := (h.hasDerivAt univ_mem).const_sub ((1 : Matrix B B ℝ).submatrix e₂ id μ b)
  refine h'.congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.mul_zero, Matrix.neg_apply]
  congr 2
  have hE : E₁ᵀ = (1 : Matrix B B ℝ).submatrix e₁ id := by
    rw [transpose_submatrix, transpose_one]
  have hU : (Matrix.of u).submatrix e₂ e₁
      = (1 : Matrix B B ℝ).submatrix e₂ id * Matrix.of u * E₁ :=
    by rw [submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  have hA : (Matrix.of u).submatrix e₁ e₁ = E₁ᵀ * Matrix.of u * E₁ := by
    rw [hE, submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  simp only [P, hU, hA, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]

/-- The derivative along a line of `E_test - E_train Γ⁻¹ t(train, test)` is `-G u (it)`. -/
private lemma hasDerivAt_right_residual_apply (u : B → B → ℝ)
    (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0) (b : B) (ν : q) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let P := fun s : B → B → ℝ => (1 : Matrix B B ℝ).submatrix id e₂
      - E₁ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * (Matrix.of s).submatrix e₁ e₂
    HasDerivAt (fun s : ℝ => P (t + s • u) b ν)
      ((-(E₁ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * E₁ᵀ * Matrix.of u * P t) :
        Matrix B q ℝ) b ν) 0 := by
  intro E₁ P
  have h := hasDerivWithinAt_mul_of_entries (hasDerivWithinAt_mul_of_entries
    (A := fun _ => E₁) (A' := 0) (fun _ _ => hasDerivWithinAt_const _ _ _)
    (hasDerivWithinAt_inv_block e₁ u ht)) (hasDerivWithinAt_block (t := t) e₁ e₂ u) b ν
  have h' := (h.hasDerivAt univ_mem).const_sub ((1 : Matrix B B ℝ).submatrix id e₂ b ν)
  refine h'.congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.zero_mul, zero_add, Matrix.neg_apply]
  congr 2
  have hE : E₁ᵀ = (1 : Matrix B B ℝ).submatrix e₁ id := by
    rw [transpose_submatrix, transpose_one]
  have hU : (Matrix.of u).submatrix e₁ e₂
      = E₁ᵀ * Matrix.of u * (1 : Matrix B B ℝ).submatrix id e₂ := by
    rw [hE, submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  have hA : (Matrix.of u).submatrix e₁ e₁ = E₁ᵀ * Matrix.of u * E₁ := by
    rw [hE, submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  simp only [P, hU, hA, sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.add_apply, Matrix.neg_apply]
  exact add_comm _ _

omit [Fintype o] in
/-- **The derivative of the posterior mean** in the kernel is a sandwich of the direction. -/
theorem fderiv_regression_mean (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (u : B → B → ℝ) (μ : q) (j : o) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let Γi := ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
    let P := (1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of t).submatrix e₂ e₁ * Γi * E₁ᵀ
    fderiv ℝ (fun s : B → B → ℝ => ((Matrix.of s).submatrix e₂ e₁
        * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) t u
      = (P * Matrix.of u * (E₁ * Γi * Y)) μ j := by
  intro E₁ Γi P
  refine (((contDiffAt_regression_mean e₁ e₂ Y ht μ j).differentiableAt
    (by norm_num)).hasFDerivAt.hasLineDerivAt u).unique ?_
  have h := hasDerivWithinAt_mul_of_entries (hasDerivWithinAt_mul_of_entries
    (hasDerivWithinAt_block (t := t) e₂ e₁ u) (hasDerivWithinAt_inv_block e₁ u ht))
    (B := fun _ => Y) (B' := 0) (fun _ _ => hasDerivWithinAt_const _ _ _) μ j
  refine (h.hasDerivAt univ_mem).congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.mul_zero]
  have hE : E₁ᵀ = (1 : Matrix B B ℝ).submatrix e₁ id := by
    rw [transpose_submatrix, transpose_one]
  have hU : (Matrix.of u).submatrix e₂ e₁
      = (1 : Matrix B B ℝ).submatrix e₂ id * Matrix.of u * E₁ :=
    by rw [submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  have hA : (Matrix.of u).submatrix e₁ e₁ = E₁ᵀ * Matrix.of u * E₁ := by
    rw [hE, submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  refine congrFun (congrFun ?_ μ) j
  simp only [P, Γi, hU, hA, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]
  rfl

omit [Fintype o] in
/-- **The derivative of the posterior covariance** in the kernel is a sandwich of the
direction. -/
theorem fderiv_regression_covariance (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (u : B → B → ℝ) (μ ν : q) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let Γi := ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
    let P := (1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of t).submatrix e₂ e₁ * Γi * E₁ᵀ
    let P' := (1 : Matrix B B ℝ).submatrix id e₂ - E₁ * Γi * (Matrix.of t).submatrix e₁ e₂
    fderiv ℝ (fun s : B → B → ℝ => ((Matrix.of s).submatrix e₂ e₂
        - (Matrix.of s).submatrix e₂ e₁ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹
          * (Matrix.of s).submatrix e₁ e₂) μ ν) t u
      = (P * Matrix.of u * P') μ ν := by
  intro E₁ Γi P P'
  refine (((contDiffAt_regression_covariance e₁ e₂ ht μ ν).differentiableAt
    (by norm_num)).hasFDerivAt.hasLineDerivAt u).unique ?_
  have h := hasDerivWithinAt_mul_of_entries (hasDerivWithinAt_mul_of_entries
    (hasDerivWithinAt_block (t := t) e₂ e₁ u) (hasDerivWithinAt_inv_block e₁ u ht))
    (hasDerivWithinAt_block (t := t) e₁ e₂ u) μ ν
  refine ((hasDerivAt_line_apply u (e₂ μ) (e₂ ν)).sub (h.hasDerivAt univ_mem)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  have hE : E₁ᵀ = (1 : Matrix B B ℝ).submatrix e₁ id := by
    rw [transpose_submatrix, transpose_one]
  have hT : (Matrix.of u).submatrix e₂ e₂ = (1 : Matrix B B ℝ).submatrix e₂ id * Matrix.of u
      * (1 : Matrix B B ℝ).submatrix id e₂ := by rw [submatrix_mul_mul_submatrix, Matrix.one_mul,
        Matrix.mul_one]
  have hU : (Matrix.of u).submatrix e₂ e₁
      = (1 : Matrix B B ℝ).submatrix e₂ id * Matrix.of u * E₁ :=
    by rw [submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  have hV : (Matrix.of u).submatrix e₁ e₂
      = E₁ᵀ * Matrix.of u * (1 : Matrix B B ℝ).submatrix id e₂ := by
    rw [hE, submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  have hA : (Matrix.of u).submatrix e₁ e₁ = E₁ᵀ * Matrix.of u * E₁ := by
    rw [hE, submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  change (Matrix.of u).submatrix e₂ e₂ μ ν - _ = _
  rw [← Matrix.sub_apply]
  refine congrFun (congrFun ?_ μ) ν
  simp only [P, P', Γi, hT, hU, hV, hA, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- The second derivative of a function whose derivative is a sandwich `P(t) u Z(t)`, when
`Z` moves by `-G u Z`. -/
private lemma fderiv_fderiv_of_sandwich {n : Type*} {f : (B → B → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f t) (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (Z : (B → B → ℝ) → Matrix B n ℝ) (v u : B → B → ℝ) (μ : q) (j : n)
    (hf' : ∀ s : B → B → ℝ, ((Matrix.of s).submatrix e₁ e₁ + c • 1).det ≠ 0 →
      fderiv ℝ f s u = (((1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of s).submatrix e₂ e₁
        * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * ((1 : Matrix B B ℝ).submatrix id e₁)ᵀ)
        * Matrix.of u * Z s) μ j)
    (hZ : ∀ b, HasDerivAt (fun s : ℝ => Z (t + s • v) b j)
      ((-((1 : Matrix B B ℝ).submatrix id e₁ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
        * ((1 : Matrix B B ℝ).submatrix id e₁)ᵀ * Matrix.of v * Z t) : Matrix B n ℝ) b j) 0) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let Γi := ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
    let P := (1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of t).submatrix e₂ e₁ * Γi * E₁ᵀ
    fderiv ℝ (fderiv ℝ f) t v u
      = -(P * Matrix.of v * (E₁ * Γi * E₁ᵀ) * Matrix.of u * Z t
        + P * Matrix.of u * (E₁ * Γi * E₁ᵀ) * Matrix.of v * Z t) μ j := by
  intro E₁ Γi P
  have hD : DifferentiableAt ℝ (fderiv ℝ f) t :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fderiv ℝ f) t v u = fderiv ℝ (fun s => fderiv ℝ f s u) t v := by
    rw [fderiv_clm_apply hD (differentiableAt_const u)]
    simp
  rw [h1]
  refine ((hD.clm_apply (differentiableAt_const u)).hasFDerivAt.hasLineDerivAt v).unique ?_
  have hdet : ∀ᶠ s in 𝓝 t, ((Matrix.of s).submatrix e₁ e₁ + c • 1).det ≠ 0 :=
    (ContDiffAt.matrix_det fun i k =>
      contDiffAt_submatrix_add_smul_one_apply e₁ c t i k).continuousAt.eventually_ne ht
  have hc : Tendsto (fun s : ℝ => t + s • v) (𝓝 0) (𝓝 t) :=
    Continuous.tendsto' (by fun_prop) _ _ (by rw [zero_smul, add_zero])
  have h := hasDerivWithinAt_mul_of_entries (s := Set.univ) (t := (0 : ℝ))
    (fun a b => hasDerivWithinAt_mul_of_entries
      (B := fun _ => Matrix.of u) (B' := 0)
      (fun a b => (hasDerivAt_left_residual_apply e₁ e₂ v ht a b).hasDerivWithinAt)
      (fun _ _ => hasDerivWithinAt_const _ _ _) a b)
    (fun b k => show HasDerivWithinAt (fun s : ℝ => Z (t + s • v) b j) _ _ _ from
      (hZ b).hasDerivWithinAt) μ j
  refine ((h.hasDerivAt univ_mem).congr_of_eventuallyEq
    ((hc.eventually hdet).mono fun s hs => hf' _ hs)).congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.mul_zero]
  -- only the column `j` of `Z` enters the column `j` of the products
  change (-(P * Matrix.of v * (E₁ * Γi * E₁ᵀ)) * Matrix.of u * Z t
    + P * Matrix.of u * -(E₁ * Γi * E₁ᵀ * Matrix.of v * Z t)) μ j = _
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  simp only [Matrix.neg_apply, Matrix.add_apply, neg_add]

omit [Fintype o] in
/-- **The Hessian of the posterior mean** in the kernel. -/
theorem fderiv_fderiv_regression_mean (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (v u : B → B → ℝ) (μ : q) (j : o) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let Γi := ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
    let P := (1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of t).submatrix e₂ e₁ * Γi * E₁ᵀ
    let Z := E₁ * Γi * Y
    fderiv ℝ (fderiv ℝ fun s : B → B → ℝ => ((Matrix.of s).submatrix e₂ e₁
        * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) t v u
      = -(P * Matrix.of v * (E₁ * Γi * E₁ᵀ) * Matrix.of u * Z
        + P * Matrix.of u * (E₁ * Γi * E₁ᵀ) * Matrix.of v * Z) μ j := by
  intro E₁ Γi P Z
  refine fderiv_fderiv_of_sandwich e₁ e₂ (contDiffAt_regression_mean e₁ e₂ Y ht μ j) ht
    (fun s => E₁ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) v u μ j
    (fun s hs => fderiv_regression_mean e₁ e₂ Y hs u μ j) fun b => ?_
  have h := hasDerivWithinAt_mul_of_entries (hasDerivWithinAt_mul_of_entries
    (A := fun _ => E₁) (A' := 0) (fun _ _ => hasDerivWithinAt_const _ _ _)
    (hasDerivWithinAt_inv_block e₁ v ht)) (B := fun _ => Y) (B' := 0)
    (fun _ _ => hasDerivWithinAt_const _ _ _) b j
  refine (h.hasDerivAt univ_mem).congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_zero]
  have hA : (Matrix.of v).submatrix e₁ e₁ = E₁ᵀ * Matrix.of v * E₁ := by
    rw [show E₁ᵀ = (1 : Matrix B B ℝ).submatrix e₁ id by
      rw [transpose_submatrix, transpose_one], submatrix_mul_mul_submatrix, Matrix.one_mul,
        Matrix.mul_one]
  refine congrFun (congrFun (?_ : _ = -(E₁ * Γi * E₁ᵀ * Matrix.of v * Z)) b) j
  change E₁ * -(Γi * (Matrix.of v).submatrix e₁ e₁ * Γi) * Y = _
  simp only [Z, hA, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

omit [Fintype o] in
/-- **The Hessian of the posterior covariance** in the kernel. -/
theorem fderiv_fderiv_regression_covariance
    (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0) (v u : B → B → ℝ) (μ ν : q) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let Γi := ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
    let P := (1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of t).submatrix e₂ e₁ * Γi * E₁ᵀ
    let P' := (1 : Matrix B B ℝ).submatrix id e₂ - E₁ * Γi * (Matrix.of t).submatrix e₁ e₂
    fderiv ℝ (fderiv ℝ fun s : B → B → ℝ => ((Matrix.of s).submatrix e₂ e₂
        - (Matrix.of s).submatrix e₂ e₁ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹
          * (Matrix.of s).submatrix e₁ e₂) μ ν) t v u
      = -(P * Matrix.of v * (E₁ * Γi * E₁ᵀ) * Matrix.of u * P'
        + P * Matrix.of u * (E₁ * Γi * E₁ᵀ) * Matrix.of v * P') μ ν := by
  intro E₁ Γi P P'
  exact fderiv_fderiv_of_sandwich e₁ e₂ (contDiffAt_regression_covariance e₁ e₂ ht μ ν) ht
    (fun s => (1 : Matrix B B ℝ).submatrix id e₂
      - E₁ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * (Matrix.of s).submatrix e₁ e₂) v u μ ν
    (fun s hs => fderiv_regression_covariance e₁ e₂ hs u μ ν)
    fun b => hasDerivAt_right_residual_apply e₁ e₂ v ht b ν

variable {σ2 : ℝ}

omit [DecidableEq p] in
private lemma trace_resolvent_identity (Γi U : Matrix p p ℝ) (σ2 n : ℝ) :
    n * -(Γi * U).trace / 2 + (Yᵀ * (Γi * U * Γi) * Y).trace / (2 * σ2)
      = (U * (σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - n • Γi)).trace / 2 := by
  have h : (Yᵀ * (Γi * U * Γi) * Y).trace = (U * (Γi * Y * Yᵀ * Γi)).trace := by
    rw [show Yᵀ * (Γi * U * Γi) * Y = (Yᵀ * Γi) * (U * (Γi * Y)) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_smul, trace_smul, h,
    trace_mul_comm Γi]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq B] in
/-- **The derivative of the marginal likelihood** in the kernel. -/
theorem fderiv_regression_likelihood (ht : 0 < ((Matrix.of t).submatrix e₁ e₁ + c • 1).det)
    (u : B → B → ℝ) (n : ℝ) :
    let w := fun s : B → B → ℝ => ((Matrix.of s).submatrix e₁ e₁ + c • 1).det ^ (-n / 2)
      * Real.exp (-(Yᵀ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2))
    let Γi := ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
    ContDiffAt ℝ 2 w t ∧ fderiv ℝ w t u = w t * (((Matrix.of u).submatrix e₁ e₁
      * (σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - n • Γi)).trace / 2) := by
  intro w Γi
  have hsmooth : ContDiffAt ℝ 2 w t := by
    refine ((ContDiffAt.matrix_det fun i k =>
      contDiffAt_submatrix_add_smul_one_apply e₁ c t i k).rpow_const_of_ne ht.ne').mul
      (ContDiffAt.exp (ContDiffAt.div_const (ContDiffAt.neg ?_) _))
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
    refine ContDiffAt.sum fun j _ => ContDiffAt.sum fun y _ =>
      (ContDiffAt.sum fun x _ => contDiffAt_const.mul (ContDiffAt.matrix_inv_apply
        (fun i k => contDiffAt_submatrix_add_smul_one_apply e₁ c t i k) ht.ne' x y)).mul
        contDiffAt_const
  refine ⟨hsmooth, ((hsmooth.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt u).unique
    ?_⟩
  have hdet : HasDerivAt (fun s : ℝ => ((Matrix.of (t + s • u)).submatrix e₁ e₁ + c • 1).det)
      (((Matrix.of t).submatrix e₁ e₁ + c • 1).det
        * (Γi * (Matrix.of u).submatrix e₁ e₁).trace) 0 := by
    have h := hasDerivWithinAt_det_of_entries (hasDerivWithinAt_submatrix_line_apply
      (t := t) (c := c) e₁ u) (by rw [zero_smul, add_zero]; exact isUnit_iff_ne_zero.2 ht.ne')
    rw [zero_smul, add_zero] at h
    exact h.hasDerivAt univ_mem
  have hY : ∀ i k, HasDerivWithinAt (fun _ : ℝ => Y i k) ((0 : Matrix p o ℝ) i k) Set.univ 0 :=
    fun i k => hasDerivWithinAt_const _ _ _
  have hYt : ∀ i k, HasDerivWithinAt (fun _ : ℝ => Yᵀ i k) ((0 : Matrix o p ℝ) i k) Set.univ 0 :=
    fun i k => hasDerivWithinAt_const _ _ _
  have hi := fun i k =>
    (hasDerivAt_inv_submatrix_apply e₁ u (isUnit_iff_ne_zero.2 ht.ne') i k).hasDerivWithinAt
      (s := Set.univ)
  have htr := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivWithinAt_mul_of_entries
    (hasDerivWithinAt_mul_of_entries hYt hi) hY j j).hasDerivAt univ_mem
  have h := (hdet.rpow_const (p := -n / 2) (Or.inl (by rw [zero_smul, add_zero]; exact ht.ne'))).mul
    ((htr.neg.div_const (2 * σ2)).exp)
  refine h.congr_deriv ?_
  have hneg : ∀ Z : Matrix o o ℝ, ∑ j, (-Z) j j = -Z.trace := fun Z => by
    simp [Matrix.trace]
  have hpow : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det
      * ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ^ (-n / 2 - 1)
      = ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ^ (-n / 2) := by
    rw [Real.rpow_sub_one ht.ne']
    field_simp
  have htrace : ∀ Z : Matrix o o ℝ, ∑ j, Z j j = Z.trace := fun _ => rfl
  simp only [Pi.neg_apply, zero_smul, add_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, hneg, htrace, w]
  rw [← trace_resolvent_identity Y Γi _ σ2 n, ← hpow]
  ring

omit [Fintype B] [DecidableEq B] in
/-- On a positive semidefinite kernel the marginal likelihood is bounded. -/
theorem norm_regression_likelihood_le (hc : 0 < c) (ht : (Matrix.of t).PosSemidef) {n : ℝ}
    (hn : 0 ≤ n) (hσ : 0 ≤ σ2) :
    ‖((Matrix.of t).submatrix e₁ e₁ + c • 1).det ^ (-n / 2)
      * Real.exp (-(Yᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2))‖
      ≤ (c ^ Fintype.card p) ^ (-n / 2) := by
  have hA := ht.submatrix e₁
  have hdet : c ^ Fintype.card p ≤ ((Matrix.of t).submatrix e₁ e₁ + c • 1).det := by
    rw [hA.isHermitian.det_add_smul_one, ← Finset.card_univ, ← Finset.prod_const]
    gcongr with i
    refine le_add_of_nonneg_left ?_
    exact_mod_cast hA.eigenvalues_nonneg i
  have htr : 0 ≤ (Yᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace := by
    have h := (hA.posDef_add_smul_one hc).inv.posSemidef.conjTranspose_mul_mul_same Y
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.trace_nonneg
  have hpos : 0 < c ^ Fintype.card p := pow_pos hc _
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hpos.le.trans hdet) _), Real.norm_eq_abs,
    Real.abs_exp]
  refine (mul_le_of_le_one_right (Real.rpow_nonneg (hpos.le.trans hdet) _)
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 htr)
      (by positivity)))).trans (Real.rpow_le_rpow_of_nonpos hpos hdet (by linarith))

omit [Fintype o] [DecidableEq B] in
/-- On a positive semidefinite kernel the posterior mean grows at most linearly in the test
kernel. -/
theorem norm_regression_mean_le (hc : 0 < c) (ht : (Matrix.of t).PosSemidef) (μ : q) (j : o) :
    ‖((Matrix.of t).submatrix e₂ e₁ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j‖
      ≤ c⁻¹ * (Fintype.card p * √(Y.col j ⬝ᵥ Y.col j)) * ‖t‖ := by
  have hsymm : (Matrix.of t).submatrix e₂ e₁ = ((Matrix.of t).submatrix e₁ e₂)ᵀ := by
    rw [transpose_submatrix]
    congr 1
    exact ht.isHermitian.isSymm.eq.symm
  rw [hsymm]
  set R := (Matrix.of t).submatrix e₁ e₂
  have h : (Rᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j
      = R.col μ ⬝ᵥ (((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ *ᵥ Y.col j) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have hR : √(R.col μ ⬝ᵥ R.col μ) ≤ Fintype.card p * ‖t‖ := by
    have hentry : ∀ x, |t (e₁ x) (e₂ μ)| ≤ ‖t‖ := fun x =>
      (norm_le_pi_norm (t (e₁ x)) (e₂ μ)).trans (norm_le_pi_norm t (e₁ x))
    rw [Real.sqrt_le_left (by positivity)]
    calc R.col μ ⬝ᵥ R.col μ ≤ ∑ _x : p, ‖t‖ ^ 2 := Finset.sum_le_sum fun x _ => by
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry x) 2
      _ = Fintype.card p * ‖t‖ ^ 2 := by simp
      _ ≤ (Fintype.card p * ‖t‖) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.le_self_pow two_ne_zero _) (sq_nonneg _)
  open scoped Matrix.Norms.L2Operator in
  have h1 := abs_dotProduct_mulVec_le (((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹) (R.col μ)
    (Y.col j)
  open scoped Matrix.Norms.L2Operator in
  have h2 := (ht.submatrix e₁).l2_opNorm_inv_add_smul_one_le hc
  rw [h, Real.norm_eq_abs]
  refine h1.trans ?_
  refine (mul_le_mul h2 (mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _))
    (by positivity) (inv_nonneg.2 hc.le)).trans_eq ?_
  ring

omit [Fintype B] [Fintype o] [DecidableEq B] in
/-- On a positive semidefinite kernel the posterior covariance grows at most quadratically. -/
theorem norm_regression_covariance_le [Fintype B] (hc : 0 < c) (ht : (Matrix.of t).PosSemidef)
    (μ ν : q) :
    ‖((Matrix.of t).submatrix e₂ e₂ - (Matrix.of t).submatrix e₂ e₁
        * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * (Matrix.of t).submatrix e₁ e₂) μ ν‖
      ≤ ‖t‖ + c⁻¹ * Fintype.card p ^ 2 * ‖t‖ ^ 2 := by
  have hentry : ∀ a b, ‖t a b‖ ≤ ‖t‖ := fun a b =>
    (norm_le_pi_norm (t a) b).trans (norm_le_pi_norm t a)
  refine (norm_sub_le _ _).trans (add_le_add (hentry _ _) ?_)
  refine (norm_regression_mean_le e₁ e₂ ((Matrix.of t).submatrix e₁ e₂) hc ht μ ν).trans ?_
  have hcol : √(((Matrix.of t).submatrix e₁ e₂).col ν ⬝ᵥ ((Matrix.of t).submatrix e₁ e₂).col ν)
      ≤ Fintype.card p * ‖t‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h : ((Matrix.of t).submatrix e₁ e₂).col ν ⬝ᵥ ((Matrix.of t).submatrix e₁ e₂).col ν
        ≤ Fintype.card p * ‖t‖ ^ 2 := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (‖t‖ ^ 2) fun x _ => ?_).trans_eq
        (by rw [Finset.card_univ, nsmul_eq_mul])
      change t (e₁ x) (e₂ ν) * t (e₁ x) (e₂ ν) ≤ ‖t‖ ^ 2
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry _ _) 2
    refine h.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Nat.le_self_pow two_ne_zero (Fintype.card p)
  calc _ ≤ c⁻¹ * (Fintype.card p * (Fintype.card p * ‖t‖)) * ‖t‖ := by gcongr
    _ = _ := by ring

end Regression

end Matrix
