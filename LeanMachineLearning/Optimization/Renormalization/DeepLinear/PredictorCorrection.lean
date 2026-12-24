/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDeriv.GaussianProcessRegression
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedCovariance

/-!
# The first order correction to the predictor of a deep linear network

For a fully connected deep linear network in the Bayesian regression setting, with train and test
points `e₁ : p → B` and `e₂ : q → B` of a batch `B`, hidden widths of order `r` and
`r / n_ℓ → α_ℓ`, the posterior mean predictor on the test points differs from its infinite width
value `Rᵀ Γ⁻¹ Y` by

`-(c s / r) Rᵀ Γ⁻¹ (Γ⁻¹ A + tr (Γ⁻¹ A) - Q A) Γ⁻¹ Y + o(1/r)`,

where `A` and `R` are the train and train-test blocks of the infinite width kernel, `Γ = A + c`,
`s = ∑ α_ℓ`, `c` is the ratio of the noise variance to the readout variance `σ²` and
`Q = σ⁻² Γ⁻¹ Y Yᵀ Γ⁻¹ - n_out Γ⁻¹`. This is (D.236)-(D.237) of the thesis of Zavatone-Veth. No
invertibility of the input Gram matrix is needed.

## Main results

* `NeuralNetwork.DeepLinear.tendsto_mul_reweighted_predictor_sub`
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal

namespace NeuralNetwork.DeepLinear

variable {B p q o : Type*} [DecidableEq B] [Fintype p] [DecidableEq p]
  (e₁ : p → B) (e₂ : q → B)

omit [DecidableEq p] in
/-- Contraction of a left factor with the unit kernels. -/
private lemma sum_sum_mul_submatrix_single_mul_apply [Fintype B] (L : Matrix q p ℝ)
    (Z : B → B → Matrix p o ℝ) (μ : q) (j : o) :
    ∑ a, ∑ b, (L * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁
        * Z a b) μ j
      = ∑ x, ∑ y, L μ x * Z (e₁ x) (e₁ y) y j := by
  have h : ∀ a b, (L * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁
      * Z a b) μ j
      = ∑ x, ∑ y, if e₁ x = a then (if e₁ y = b then L μ x * Z a b y j else 0) else 0 := by
    intro a b
    simp only [Matrix.mul_apply, submatrix_apply, of_apply, Pi.single_apply, ite_apply,
      Pi.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp

omit [DecidableEq p] in
/-- Contraction of a right factor with the unit kernels. -/
private lemma sum_sum_mul_submatrix_single_apply [Fintype B] (Z : B → B → Matrix q p ℝ)
    (N : Matrix p o ℝ) (μ : q) (j : o) :
    ∑ a, ∑ b, (Z a b * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁
        * N) μ j
      = ∑ x, ∑ y, Z (e₁ x) (e₁ y) μ x * N y j := by
  have h : ∀ a b, (Z a b * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁
      * N) μ j
      = ∑ x, ∑ y, if e₁ x = a then (if e₁ y = b then Z a b μ x * N y j else 0) else 0 := by
    intro a b
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, submatrix_apply, of_apply, Pi.single_apply, ite_apply,
      Pi.zero_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp

omit [DecidableEq p] in
/-- Contraction of a test block with the unit kernels. -/
private lemma sum_sum_transpose_submatrix_single_mul_apply [Fintype B] (Z : B → B → Matrix p o ℝ)
    (μ : q)
    (j : o) :
    ∑ a, ∑ b, (((Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₂)ᵀ
        * Z a b) μ j
      = ∑ x, Z (e₁ x) (e₂ μ) x j := by
  have h : ∀ a b, (((Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₂)ᵀ
      * Z a b) μ j
      = ∑ x, if e₁ x = a then (if e₂ μ = b then Z a b x j else 0) else 0 := by
    intro a b
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, of_apply, Pi.single_apply,
      ite_apply, Pi.zero_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp

omit [DecidableEq p] in
/-- The contraction of `Γ⁻¹ W N` with the Wishart covariance of the train block. -/
private lemma sum_resolvent_wishart {n : Type*} (Γi K : Matrix p p ℝ) (N : Matrix p n ℝ) (s : ℝ)
    (hK : Kᵀ = K) (hΓ : Γiᵀ = Γi) (x : p) (i : n) :
    ∑ y, (Γi * (s • Matrix.of (fun z w => K z y * K w x + K z x * K w y)) * N) y i
      = s * (((Γi * K).trace • K + K * Γi * K) * N) x i := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [sum_mul_wishart_mul_apply Γi K K N x i, hK, hΓ, Matrix.add_mul, Matrix.add_apply,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

omit [Fintype p] [DecidableEq p] [DecidableEq B] in
/-- The train block of the Wishart covariance as symmetrized rank one matrices. -/
private lemma wishart_submatrix_train (k : B → B → ℝ) (hk : ∀ a b, k a b = k b a) (s : ℝ)
    (x y : p) :
    (Matrix.of fun a b => s * (k (e₁ x) a * k (e₁ y) b + k (e₁ x) b * k (e₁ y) a)).submatrix e₁ e₁
      = s • Matrix.of (fun z w =>
          (Matrix.of k).submatrix e₁ e₁ z y * (Matrix.of k).submatrix e₁ e₁ w x
            + (Matrix.of k).submatrix e₁ e₁ z x * (Matrix.of k).submatrix e₁ e₁ w y) := by
  ext z w
  simp only [submatrix_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hk (e₁ x) (e₁ z), hk (e₁ y) (e₁ w), hk (e₁ x) (e₁ w), hk (e₁ y) (e₁ z)]
  ring

omit [DecidableEq p] in
/-- First Hessian term: the unit kernel before the covariance. -/
private lemma sum_sum_hessian_left [Fintype B] (Y : Matrix p o ℝ) (k : B → B → ℝ)
    (hk : ∀ a b, k a b = k b a) (s : ℝ) (Γi : Matrix p p ℝ)
    (hΓ' : Γiᵀ = Γi) (μ : q) (j : o) :
    let K := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    ∑ a, ∑ b, (Rᵀ * Γi * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁
        * (Γi * (Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁
          * (Γi * Y))) μ j
      = s * (Rᵀ * Γi * ((Γi * K).trace • K + K * Γi * K) * (Γi * Y)) μ j := by
  intro K R
  have hK : Kᵀ = K := by ext x y; exact hk _ _
  have hL : ∀ x i, ∑ y, (Γi * (Matrix.of fun a b => s * (k (e₁ x) a * k (e₁ y) b
        + k (e₁ x) b * k (e₁ y) a)).submatrix e₁ e₁ * (Γi * Y)) y i
      = s * (((Γi * K).trace • K + K * Γi * K) * (Γi * Y)) x i := fun x i => by
    simp_rw [wishart_submatrix_train e₁ k hk s]
    exact sum_resolvent_wishart Γi K (Γi * Y) s hK hΓ' x i
  rw [sum_sum_mul_submatrix_single_mul_apply]
  simp only [← Finset.mul_sum, hL, mul_left_comm _ s]
  rw [Matrix.mul_assoc (Rᵀ * Γi), Matrix.mul_apply, Finset.mul_sum]

omit [DecidableEq p] in
/-- Second Hessian term: the covariance before the unit kernel. -/
private lemma sum_sum_hessian_right [Fintype B] (Y : Matrix p o ℝ) (k : B → B → ℝ)
    (hk : ∀ a b, k a b = k b a) (s : ℝ) (Γi : Matrix p p ℝ)
    (hΓ' : Γiᵀ = Γi) (μ : q) (j : o) :
    let K := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let W : B → B → Matrix p p ℝ := fun a b =>
      (Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁
    ∑ a, ∑ b, (Rᵀ * Γi * W a b * Γi
        * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁ * (Γi * Y)) μ j
      = s * (Rᵀ * Γi * ((Γi * K).trace • K + K * Γi * K) * (Γi * Y)) μ j := by
  intro K R W
  have hK : Kᵀ = K := by ext x y; exact hk _ _
  rw [sum_sum_mul_submatrix_single_apply e₁ (fun a b => Rᵀ * Γi * W a b * Γi), Finset.sum_comm]
  have hsym : ∀ a b, (W a b)ᵀ = W a b := fun a b => by
    ext z w
    simp only [W, transpose_apply, submatrix_apply, of_apply]
    ring
  have htr : ∀ x y, (Rᵀ * Γi * W (e₁ x) (e₁ y) * Γi) μ x
      = (Γi * W (e₁ x) (e₁ y) * (Γi * R)) x μ := fun x y => by
    rw [← transpose_apply (Γi * W (e₁ x) (e₁ y) * (Γi * R))]
    simp only [transpose_mul, hsym, hΓ', Matrix.mul_assoc]
  have hcomm : ∀ x y, W (e₁ x) (e₁ y) = W (e₁ y) (e₁ x) := fun x y => by
    ext z w
    simp only [W, submatrix_apply, of_apply]
    ring
  have hswap : ∀ y, ∑ x, (Rᵀ * Γi * W (e₁ x) (e₁ y) * Γi) μ x
      = s * (Rᵀ * Γi * ((Γi * K).trace • K + K * Γi * K)) μ y := fun y => by
    have hR : ∑ x, (Γi * W (e₁ y) (e₁ x) * (Γi * R)) x μ
        = s * (((Γi * K).trace • K + K * Γi * K) * (Γi * R)) y μ := by
      simp only [W, wishart_submatrix_train e₁ k hk s]
      exact sum_resolvent_wishart Γi K (Γi * R) s hK hΓ' y μ
    simp_rw [htr, hcomm _ y]
    rw [hR, ← transpose_apply (Rᵀ * Γi * _)]
    congr 1
    simp only [transpose_mul, transpose_add, transpose_smul, hK, hΓ', transpose_transpose,
      Matrix.mul_assoc]
  simp_rw [← Finset.sum_mul, hswap, mul_assoc s, ← Finset.mul_sum]
  rw [Matrix.mul_apply]

omit [DecidableEq p] in
/-- Fourth Hessian term: the unit test block before the covariance. -/
private lemma sum_sum_hessian_test_left [Fintype B] (Y : Matrix p o ℝ) (k : B → B → ℝ)
    (hk : ∀ a b, k a b = k b a) (s : ℝ) (Γi : Matrix p p ℝ)
    (hΓ' : Γiᵀ = Γi) (μ : q) (j : o) :
    let K := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    ∑ a, ∑ b, (((Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₂)ᵀ
        * (Γi * (Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁
          * (Γi * Y))) μ j
      = s * ((Γi * K).trace * (Rᵀ * (Γi * Y)) μ j + (Rᵀ * Γi * K * (Γi * Y)) μ j) := by
  intro K R
  have hK : Kᵀ = K := by ext x y; exact hk _ _
  have hWμ : ∀ x, (Matrix.of fun a b => s * (k (e₁ x) a * k (e₂ μ) b
        + k (e₁ x) b * k (e₂ μ) a)).submatrix e₁ e₁
      = s • Matrix.of (fun z w => K z x * R w μ + R z μ * K w x) := fun x => by
    ext z w
    simp only [K, R, submatrix_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hk (e₁ x) (e₁ z), hk (e₂ μ) (e₁ w), hk (e₁ x) (e₁ w), hk (e₂ μ) (e₁ z)]
    ring
  rw [sum_sum_transpose_submatrix_single_mul_apply]
  simp only [hWμ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rw [sum_mul_wishart_mul_apply Γi K R (Γi * Y) μ j, hK, hΓ']

omit [DecidableEq p] in
/-- Third Hessian term: the covariance test block before the unit kernel. -/
private lemma sum_sum_hessian_test_right [Fintype B] (Y : Matrix p o ℝ) (k : B → B → ℝ)
    (hk : ∀ a b, k a b = k b a) (s : ℝ) (Γi : Matrix p p ℝ)
    (hΓ' : Γiᵀ = Γi) (μ : q) (j : o) :
    let K := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let U : B → B → Matrix p q ℝ := fun a b =>
      (Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₂
    ∑ a, ∑ b, ((U a b)ᵀ * Γi
        * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁ * (Γi * Y)) μ j
      = s * ((Γi * K).trace * (Rᵀ * (Γi * Y)) μ j + (Rᵀ * Γi * K * (Γi * Y)) μ j) := by
  intro K R U
  rw [sum_sum_mul_submatrix_single_apply e₁ (fun a b => (U a b)ᵀ * Γi), Finset.sum_comm]
  have hswap : ∀ y, ∑ x, ((U (e₁ x) (e₁ y))ᵀ * Γi) μ x
      = s * ((Γi * K).trace • Rᵀ + Rᵀ * Γi * K) μ y := by
    intro y
    have hu : ∀ x, ((U (e₁ x) (e₁ y))ᵀ * Γi) μ x
        = s * (Γi x ⬝ᵥ fun z => K z x * R y μ + R x μ * K z y) := fun x => by
      rw [Matrix.mul_apply, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : Γi z x = Γi x z := by rw [← transpose_apply Γi, hΓ']
      simp only [U, K, R, transpose_apply, submatrix_apply, of_apply, hz]
      rw [hk (e₁ x) (e₁ z), hk (e₁ y) (e₂ μ), hk (e₁ x) (e₂ μ), hk (e₁ y) (e₁ z)]
      ring
    have h5 : (Rᵀ * Γi * K) μ y = ∑ x, ∑ z, Γi x z * (R x μ * K z y) := by
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    simp_rw [hu, ← Finset.mul_sum]
    congr 1
    rw [Matrix.add_apply, Matrix.smul_apply, h5, transpose_apply, smul_eq_mul, Matrix.trace,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diag_apply, Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_add_distrib, dotProduct]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp_rw [← Finset.sum_mul, hswap, mul_assoc s, ← Finset.mul_sum]
  rw [← Matrix.mul_apply, Matrix.add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]

/-- The Hessian of the posterior mean paired with the Wishart covariance `s (K ⊗ K)`. -/
private lemma sum_sum_fderiv_fderiv_regression_mean [Fintype B] (Y : Matrix p o ℝ) {c s : ℝ}
    (k : B → B → ℝ) (hk : ∀ a b, k a b = k b a)
    (hdet : ((Matrix.of k).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (hΓ : (((Matrix.of k).submatrix e₁ e₁ + c • 1)⁻¹)ᵀ
      = ((Matrix.of k).submatrix e₁ e₁ + c • 1)⁻¹) (μ : q) (j : o) :
    let Γi := ((Matrix.of k).submatrix e₁ e₁ + c • 1)⁻¹
    let K := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    ∑ a, ∑ b, fderiv ℝ (fderiv ℝ fun t : B → B → ℝ => (((Matrix.of t).submatrix e₁ e₂)ᵀ
          * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) k
        (Pi.single a (Pi.single b 1))
        (fun x y => s * (k a x * k b y + k a y * k b x))
      = 2 * s * ((Rᵀ * Γi * ((Γi * K).trace • K + K * Γi * K) * (Γi * Y)) μ j
        - ((Γi * K).trace * (Rᵀ * (Γi * Y)) μ j + (Rᵀ * Γi * K * (Γi * Y)) μ j)) := by
  intro Γi K R
  have hsplit : ∀ a b, fderiv ℝ (fderiv ℝ fun t : B → B → ℝ => (((Matrix.of t).submatrix e₁ e₂)ᵀ
          * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) k
        (Pi.single a (Pi.single b 1)) (fun x y => s * (k a x * k b y + k a y * k b x))
      = (Rᵀ * Γi * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁
          * (Γi * (Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁
            * (Γi * Y))) μ j
        + (Rᵀ * Γi * (Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁
          * Γi * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁
          * (Γi * Y)) μ j
        - (((Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₂)ᵀ * Γi
          * (Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₁ * (Γi * Y)) μ j
        - (((Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ)).submatrix e₁ e₂)ᵀ
          * (Γi * (Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁
            * (Γi * Y))) μ j := fun a b => by
    rw [fderiv_fderiv_regression_mean e₁ e₂ Y hdet]
    simp only [Γi, R, Matrix.mul_assoc]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_sum_hessian_left e₁ e₂ Y k hk s Γi hΓ, sum_sum_hessian_right e₁ e₂ Y k hk s Γi hΓ,
    sum_sum_hessian_test_right e₁ e₂ Y k hk s Γi hΓ,
    sum_sum_hessian_test_left e₁ e₂ Y k hk s Γi hΓ]
  ring

omit [DecidableEq p] [DecidableEq B] in
/-- A symmetric test matrix traced against the Wishart covariance of the train block. -/
private lemma trace_wishart_submatrix_mul (k : B → B → ℝ) (s : ℝ) (Q : Matrix p p ℝ)
    (hQ : Qᵀ = Q) (a b : B) :
    ((Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁ * Q).trace / 2
      = s * ∑ x, ∑ y, k a (e₁ x) * Q x y * k b (e₁ y) := by
  have hsym : ∀ x y, Q y x = Q x y := fun x y => by rw [← transpose_apply Q, hQ]
  have h : ∑ x, ∑ y, k a (e₁ y) * Q y x * k b (e₁ x)
      = ∑ x, ∑ y, k a (e₁ x) * Q x y * k b (e₁ y) := Finset.sum_comm
  have h' : ∑ x, ∑ y, k a (e₁ x) * Q y x * k b (e₁ y)
      = ∑ x, ∑ y, k a (e₁ x) * Q x y * k b (e₁ y) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym]
  have htr : ((Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁
      * Q).trace = s * (∑ x, ∑ y, k a (e₁ x) * Q y x * k b (e₁ y))
        + s * ∑ x, ∑ y, k a (e₁ y) * Q y x * k b (e₁ x) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, submatrix_apply, of_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [htr, h, h']
  ring

/-- The derivative of the posterior mean paired with the derivative of the log likelihood under
the Wishart covariance. -/
private lemma sum_sum_fderiv_mul_trace [Fintype B] (Y : Matrix p o ℝ) {c s : ℝ}
    (k : B → B → ℝ) (hk : ∀ a b, k a b = k b a)
    (hdet : ((Matrix.of k).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (Q : Matrix p p ℝ) (hQ : Qᵀ = Q) (μ : q) (j : o) :
    let Γi := ((Matrix.of k).submatrix e₁ e₁ + c • 1)⁻¹
    let K := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    ∑ a, ∑ b, fderiv ℝ (fun t : B → B → ℝ => (((Matrix.of t).submatrix e₁ e₂)ᵀ
          * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) k
        (Pi.single a (Pi.single b 1))
        * (((Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)).submatrix e₁ e₁
          * Q).trace / 2)
      = s * (((K * Q * R)ᵀ * Γi * Y) μ j - (Rᵀ * (Γi * (K * Q * K) * Γi) * Y) μ j) := by
  intro Γi K R
  set g := fun t : B → B → ℝ => (((Matrix.of t).submatrix e₁ e₂)ᵀ
    * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j
  set T : B → B → ℝ := fun a b => s * ∑ x, ∑ y, k a (e₁ x) * Q x y * k b (e₁ y) with hT
  have hlin : ∑ a, ∑ b, fderiv ℝ g k (Pi.single a (Pi.single b 1)) * T a b
      = fderiv ℝ g k T := by
    have h : T = ∑ a, ∑ b, T a b • Pi.single a (Pi.single b (1 : ℝ)) := by
      ext a b
      simp [Finset.sum_apply, Pi.single_apply, ite_apply]
    conv_rhs => rw [h]
    simp [map_sum, mul_comm]
  have hTK : (Matrix.of T).submatrix e₁ e₁ = s • (K * Q * K) := by
    ext x y
    simp only [hT, K, submatrix_apply, of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hk (e₁ y)])
  have hTR : (Matrix.of T).submatrix e₁ e₂ = s • (K * Q * R) := by
    ext x μ'
    simp only [hT, K, R, submatrix_apply, of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hk (e₂ μ')])
  simp_rw [trace_wishart_submatrix_mul e₁ k s Q hQ]
  rw [hlin, fderiv_regression_mean e₁ e₂ Y hdet T μ j, hTK, hTR]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Γi, R]
  ring

/-- Left multiplication by `Γi * K = 1 - c Γi` inside a longer product. -/
private lemma mul_mul_of_mul_eq_one_sub_smul {n : Type*} {Γi K : Matrix p p ℝ} {c : ℝ}
    (h : Γi * K = 1 - c • Γi) (X : Matrix p n ℝ) : Γi * (K * X) = X - c • (Γi * X) := by
  rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]

omit [DecidableEq B] in
/-- The two contributions combine to the matrix `Γ⁻¹ A + tr (Γ⁻¹ A) - Q A` of (D.237). -/
private lemma predictor_correction_identity {n : Type*} (Γi K Q : Matrix p p ℝ)
    (R : Matrix p q ℝ) (Y : Matrix p n ℝ) (c : ℝ) (hΓK : Γi * K = 1 - c • Γi) (hK : Kᵀ = K)
        (hQ : Qᵀ = Q) :
    Rᵀ * Γi * ((Γi * K).trace • K + K * Γi * K) * (Γi * Y)
        - ((Γi * K).trace • (Rᵀ * (Γi * Y)) + Rᵀ * Γi * K * (Γi * Y))
        + ((K * Q * R)ᵀ * Γi * Y - Rᵀ * (Γi * (K * Q * K) * Γi) * Y)
      = -c • (Rᵀ * Γi * (Γi * K + (Γi * K).trace • (1 : Matrix p p ℝ) - Q * K) * Γi * Y) := by
  set t := (Γi * K).trace
  simp only [transpose_mul, hK, hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc,
    mul_mul_of_mul_eq_one_sub_smul hΓK]
  module

omit [DecidableEq B] [DecidableEq p] in
/-- The predictor grows at most quadratically around any kernel. -/
private lemma norm_predictor_le_of_growth [Fintype B] [DecidableEq p] {o : Type*}
    (Y : Matrix p o ℝ) {c : ℝ} (hc : 0 < c) {t : B → B → ℝ} (ht : (Matrix.of t).PosSemidef)
    (k : B → B → ℝ) (μ : q) (j : o) :
    ‖(((Matrix.of t).submatrix e₁ e₂)ᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j‖
      ≤ c⁻¹ * (Fintype.card p * √(Y.col j ⬝ᵥ Y.col j)) * (1 + ‖k‖) * (1 + ‖t - k‖ ^ 2) := by
  refine (norm_regression_mean_le e₁ e₂ Y hc ht μ j).trans ?_
  rw [mul_assoc _ (1 + ‖k‖)]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (inv_nonneg.2 hc.le) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
  have h1 : ‖t‖ ≤ ‖t - k‖ + ‖k‖ := norm_le_norm_sub_add t k
  nlinarith [sq_nonneg (‖t - k‖ - 1), norm_nonneg (t - k), norm_nonneg k,
    mul_nonneg (norm_nonneg k) (sq_nonneg ‖t - k‖), sq_nonneg ‖t - k‖]

/-- The general limit of the observable theorem, evaluated for the Gaussian process predictor. -/
private lemma predictor_limit_eq [Fintype B] {o : Type*} [Fintype o] (Y : Matrix p o ℝ)
    {c σ2 : ℝ} (hc : 0 < c) (k : B → B → ℝ) (hk : ∀ a b, k a b = k b a)
    (hkpsd : (Matrix.of k).PosSemidef) (s : ℝ) (μ : q) (j : o) :
    let K := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let Γi := (K + c • 1)⁻¹
    let Q := σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - (Fintype.card o : ℝ) • Γi
    let g : (B → B → ℝ) → ℝ := fun t => (((Matrix.of t).submatrix e₁ e₂)ᵀ
      * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j
    let w : (B → B → ℝ) → ℝ := fun t =>
      ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ^ (-(Fintype.card o : ℝ) / 2)
        * Real.exp (-(Yᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2))
    let W : B → B → B → B → ℝ := fun a b x y => s * (k a x * k b y + k a y * k b x)
    (∑ a, ∑ b, fderiv ℝ (fderiv ℝ g) k (Pi.single a (Pi.single b 1)) (W a b)) / 2
        + (∑ a, ∑ b, fderiv ℝ g k (Pi.single a (Pi.single b 1)) * fderiv ℝ w k (W a b)) / w k
      = -c * s * (Rᵀ * Γi * (Γi * K + (Γi * K).trace •
          (1 : Matrix p p ℝ) - Q * K) * Γi * Y) μ j := by
  intro K R Γi Q g w W
  have hKpsd : K.PosSemidef := hkpsd.submatrix e₁
  have hΓdet : 0 < (K + c • 1).det := (hKpsd.posDef_add_smul_one hc).det_pos
  have hΓ : Γiᵀ = Γi := hKpsd.transpose_inv_add_smul_one hc
  have hK : Kᵀ = K := by ext x y; exact hk _ _
  have hQ : Qᵀ = Q := by
    simp only [Q, transpose_sub, transpose_smul, transpose_mul, transpose_transpose, hΓ,
      Matrix.mul_assoc]
  have hΓK : Γi * K = 1 - c • Γi := by
    have h : Γi * (K + c • 1) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hΓdet.ne')
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h
    exact eq_sub_of_add_eq h
  have hwk : w k ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hΓdet _) (Real.exp_pos _)).ne'
  have hDw : ∀ a b, fderiv ℝ w k (W a b)
      = w k * (((Matrix.of (W a b)).submatrix e₁ e₁ * Q).trace / 2) := fun a b =>
    (fderiv_regression_likelihood e₁ Y hΓdet (W a b) (Fintype.card o : ℝ)).2
  have h2 : (∑ a, ∑ b, fderiv ℝ g k (Pi.single a (Pi.single b 1)) * fderiv ℝ w k (W a b)) / w k
      = s * (((K * Q * R)ᵀ * Γi * Y) μ j - (Rᵀ * (Γi * (K * Q * K) * Γi) * Y) μ j) := by
    rw [← sum_sum_fderiv_mul_trace e₁ e₂ Y k hk hΓdet.ne' Q hQ μ j]
    simp_rw [hDw, mul_left_comm _ (w k), ← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ hwk]
  have h1 := sum_sum_fderiv_fderiv_regression_mean e₁ e₂ Y (c := c) (s := s) k hk hΓdet.ne' hΓ μ j
  rw [h2, h1]
  have h := congrFun (congrFun (predictor_correction_identity Γi K Q R Y c hΓK hK hQ) μ) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  linear_combination s * h

section Network

variable {I : Type*} [Finite B] (Cw : ℝ≥0) (n : I → ℕ → ℕ) (D : (i : I) → B → Fin (n i 0) → ℝ)

omit [DecidableEq B] in
/-- **The first order correction to the predictor**, (D.236)-(D.237), at every depth. Let the
widths grow with a scale `r → ∞` with `r / n_ℓ → α_ℓ`, and let `k = C_w ^ ℓ G` be the infinite
width kernel. With `c > 0`, `σ² > 0`, targets `Y`, `A = k(e₁, e₁)`, `R = k(e₁, e₂)`, `Γ = A + c`
and the marginal likelihood `w` of the last hidden kernel, `r` times the difference between the
posterior mean predictor `E[g(K) w(K)] / E[w(K)]`, `g(K) = R(K)ᵀ (A(K) + c)⁻¹ Y`, and `Rᵀ Γ⁻¹ Y`
tends to `-c (∑_{j<ℓ} α_j) Rᵀ Γ⁻¹ (Γ⁻¹ A + tr (Γ⁻¹ A) - Q A) Γ⁻¹ Y`. -/
theorem tendsto_mul_reweighted_predictor_sub {o : Type*} [Fintype o]
    (hn : ∀ i ℓ, 0 < n i ℓ) {G : Matrix B B ℝ} (hG : ∀ i, normalizedGram (D i) = G)
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) {α : ℕ → ℝ}
    (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ))) {c' : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c' * m)
    (ℓ : ℕ) (Y : Matrix p o ℝ) {c σ2 : ℝ} (hc : 0 < c) (hσ : 0 < σ2) (μ : q) (j : o) :
    let k : B → B → ℝ := fun a b => (Cw : ℝ) ^ ℓ * G a b
    let K := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let Γi := (K + c • 1)⁻¹
    let Q := σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - (Fintype.card o : ℝ) • Γi
    let g : (B → B → ℝ) → ℝ := fun t => (((Matrix.of t).submatrix e₁ e₂)ᵀ
      * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j
    let w : (B → B → ℝ) → ℝ := fun t =>
      ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ^ (-(Fintype.card o : ℝ) / 2)
        * Real.exp (-(Yᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2))
    let law := fun i => mixedLinearLaw Cw (fun (_ : Unit) a => a) (fun _ => (1 : ℝ)) (n i) (D i) ℓ
    Tendsto (fun i => r i *
      ((∫ z, g (fun a b => normalizedGram z a b) * w (fun a b => normalizedGram z a b) ∂law i)
          / (∫ z, w (fun a b => normalizedGram z a b) ∂law i)
        - (Rᵀ * Γi * Y) μ j)) l
      (𝓝 (-c * (∑ i ∈ Finset.range ℓ, α i)
        * (Rᵀ * Γi * (Γi * K + (Γi * K).trace • (1 : Matrix p p ℝ) - Q * K) * Γi * Y) μ j)) := by
  intro k K R Γi Q g w law
  classical
  have := Fintype.ofFinite B
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨i₀⟩ : Nonempty I := l.nonempty_of_neBot
  have hGpsd : G.PosSemidef := hG i₀ ▸ normalizedGram_posSemidef (D i₀)
  have hksymm : ∀ a b, k a b = k b a := fun a b => by
    have h : G a b = G b a := by
      simpa only [star_trivial] using (hGpsd.isHermitian.apply a b).symm
    simp only [k, h]
  have hkpsd : (Matrix.of k).PosSemidef := by
    have h : Matrix.of k = (Cw : ℝ) ^ ℓ • G := rfl
    exact h ▸ hGpsd.smul (by positivity)
  have hKpsd : K.PosSemidef := hkpsd.submatrix e₁
  have hΓdet : 0 < (K + c • 1).det := (hKpsd.posDef_add_smul_one hc).det_pos
  set S := ∑ i ∈ Finset.range ℓ, α i with hS
  have h := tendsto_mul_reweighted_observable_sub_mixedLinearLaw (C := Unit) Cw
    (fun _ a => a) (v := fun _ => (1 : ℝ)) n D (G := G) (k := fun m a b => (Cw : ℝ) ^ m * G a b)
    (fun _ => zero_le_one) hn hG (by simp) (fun m a b => by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, pow_succ']
      ring) hr hα hrm
    (W := fun m a b a' b' => (∑ i ∈ Finset.range m, α i)
      * (((Cw : ℝ) ^ m * G a a') * ((Cw : ℝ) ^ m * G b b')
        + ((Cw : ℝ) ^ m * G a b') * ((Cw : ℝ) ^ m * G b a')))
    (by simp) (fun m a b a' b' => by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, Finset.sum_range_succ,
        pow_succ']
      ring) ℓ (g := g) (w := w)
    (Mg := c⁻¹ * (Fintype.card p * √(Y.col j ⬝ᵥ Y.col j)) * (1 + ‖k‖))
    (Mw := (c ^ Fintype.card p) ^ (-(Fintype.card o : ℝ) / 2))
    (contDiffAt_regression_mean e₁ e₂ Y hΓdet.ne' μ j)
    (measurable_regression_mean e₁ e₂ Y c μ j)
    (fun t ht => norm_predictor_le_of_growth e₁ e₂ Y hc ht k μ j)
    (fderiv_regression_likelihood e₁ Y hΓdet 0 (Fintype.card o : ℝ)).1
    (measurable_regression_likelihood e₁ Y c _ σ2)
    (fun t ht => norm_regression_likelihood_le e₁ Y hc ht (Nat.cast_nonneg _) hσ.le)
    (mul_pos (Real.rpow_pos_of_pos hΓdet _) (Real.exp_pos _)).ne'
  refine (predictor_limit_eq e₁ e₂ Y hc k hksymm hkpsd S μ j) ▸ h

end Network

end NeuralNetwork.DeepLinear
