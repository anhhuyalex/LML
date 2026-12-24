/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDeriv.GaussianProcessRegression
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.WishartContraction
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedCovariance

/-!
# First order corrections to the predictor of a deep linear network

For a fully connected deep linear network in the Bayesian regression setting, take train and test
points `e₁ : p → B` and `e₂ : q → B` of a batch `B`, hidden widths of order `r` with
`r / n_ℓ → α_ℓ`, and `s = ∑ α_ℓ`. With `A`, `R`, `T` the train, train-test and test blocks of the
infinite width kernel, `Γ = A + c`, `c` the ratio of the noise variance to the readout variance
`σ²`, `H = T - Rᵀ Γ⁻¹ R` and `Q = σ⁻² Γ⁻¹ Y Yᵀ Γ⁻¹ - n_out Γ⁻¹`:

* the posterior mean predictor differs from `Rᵀ Γ⁻¹ Y` by
  `-(c s / r) Rᵀ Γ⁻¹ (Γ⁻¹ A + tr (Γ⁻¹ A) - Q A) Γ⁻¹ Y + o(1/r)`;
* the predictor covariance differs from `σ² H δ_jk` by
  `(s / r) (σ² δ_jk M + (Yᵀ Γ⁻¹ A Γ⁻¹ Y)_jk (H - c Rᵀ Γ⁻² R) + c² V_μk V_νj) + o(1/r)`, where
  `M = c² Rᵀ Γ⁻¹ (Q - Γ⁻¹) Γ⁻¹ R - tr (Γ⁻¹ A) (H - c Rᵀ Γ⁻² R)` and `V = Rᵀ Γ⁻² Y`.

These are (D.236)-(D.239) of the thesis of Zavatone-Veth. No invertibility of the input Gram
matrix is needed. The derivatives of the posterior mean and covariance in the kernel are all
sandwiches `P u Z` of the direction `u`, so one Wishart contraction handles both.

## Main results

* `NeuralNetwork.DeepLinear.tendsto_mul_reweighted_predictor_sub`
* `NeuralNetwork.DeepLinear.tendsto_mul_reweighted_predictor_covariance`
* `NeuralNetwork.DeepLinear.tendsto_predictor_mean_zero_ridge`,
  `NeuralNetwork.DeepLinear.tendsto_predictor_covariance_zero_ridge`: (D.241)-(D.244)
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal

namespace NeuralNetwork.DeepLinear

variable {B p q o : Type*} [Fintype B] [DecidableEq B] [Fintype p] [DecidableEq p]
  (e₁ : p → B) (e₂ : q → B)

omit [Fintype B] [Fintype p] [DecidableEq p] in
private lemma of_single_single (a b : B) :
    Matrix.of (Pi.single a (Pi.single b 1) : B → B → ℝ) = Matrix.single a b (1 : ℝ) := by
  ext x y
  by_cases ha : a = x
  · subst ha
    by_cases hb : b = y
    · subst hb
      simp
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

omit [Fintype p] [DecidableEq p] in
private lemma one_submatrix_mul_mul_one_submatrix {ι κ : Type*} (M : Matrix B B ℝ) (f : ι → B)
    (g : κ → B) :
    (1 : Matrix B B ℝ).submatrix f id * M * (1 : Matrix B B ℝ).submatrix id g
      = M.submatrix f g := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The second order expansion of an observable with derivative `P u Z` and Hessian
`-(P v G u Z + P u G v Z)` against the Wishart covariance, together with a weight whose
derivative is `tr (u M) / 2`. -/
private lemma sum_sandwich_expansion {m n : Type*} (k : Matrix B B ℝ) (hk : kᵀ = k)
    (P : Matrix m B ℝ) (G M : Matrix B B ℝ) (hG : Gᵀ = G) (hM : Mᵀ = M) (Z : Matrix B n ℝ)
    (s : ℝ) (i : m) (j : n) :
    let W := fun a b => Matrix.of fun x y => s * (k a x * k b y + k a y * k b x)
    (∑ a, ∑ b, -(P * Matrix.single a b (1 : ℝ) * G * W a b * Z
          + P * W a b * G * Matrix.single a b (1 : ℝ) * Z) i j) / 2
        + ∑ a, ∑ b, (P * Matrix.single a b (1 : ℝ) * Z) i j * ((W a b * M).trace / 2)
      = s * ((P * k * M * k * Z) i j - (P * k * G * k * Z) i j
          - (G * k).trace * (P * k * Z) i j) := by
  intro W
  set W₁ := fun a b => Matrix.of fun x y => k a x * k b y + k a y * k b x with hW₁
  have hW : ∀ a b, W a b = s • W₁ a b := fun a b => by
    ext x y
    simp [W, W₁]
  have h1 := congrFun (congrFun (sum_sum_mul_single_mul_wishart_mul k hk P G Z) i) j
  have h2 := congrFun (congrFun (sum_sum_mul_wishart_mul_single_mul k hk P G Z) i) j
  have h3 := congrFun (congrFun
    (sum_sum_trace_wishart_mul_smul_mul_single_mul k hk P Z M hM) i) j
  simp only [hG, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, 
    nsmul_eq_mul, Nat.cast_ofNat] at h1 h2 h3
  have e3 : ∑ a, ∑ b, (P * Matrix.single a b (1 : ℝ) * Z) i j * ((W a b * M).trace / 2)
      = s / 2 * ∑ a, ∑ b, (W₁ a b * M).trace * (P * Matrix.single a b (1 : ℝ) * Z) i j := by
    simp only [Finset.mul_sum, hW, Matrix.smul_mul, trace_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e12 : ∑ a, ∑ b, -(P * Matrix.single a b (1 : ℝ) * G * W a b * Z
        + P * W a b * G * Matrix.single a b (1 : ℝ) * Z) i j
      = -s * ((∑ a, ∑ b, (P * Matrix.single a b (1 : ℝ) * G * W₁ a b * Z) i j)
        + ∑ a, ∑ b, (P * W₁ a b * G * Matrix.single a b (1 : ℝ) * Z) i j) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum, hW, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hw : ∀ a b, W₁ a b = Matrix.of fun x y => k a x * k b y + k a y * k b x := fun _ _ => rfl
  simp only [← hw] at h1 h2 h3
  rw [e12, e3, h1, h2, h3]
  ring

/-- The blocks of the Gaussian conditioning against a positive semidefinite kernel. -/
private lemma conditioning_blocks (k : Matrix B B ℝ) (hk : k.PosSemidef) {c : ℝ} (hc : 0 < c) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let A := k.submatrix e₁ e₁
    let R := k.submatrix e₁ e₂
    let Γi := (A + c • 1)⁻¹
    let P := (1 : Matrix B B ℝ).submatrix e₂ id - k.submatrix e₂ e₁ * Γi * E₁ᵀ
    Γiᵀ = Γi ∧ Γi * A = 1 - c • Γi ∧ P * k * E₁ = c • (Rᵀ * Γi)
      ∧ E₁ᵀ * k * Pᵀ = c • (Γi * R)
      ∧ P * k * Pᵀ = k.submatrix e₂ e₂ - Rᵀ * Γi * R - c • (Rᵀ * Γi * Γi * R) := by
  intro E₁ A R Γi P
  have hks : kᵀ = k := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hk.isHermitian.eq
  have hA : A.PosSemidef := hk.submatrix e₁
  have hΓ : Γiᵀ = Γi := hA.transpose_inv_add_smul_one hc
  have hΓA : Γi * A = 1 - c • Γi := by
    have h : Γi * (A + c • 1) = 1 :=
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hA.posDef_add_smul_one hc).det_pos.ne')
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h
    exact eq_sub_of_add_eq h
  have hAΓ : A * Γi = 1 - c • Γi := by
    have h := congrArg transpose hΓA
    have hAs : Aᵀ = A := by rw [show Aᵀ = kᵀ.submatrix e₁ e₁ from rfl, hks]
    simpa only [transpose_mul, transpose_sub, transpose_smul, transpose_one, hΓ, hAs] using h
  have hE : E₁ᵀ = (1 : Matrix B B ℝ).submatrix e₁ id := by
    rw [transpose_submatrix, transpose_one]
  have hR : k.submatrix e₂ e₁ = Rᵀ := by rw [show Rᵀ = kᵀ.submatrix e₂ e₁ from rfl, hks]
  have hPt : Pᵀ = (1 : Matrix B B ℝ).submatrix id e₂ - E₁ * Γi * R := by
    simp only [P, hR, transpose_sub, transpose_mul, transpose_transpose, hΓ, transpose_submatrix,
      transpose_one, Matrix.mul_assoc, E₁]
  have h11 : E₁ᵀ * k * E₁ = A := by rw [hE, one_submatrix_mul_mul_one_submatrix]
  have h12 : E₁ᵀ * k * (1 : Matrix B B ℝ).submatrix id e₂ = R := by
    rw [hE, one_submatrix_mul_mul_one_submatrix]
  have hcross : E₁ᵀ * k * Pᵀ = c • (Γi * R) := by
    rw [hPt, Matrix.mul_sub, h12, show E₁ᵀ * k * (E₁ * Γi * R) = E₁ᵀ * k * E₁ * Γi * R by
      simp only [Matrix.mul_assoc], h11, hAΓ, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      sub_sub_cancel]
  refine ⟨hΓ, hΓA, ?_, hcross, ?_⟩
  · have h := congrArg transpose hcross
    simpa only [transpose_mul, transpose_transpose, transpose_smul, hks, hΓ, Matrix.mul_assoc]
      using h
  · have h22 : (1 : Matrix B B ℝ).submatrix e₂ id * k * Pᵀ
        = k.submatrix e₂ e₂ - Rᵀ * Γi * R := by
      rw [hPt, Matrix.mul_sub, one_submatrix_mul_mul_one_submatrix,
        show (1 : Matrix B B ℝ).submatrix e₂ id * k * (E₁ * Γi * R)
          = (1 : Matrix B B ℝ).submatrix e₂ id * k * E₁ * Γi * R by simp only [Matrix.mul_assoc],
        one_submatrix_mul_mul_one_submatrix, hR]
    rw [show P * k * Pᵀ = (1 : Matrix B B ℝ).submatrix e₂ id * k * Pᵀ
        - Rᵀ * Γi * (E₁ᵀ * k * Pᵀ) by
      simp only [P, hR, Matrix.sub_mul, Matrix.mul_assoc], h22, hcross]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]

omit [DecidableEq B] in
/-- A kernel is bounded by an affine function of its distance to any other kernel. -/
private lemma norm_le_of_dist (t k : B → B → ℝ) : ‖t‖ ≤ (1 + ‖k‖) * (1 + ‖t - k‖) := by
  have h := norm_le_norm_sub_add t k
  nlinarith [norm_nonneg (t - k), norm_nonneg k, mul_nonneg (norm_nonneg k) (norm_nonneg (t - k))]

omit [DecidableEq B] [DecidableEq p] in
private lemma norm_mean_le_of_dist [DecidableEq p] (Y : Matrix p o ℝ) {c : ℝ} (hc : 0 < c)
    {t : B → B → ℝ} (ht : (Matrix.of t).PosSemidef) (k : B → B → ℝ) (μ : q) (j : o) :
    ‖((Matrix.of t).submatrix e₂ e₁ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j‖
      ≤ c⁻¹ * (Fintype.card p * √(Y.col j ⬝ᵥ Y.col j)) * (1 + ‖k‖) * (1 + ‖t - k‖) := by
  refine (norm_regression_mean_le e₁ e₂ Y hc ht μ j).trans ?_
  rw [mul_assoc _ (1 + ‖k‖)]
  exact mul_le_mul_of_nonneg_left (norm_le_of_dist t k)
    (mul_nonneg (inv_nonneg.2 hc.le) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))

omit [DecidableEq B] [DecidableEq p] in
private lemma norm_covariance_le_of_dist [DecidableEq p] {c : ℝ} (hc : 0 < c) {t : B → B → ℝ}
    (ht : (Matrix.of t).PosSemidef) (k : B → B → ℝ) (μ ν : q) :
    ‖((Matrix.of t).submatrix e₂ e₂ - (Matrix.of t).submatrix e₂ e₁
        * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * (Matrix.of t).submatrix e₁ e₂) μ ν‖
      ≤ 6 * (1 + c⁻¹ * Fintype.card p ^ 2) * (1 + ‖k‖) ^ 2 * (1 + ‖t - k‖ ^ 2) := by
  refine (norm_regression_covariance_le e₁ e₂ hc ht μ ν).trans ?_
  set C := c⁻¹ * (Fintype.card p : ℝ) ^ 2
  set x := ‖t - k‖
  set K := 1 + ‖k‖
  have hC : 0 ≤ C := mul_nonneg (inv_nonneg.2 hc.le) (sq_nonneg _)
  have hK : 1 ≤ K := le_add_of_nonneg_right (norm_nonneg _)
  have h1 : ‖t‖ ≤ K * (1 + x) := norm_le_of_dist t k
  have h2 : ‖t‖ ^ 2 ≤ K ^ 2 * (1 + x) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : ‖t‖ ≤ K ^ 2 * (1 + x) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero)
      (add_nonneg zero_le_one (norm_nonneg _)))
  calc ‖t‖ + C * ‖t‖ ^ 2 ≤ (1 + C) * K ^ 2 * ((1 + x) + (1 + x) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hC, mul_nonneg hC (mul_nonneg (sq_nonneg K)
          (add_nonneg zero_le_one (norm_nonneg (t - k)))), mul_nonneg (sq_nonneg K)
          (sq_nonneg (1 + x))]
    _ ≤ (1 + C) * K ^ 2 * (6 * (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - 1)]) (by positivity)
    _ = 6 * (1 + C) * K ^ 2 * (1 + x ^ 2) := by ring

/-- The marginal likelihood of the targets, as a function of the kernel. -/
private lemma likelihood_fderiv (Y : Matrix p o ℝ) [Fintype o] {c σ2 : ℝ} (t : B → B → ℝ)
    (ht : 0 < ((Matrix.of t).submatrix e₁ e₁ + c • 1).det) (u : B → B → ℝ) :
    let E₁ := (1 : Matrix B B ℝ).submatrix id e₁
    let Γi := ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
    let Q := σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - (Fintype.card o : ℝ) • Γi
    let w := fun s : B → B → ℝ =>
      ((Matrix.of s).submatrix e₁ e₁ + c • 1).det ^ (-(Fintype.card o : ℝ) / 2)
        * Real.exp (-(Yᵀ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2))
    fderiv ℝ w t u = w t * ((Matrix.of u * (E₁ * Q * E₁ᵀ)).trace / 2) := by
  intro E₁ Γi Q w
  rw [(fderiv_regression_likelihood e₁ Y ht u (Fintype.card o : ℝ)).2]
  have hA : (Matrix.of u).submatrix e₁ e₁ = E₁ᵀ * Matrix.of u * E₁ := by
    rw [show E₁ᵀ = (1 : Matrix B B ℝ).submatrix e₁ id by
      rw [transpose_submatrix, transpose_one], one_submatrix_mul_mul_one_submatrix]
  have h : ((Matrix.of u).submatrix e₁ e₁ * Q).trace = (Matrix.of u * (E₁ * Q * E₁ᵀ)).trace := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [← h]

/-- The general limit of the observable theorem for an observable of sandwich form. -/
private lemma sandwich_limit_eq {n : Type*} (k : B → B → ℝ) (hk : (Matrix.of k)ᵀ = Matrix.of k)
    {f w : (B → B → ℝ) → ℝ} (P : Matrix q B ℝ) (G M : Matrix B B ℝ) (hG : Gᵀ = G) (hM : Mᵀ = M)
    (Z : Matrix B n ℝ) (s : ℝ) (μ : q) (j : n) (hwk : w k ≠ 0)
    (h1 : ∀ u, fderiv ℝ f k u = (P * Matrix.of u * Z) μ j)
    (h2 : ∀ v u, fderiv ℝ (fderiv ℝ f) k v u
      = -(P * Matrix.of v * G * Matrix.of u * Z + P * Matrix.of u * G * Matrix.of v * Z) μ j)
    (hw : ∀ u, fderiv ℝ w k u = w k * ((Matrix.of u * M).trace / 2)) :
    let W : B → B → B → B → ℝ := fun a b x y => s * (k a x * k b y + k a y * k b x)
    (∑ a, ∑ b, fderiv ℝ (fderiv ℝ f) k (Pi.single a (Pi.single b 1)) (W a b)) / 2
        + (∑ a, ∑ b, fderiv ℝ f k (Pi.single a (Pi.single b 1)) * fderiv ℝ w k (W a b)) / w k
      = s * ((P * Matrix.of k * M * Matrix.of k * Z) μ j
          - (P * Matrix.of k * G * Matrix.of k * Z) μ j
          - (G * Matrix.of k).trace * (P * Matrix.of k * Z) μ j) := by
  intro W
  have h := sum_sandwich_expansion (Matrix.of k) hk P G M hG hM Z s μ j
  simp only [of_apply] at h
  rw [← h]
  congr 1
  · simp_rw [h2, of_single_single]
    rfl
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h1, hw, of_single_single, mul_left_comm, mul_div_cancel_left₀ _ hwk]

/-- The limit for the posterior mean, in the form of (D.237). -/
private lemma mean_limit_eq [Fintype o] (Y : Matrix p o ℝ) {c σ2 : ℝ} (hc : 0 < c)
    (k : B → B → ℝ) (hk : (Matrix.of k).PosSemidef) (s : ℝ) (μ : q) (j : o) :
    let A := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let Γi := (A + c • 1)⁻¹
    let Q := σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - (Fintype.card o : ℝ) • Γi
    let g : (B → B → ℝ) → ℝ := fun t => ((Matrix.of t).submatrix e₂ e₁
      * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j
    let w : (B → B → ℝ) → ℝ := fun t =>
      ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ^ (-(Fintype.card o : ℝ) / 2)
        * Real.exp (-(Yᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2))
    let W : B → B → B → B → ℝ := fun a b x y => s * (k a x * k b y + k a y * k b x)
    (∑ a, ∑ b, fderiv ℝ (fderiv ℝ g) k (Pi.single a (Pi.single b 1)) (W a b)) / 2
        + (∑ a, ∑ b, fderiv ℝ g k (Pi.single a (Pi.single b 1)) * fderiv ℝ w k (W a b)) / w k
      = -c * s * (Rᵀ * Γi * (Γi * A + (Γi * A).trace •
          (1 : Matrix p p ℝ) - Q * A) * Γi * Y) μ j := by
  intro A R Γi Q g w W
  set E₁ := (1 : Matrix B B ℝ).submatrix id e₁ with hE₁
  obtain ⟨hΓ, hΓA, hPE, -, -⟩ := conditioning_blocks e₁ e₂ _ hk hc
  have hks : (Matrix.of k)ᵀ = Matrix.of k := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hk.isHermitian.eq
  have hΓdet : 0 < (A + c • 1).det := ((hk.submatrix e₁).posDef_add_smul_one hc).det_pos
  have hQ : Qᵀ = Q := by
    simp only [Q, Γi, A, transpose_sub, transpose_smul, transpose_mul, transpose_transpose, hΓ,
      Matrix.mul_assoc]
  have hE : E₁ᵀ * Matrix.of k * E₁ = A := by
    rw [hE₁, transpose_submatrix, transpose_one, one_submatrix_mul_mul_one_submatrix]
  have hwk : w k ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hΓdet _) (Real.exp_pos _)).ne'
  rw [sandwich_limit_eq k hks _ (E₁ * Γi * E₁ᵀ) (E₁ * Q * E₁ᵀ)
    (by simp only [Γi, A, transpose_mul, transpose_transpose, hΓ, Matrix.mul_assoc])
    (by simp only [transpose_mul, transpose_transpose, hQ, Matrix.mul_assoc])
    (E₁ * Γi * Y) s μ j hwk
    (fun u => fderiv_regression_mean e₁ e₂ Y hΓdet.ne' u μ j)
    (fun v u => fderiv_fderiv_regression_mean e₁ e₂ Y hΓdet.ne' v u μ j)
    (fun u => likelihood_fderiv e₁ Y k hΓdet u)]
  set P := (1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of k).submatrix e₂ e₁ * Γi * E₁ᵀ
  have hPE' : P * Matrix.of k * E₁ = c • (Rᵀ * Γi) := hPE
  have h1 : P * Matrix.of k * (E₁ * Q * E₁ᵀ) * Matrix.of k * (E₁ * Γi * Y)
      = c • (Rᵀ * Γi * (Q * A) * Γi * Y) := by
    rw [show P * Matrix.of k * (E₁ * Q * E₁ᵀ) * Matrix.of k * (E₁ * Γi * Y)
        = (P * Matrix.of k * E₁) * Q * (E₁ᵀ * Matrix.of k * E₁) * Γi * Y by
      simp only [Matrix.mul_assoc], hPE', hE]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have h2 : P * Matrix.of k * (E₁ * Γi * E₁ᵀ) * Matrix.of k * (E₁ * Γi * Y)
      = c • (Rᵀ * Γi * (Γi * A) * Γi * Y) := by
    rw [show P * Matrix.of k * (E₁ * Γi * E₁ᵀ) * Matrix.of k * (E₁ * Γi * Y)
        = (P * Matrix.of k * E₁) * Γi * (E₁ᵀ * Matrix.of k * E₁) * Γi * Y by
      simp only [Matrix.mul_assoc], hPE', hE]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have h3 : (E₁ * Γi * E₁ᵀ * Matrix.of k).trace = (Γi * A).trace := by
    rw [show E₁ * Γi * E₁ᵀ * Matrix.of k = E₁ * (Γi * (E₁ᵀ * Matrix.of k)) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc Γi, hE]
  have h4 : P * Matrix.of k * (E₁ * Γi * Y) = c • (Rᵀ * Γi * Γi * Y) := by
    rw [show P * Matrix.of k * (E₁ * Γi * Y) = (P * Matrix.of k * E₁) * Γi * Y by
      simp only [Matrix.mul_assoc], hPE']
    simp only [Matrix.smul_mul]
  rw [h1, h2, h3, h4]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- The limit for the posterior covariance, in the form of (D.239). -/
private lemma covariance_limit_eq [Fintype o] (Y : Matrix p o ℝ) {c σ2 : ℝ} (hc : 0 < c)
    (k : B → B → ℝ) (hk : (Matrix.of k).PosSemidef) (s : ℝ) (μ ν : q) :
    let A := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let Γi := (A + c • 1)⁻¹
    let Q := σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - (Fintype.card o : ℝ) • Γi
    let H := (Matrix.of k).submatrix e₂ e₂ - Rᵀ * Γi * R
    let g : (B → B → ℝ) → ℝ := fun t => ((Matrix.of t).submatrix e₂ e₂
      - (Matrix.of t).submatrix e₂ e₁ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
        * (Matrix.of t).submatrix e₁ e₂) μ ν
    let w : (B → B → ℝ) → ℝ := fun t =>
      ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ^ (-(Fintype.card o : ℝ) / 2)
        * Real.exp (-(Yᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2))
    let W : B → B → B → B → ℝ := fun a b x y => s * (k a x * k b y + k a y * k b x)
    (∑ a, ∑ b, fderiv ℝ (fderiv ℝ g) k (Pi.single a (Pi.single b 1)) (W a b)) / 2
        + (∑ a, ∑ b, fderiv ℝ g k (Pi.single a (Pi.single b 1)) * fderiv ℝ w k (W a b)) / w k
      = s * (c ^ 2 • (Rᵀ * Γi * (Q - Γi) * Γi * R)
          - (Γi * A).trace • (H - c • (Rᵀ * Γi * Γi * R))) μ ν := by
  intro A R Γi Q H g w W
  set E₁ := (1 : Matrix B B ℝ).submatrix id e₁ with hE₁
  obtain ⟨hΓ, hΓA, hPE, hEP, hPP⟩ := conditioning_blocks e₁ e₂ _ hk hc
  have hks : (Matrix.of k)ᵀ = Matrix.of k := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hk.isHermitian.eq
  have hΓdet : 0 < (A + c • 1).det := ((hk.submatrix e₁).posDef_add_smul_one hc).det_pos
  have hQ : Qᵀ = Q := by
    simp only [Q, Γi, A, transpose_sub, transpose_smul, transpose_mul, transpose_transpose, hΓ,
      Matrix.mul_assoc]
  have hE : E₁ᵀ * Matrix.of k * E₁ = A := by
    rw [hE₁, transpose_submatrix, transpose_one, one_submatrix_mul_mul_one_submatrix]
  have hwk : w k ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hΓdet _) (Real.exp_pos _)).ne'
  set P := (1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of k).submatrix e₂ e₁ * Γi * E₁ᵀ with hP
  have hPt : (1 : Matrix B B ℝ).submatrix id e₂ - E₁ * Γi * (Matrix.of k).submatrix e₁ e₂
      = Pᵀ := by
    have h : ((Matrix.of k).submatrix e₂ e₁)ᵀ = (Matrix.of k).submatrix e₁ e₂ := by
      rw [transpose_submatrix, hks]
    simp only [hP, transpose_sub, transpose_mul, h, Γi, A, hΓ, transpose_submatrix,
      transpose_one, Matrix.mul_assoc, E₁]
  rw [sandwich_limit_eq k hks P (E₁ * Γi * E₁ᵀ) (E₁ * Q * E₁ᵀ)
    (by simp only [Γi, A, transpose_mul, transpose_transpose, hΓ, Matrix.mul_assoc])
    (by simp only [transpose_mul, transpose_transpose, hQ, Matrix.mul_assoc]) Pᵀ s μ ν hwk
    (fun u => hPt ▸ fderiv_regression_covariance e₁ e₂ hΓdet.ne' u μ ν)
    (fun v u => hPt ▸ fderiv_fderiv_regression_covariance e₁ e₂ hΓdet.ne' v u μ ν)
    (fun u => likelihood_fderiv e₁ Y k hΓdet u)]
  have hPE' : P * Matrix.of k * E₁ = c • (Rᵀ * Γi) := hPE
  have hEP' : E₁ᵀ * Matrix.of k * Pᵀ = c • (Γi * R) := hEP
  have hPP' : P * Matrix.of k * Pᵀ = H - c • (Rᵀ * Γi * Γi * R) := hPP
  have hM : ∀ M : Matrix p p ℝ, P * Matrix.of k * (E₁ * M * E₁ᵀ) * Matrix.of k * Pᵀ
      = c ^ 2 • (Rᵀ * Γi * M * Γi * R) := fun M => by
    rw [show P * Matrix.of k * (E₁ * M * E₁ᵀ) * Matrix.of k * Pᵀ
        = (P * Matrix.of k * E₁) * M * (E₁ᵀ * Matrix.of k * Pᵀ) by
      simp only [Matrix.mul_assoc], hPE', hEP']
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.mul_assoc]
  have h3 : (E₁ * Γi * E₁ᵀ * Matrix.of k).trace = (Γi * A).trace := by
    rw [show E₁ * Γi * E₁ᵀ * Matrix.of k = E₁ * (Γi * (E₁ᵀ * Matrix.of k)) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc Γi, hE]
  rw [hM, hM, h3, hPP']
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    smul_sub]
  ring

/-- The limit for the covariance of two entries of the posterior mean. -/
private lemma cross_limit_eq (Y : Matrix p o ℝ) {c : ℝ} (hc : 0 < c)
    (k : B → B → ℝ) (hk : (Matrix.of k).PosSemidef) (s : ℝ) (μ ν : q) (j j' : o) :
    let A := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let Γi := (A + c • 1)⁻¹
    let H := (Matrix.of k).submatrix e₂ e₂ - Rᵀ * Γi * R
    let V := Rᵀ * Γi * Γi * Y
    let g : q → o → (B → B → ℝ) → ℝ := fun μ j t => ((Matrix.of t).submatrix e₂ e₁
      * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j
    let W : B → B → B → B → ℝ := fun a b x y => s * (k a x * k b y + k a y * k b x)
    (∑ a, ∑ b, (fderiv ℝ (g μ j) k (Pi.single a (Pi.single b 1)) * fderiv ℝ (g ν j') k (W a b)
          + fderiv ℝ (g ν j') k (Pi.single a (Pi.single b 1)) * fderiv ℝ (g μ j) k (W a b))) / 2
      = s * ((Yᵀ * Γi * A * Γi * Y) j j' * (H - c • (Rᵀ * Γi * Γi * R)) μ ν
          + c ^ 2 * (V μ j' * V ν j)) := by
  intro A R Γi H V g W
  set E₁ := (1 : Matrix B B ℝ).submatrix id e₁ with hE₁
  obtain ⟨hΓ, -, hPE, -, hPP⟩ := conditioning_blocks e₁ e₂ _ hk hc
  have hks : (Matrix.of k)ᵀ = Matrix.of k := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hk.isHermitian.eq
  have hΓdet : 0 < (A + c • 1).det := ((hk.submatrix e₁).posDef_add_smul_one hc).det_pos
  set P := (1 : Matrix B B ℝ).submatrix e₂ id - (Matrix.of k).submatrix e₂ e₁ * Γi * E₁ᵀ
  set Z := E₁ * Γi * Y with hZ
  have hPE' : P * Matrix.of k * E₁ = c • (Rᵀ * Γi) := hPE
  have hPP' : P * Matrix.of k * Pᵀ = H - c • (Rᵀ * Γi * Γi * R) := hPP
  have hE : E₁ᵀ * Matrix.of k * E₁ = A := by
    rw [hE₁, transpose_submatrix, transpose_one, one_submatrix_mul_mul_one_submatrix]
  have hPZ : P * Matrix.of k * Z = c • V := by
    rw [show P * Matrix.of k * Z = (P * Matrix.of k * E₁) * Γi * Y by
      simp only [hZ, Matrix.mul_assoc], hPE']
    simp only [V, Matrix.smul_mul]
  have hZZ : Zᵀ * Matrix.of k * Z = Yᵀ * Γi * A * Γi * Y := by
    have hΓ' : Γiᵀ = Γi := hΓ
    rw [show Zᵀ * Matrix.of k * Z = Yᵀ * Γi * (E₁ᵀ * Matrix.of k * E₁) * Γi * Y by
      simp only [hZ, transpose_mul, hΓ', Matrix.mul_assoc], hE]
  have h1 : ∀ μ j ν j', ∑ a, ∑ b, fderiv ℝ (g μ j) k (Pi.single a (Pi.single b 1))
      * fderiv ℝ (g ν j') k (W a b)
      = s * ((P * Matrix.of k * Pᵀ) μ ν * (Zᵀ * Matrix.of k * Z) j j'
        + (P * Matrix.of k * Z) μ j' * (P * Matrix.of k * Z) ν j) := fun μ j ν j' => by
    rw [← sum_sum_mul_single_mul_apply_mul_wishart_apply (Matrix.of k) hks P Z P Z μ j ν j']
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hW : Matrix.of (W a b)
        = s • Matrix.of (fun x y => k a x * k b y + k a y * k b x) := rfl
    rw [fderiv_regression_mean e₁ e₂ Y hΓdet.ne', fderiv_regression_mean e₁ e₂ Y hΓdet.ne',
      of_single_single, hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [of_apply]
    ring
  have hsymm : (Zᵀ * Matrix.of k * Z) j' j = (Zᵀ * Matrix.of k * Z) j j' := by
    have h : (Zᵀ * Matrix.of k * Z)ᵀ = Zᵀ * Matrix.of k * Z := by
      simp only [transpose_mul, transpose_transpose, hks, Matrix.mul_assoc]
    exact congrFun (congrFun h j) j'
  have hsymm' : (P * Matrix.of k * Pᵀ) ν μ = (P * Matrix.of k * Pᵀ) μ ν := by
    have h : (P * Matrix.of k * Pᵀ)ᵀ = P * Matrix.of k * Pᵀ := by
      simp only [transpose_mul, transpose_transpose, hks, Matrix.mul_assoc]
    exact congrFun (congrFun h μ) ν
  simp only [Finset.sum_add_distrib]
  rw [h1, h1, hsymm, hsymm', hPP', hZZ, hPZ]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

section LowTemperature

omit [Fintype B] [DecidableEq B]

variable {o : Type*} [Fintype o] (A : Matrix p p ℝ) (R : Matrix p q ℝ) (Y : Matrix p o ℝ)

omit [Fintype o] in
/-- The regularized resolvent tends to the inverse as the ridge vanishes. -/
private lemma tendsto_inv_add_smul_one (hA : A.det ≠ 0) :
    Tendsto (fun c : ℝ => (A + c • (1 : Matrix p p ℝ))⁻¹) (𝓝 0) (𝓝 A⁻¹) := by
  have h : Tendsto (fun c : ℝ => A + c • (1 : Matrix p p ℝ)) (𝓝 0) (𝓝 A) :=
    Continuous.tendsto' (by fun_prop) _ _ (by rw [zero_smul, add_zero])
  refine (continuousAt_matrix_inv A ?_).tendsto.comp h
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hA

/-- **The low temperature limit of the predictor mean**, (D.241)-(D.242). If the train block `A`
is invertible, then as the ridge `c → 0` the infinite width mean tends to `Rᵀ A⁻¹ Y`, and the first
order correction of `tendsto_mul_reweighted_predictor_sub` tends to zero. -/
theorem tendsto_predictor_mean_zero_ridge (hA : A.det ≠ 0) (σ2 n : ℝ) :
    let Γ := fun c : ℝ => (A + c • (1 : Matrix p p ℝ))⁻¹
    let Q := fun c => σ2⁻¹ • (Γ c * Y * Yᵀ * Γ c) - n • Γ c
    Tendsto (fun c => Rᵀ * Γ c * Y) (𝓝 0) (𝓝 (Rᵀ * A⁻¹ * Y))
      ∧ Tendsto (fun c => -c • (Rᵀ * Γ c * (Γ c * A + (Γ c * A).trace • (1 : Matrix p p ℝ)
          - Q c * A) * Γ c * Y)) (𝓝 0) (𝓝 0) := by
  intro Γ Q
  have h := (tendsto_inv_add_smul_one A hA).prodMk_nhds (tendsto_id (α := ℝ) (x := 𝓝 0))
  -- the two expressions are polynomials `F` in the resolvent and the ridge
  have key : ∀ {m : Type _} (F : Matrix p p ℝ × ℝ → Matrix q m ℝ), Continuous F →
      ∀ L, F (A⁻¹, 0) = L → Tendsto (fun c => F (Γ c, c)) (𝓝 0) (𝓝 L) := fun F hF L hL =>
    hL ▸ (hF.tendsto (A⁻¹, 0)).comp h
  constructor
  · exact key (fun x => Rᵀ * x.1 * Y) (by fun_prop) _ rfl
  · refine key (fun x => -x.2 • (Rᵀ * x.1 * (x.1 * A + (x.1 * A).trace • (1 : Matrix p p ℝ)
        - (σ2⁻¹ • (x.1 * Y * Yᵀ * x.1) - n • x.1) * A) * x.1 * Y)) (by fun_prop) _ ?_
    rw [neg_zero, zero_smul]

/-- **The low temperature limit of the predictor covariance**, (D.244). If the train block `A` is
invertible, then as the ridge `c → 0` the covariance of
`tendsto_mul_reweighted_predictor_covariance`, infinite width value plus `s` times the first order
coefficient, tends to `H (σ² δ_jj' + s ((Yᵀ A⁻¹ Y)_jj' - σ² p δ_jj'))`, where
`H = T - Rᵀ A⁻¹ R` and `p` is the number of train points. -/
theorem tendsto_predictor_covariance_zero_ridge [DecidableEq o] (hA : A.det ≠ 0)
    (T : Matrix q q ℝ) (σ2 n s : ℝ) (μ ν : q) (j j' : o) :
    let Γ := fun c : ℝ => (A + c • (1 : Matrix p p ℝ))⁻¹
    let Q := fun c => σ2⁻¹ • (Γ c * Y * Yᵀ * Γ c) - n • Γ c
    let H := fun c => T - Rᵀ * Γ c * R
    let Hc := fun c => H c - c • (Rᵀ * Γ c * Γ c * R)
    let V := fun c => Rᵀ * Γ c * Γ c * Y
    Tendsto (fun c => σ2 * (1 : Matrix o o ℝ) j j' * H c μ ν
        + s * (σ2 * (1 : Matrix o o ℝ) j j' * (c ^ 2 • (Rᵀ * Γ c * (Q c - Γ c) * Γ c * R)
              - (Γ c * A).trace • Hc c) μ ν
          + (Yᵀ * Γ c * A * Γ c * Y) j j' * Hc c μ ν + c ^ 2 * (V c μ j' * V c ν j)))
      (𝓝 0) (𝓝 ((T - Rᵀ * A⁻¹ * R) μ ν * (σ2 * (1 : Matrix o o ℝ) j j'
        + s * ((Yᵀ * A⁻¹ * Y) j j' - σ2 * Fintype.card p * (1 : Matrix o o ℝ) j j')))) := by
  intro Γ Q H Hc V
  have h := (tendsto_inv_add_smul_one A hA).prodMk_nhds (tendsto_id (α := ℝ) (x := 𝓝 0))
  obtain ⟨F, hF⟩ : ∃ F : Matrix p p ℝ × ℝ → ℝ, F = fun x =>
    σ2 * (1 : Matrix o o ℝ) j j' * (T - Rᵀ * x.1 * R) μ ν
      + s * (σ2 * (1 : Matrix o o ℝ) j j'
          * (x.2 ^ 2 • (Rᵀ * x.1 * (σ2⁻¹ • (x.1 * Y * Yᵀ * x.1) - n • x.1 - x.1) * x.1 * R)
            - (x.1 * A).trace • (T - Rᵀ * x.1 * R - x.2 • (Rᵀ * x.1 * x.1 * R))) μ ν
        + (Yᵀ * x.1 * A * x.1 * Y) j j' * (T - Rᵀ * x.1 * R - x.2 • (Rᵀ * x.1 * x.1 * R)) μ ν
        + x.2 ^ 2 * ((Rᵀ * x.1 * x.1 * Y) μ j' * (Rᵀ * x.1 * x.1 * Y) ν j)) := ⟨_, rfl⟩
  have hFc : Continuous F := by
    refine hF ▸ ?_
    fun_prop
  have h' : Tendsto (fun c => F (Γ c, c)) (𝓝 0) (𝓝 (F (A⁻¹, 0))) :=
    (hFc.tendsto (A⁻¹, 0)).comp h
  refine (h'.congr fun c => by rw [hF]).trans_eq (congrArg 𝓝 ?_)
  have h1 : A⁻¹ * A = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)
  have h2 : Yᵀ * A⁻¹ * A * A⁻¹ * Y = Yᵀ * A⁻¹ * Y := by
    rw [Matrix.mul_assoc Yᵀ A⁻¹ A, h1, Matrix.mul_one]
  simp only [hF, h1, h2, trace_one, zero_pow two_ne_zero, zero_smul, zero_mul, add_zero, zero_sub,
    sub_zero, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end LowTemperature

section Network

variable {I : Type*} (Cw : ℝ≥0) (n : I → ℕ → ℕ) (D : (i : I) → B → Fin (n i 0) → ℝ)

omit [Fintype B] [DecidableEq B] in
/-- The infinite width kernel of a fully connected network is positive semidefinite. -/
private lemma posSemidef_kernel {l : Filter I} [l.NeBot] {G : Matrix B B ℝ}
    (hG : ∀ i, normalizedGram (D i) = G) (ℓ : ℕ) :
    (Matrix.of fun a b => (Cw : ℝ) ^ ℓ * G a b).PosSemidef := by
  obtain ⟨i₀⟩ : Nonempty I := l.nonempty_of_neBot
  have h : Matrix.of (fun a b => (Cw : ℝ) ^ ℓ * G a b) = (Cw : ℝ) ^ ℓ • G := rfl
  rw [h, ← hG i₀]
  exact (normalizedGram_posSemidef (D i₀)).smul (by positivity)

omit [Fintype B] [DecidableEq B] in
private lemma kernel_recursion (G : Matrix B B ℝ) (m : ℕ) (a b : B) :
    (Cw : ℝ) ^ (m + 1) * G a b = Cw * ∑ _e : Unit, 1 * ((Cw : ℝ) ^ m * G a b) := by
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, pow_succ']
  ring

omit [Fintype B] [DecidableEq B] in
private lemma wishart_recursion (G : Matrix B B ℝ) (α : ℕ → ℝ) (m : ℕ) (a b a' b' : B) :
    (∑ i ∈ Finset.range (m + 1), α i)
        * (((Cw : ℝ) ^ (m + 1) * G a a') * ((Cw : ℝ) ^ (m + 1) * G b b')
          + ((Cw : ℝ) ^ (m + 1) * G a b') * ((Cw : ℝ) ^ (m + 1) * G b a'))
      = (Cw : ℝ) ^ 2 * ∑ _e : Unit, ∑ _f : Unit, (1 : ℝ) * 1 *
        ((∑ i ∈ Finset.range m, α i)
            * (((Cw : ℝ) ^ m * G a a') * ((Cw : ℝ) ^ m * G b b')
              + ((Cw : ℝ) ^ m * G a b') * ((Cw : ℝ) ^ m * G b a'))
          + α m * (((Cw : ℝ) ^ m * G a a') * ((Cw : ℝ) ^ m * G b b')
            + ((Cw : ℝ) ^ m * G a b') * ((Cw : ℝ) ^ m * G b a'))) := by
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, Finset.sum_range_succ, pow_succ']
  ring

omit [Fintype B] [DecidableEq B] in
/-- **The first order correction to the predictor**, (D.236)-(D.237), at every depth. Let the
widths grow with a scale `r → ∞` with `r / n_ℓ → α_ℓ`, and let `k = C_w ^ ℓ G` be the infinite
width kernel. With `c > 0`, `σ² > 0`, targets `Y`, `A = k(e₁, e₁)`, `R = k(e₁, e₂)`, `Γ = A + c`
and the marginal likelihood `w` of the last hidden kernel `K`, `r` times the difference between the
posterior mean predictor `E[g(K) w(K)] / E[w(K)]`, `g(K) = K(e₂, e₁) (K(e₁, e₁) + c)⁻¹ Y`, and
`Rᵀ Γ⁻¹ Y` tends to `-c (∑_{j<ℓ} α_j) Rᵀ Γ⁻¹ (Γ⁻¹ A + tr (Γ⁻¹ A) - Q A) Γ⁻¹ Y`. -/
theorem tendsto_mul_reweighted_predictor_sub [Finite B] [Fintype o]
    (hn : ∀ i ℓ, 0 < n i ℓ) {G : Matrix B B ℝ} (hG : ∀ i, normalizedGram (D i) = G)
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) {α : ℕ → ℝ}
    (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ))) {c' : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c' * m)
    (ℓ : ℕ) (Y : Matrix p o ℝ) {c σ2 : ℝ} (hc : 0 < c) (hσ : 0 < σ2) (μ : q) (j : o) :
    let k : B → B → ℝ := fun a b => (Cw : ℝ) ^ ℓ * G a b
    let A := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let Γi := (A + c • 1)⁻¹
    let Q := σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - (Fintype.card o : ℝ) • Γi
    let g : (B → B → ℝ) → ℝ := fun t => ((Matrix.of t).submatrix e₂ e₁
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
        * (Rᵀ * Γi * (Γi * A + (Γi * A).trace • (1 : Matrix p p ℝ) - Q * A) * Γi * Y) μ j)) := by
  intro k A R Γi Q g w law
  classical
  have := Fintype.ofFinite B
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hk : (Matrix.of k).PosSemidef := posSemidef_kernel Cw n D (l := l) hG ℓ
  have hΓdet : 0 < (A + c • 1).det := ((hk.submatrix e₁).posDef_add_smul_one hc).det_pos
  have hsymm : (Matrix.of k).submatrix e₂ e₁ = Rᵀ := by
    rw [transpose_submatrix]
    congr 1
    simpa only [conjTranspose_eq_transpose_of_trivial] using hk.isHermitian.eq.symm
  have hgk : g k = (Rᵀ * Γi * Y) μ j := by simp only [g, hsymm, Γi, A]
  have h := tendsto_mul_reweighted_observable_sub_mixedLinearLaw (C := Unit) Cw
    (fun _ a => a) (v := fun _ => (1 : ℝ)) n D (G := G) (k := fun m a b => (Cw : ℝ) ^ m * G a b)
    (fun _ => zero_le_one) hn hG (by simp) (kernel_recursion Cw G) hr hα hrm
    (W := fun m a b a' b' => (∑ i ∈ Finset.range m, α i)
      * (((Cw : ℝ) ^ m * G a a') * ((Cw : ℝ) ^ m * G b b')
        + ((Cw : ℝ) ^ m * G a b') * ((Cw : ℝ) ^ m * G b a')))
    (by simp) (wishart_recursion Cw G α) ℓ (g := g) (w := w)
    (Mg := 2 * (c⁻¹ * (Fintype.card p * √(Y.col j ⬝ᵥ Y.col j)) * (1 + ‖k‖)))
    (Mw := (c ^ Fintype.card p) ^ (-(Fintype.card o : ℝ) / 2))
    (contDiffAt_regression_mean e₁ e₂ Y hΓdet.ne' μ j)
    (measurable_regression_mean e₁ e₂ Y c μ j)
    (fun t ht => (norm_mean_le_of_dist e₁ e₂ Y hc ht k μ j).trans (by
      rw [mul_comm 2, mul_assoc _ (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖t - k‖ - 1)]) ?_
      positivity))
    (fderiv_regression_likelihood e₁ Y hΓdet 0 (Fintype.card o : ℝ)).1
    (measurable_regression_likelihood e₁ Y c _ σ2)
    (fun t ht => norm_regression_likelihood_le e₁ Y hc ht (Nat.cast_nonneg _) hσ.le)
    (mul_pos (Real.rpow_pos_of_pos hΓdet _) (Real.exp_pos _)).ne'
  rw [← hgk]
  exact (mean_limit_eq e₁ e₂ Y hc k hk (∑ i ∈ Finset.range ℓ, α i) μ j) ▸ h

omit [Fintype B] [DecidableEq B] in
/-- **The first order correction to the predictor covariance**, (D.238)-(D.239), at every
depth. In the setting of `tendsto_mul_reweighted_predictor_sub` let also `T = k(e₂, e₂)`,
`H = T - Rᵀ Γ⁻¹ R` and `V = Rᵀ Γ⁻² Y`. The posterior covariance of the predictor entries `(μ, j)`
and `(ν, j')` is `σ² δ_jj' E[h(K)] + Cov(g_μj(K), g_νj'(K))` with `h` the conditional covariance
and `g` the conditional mean, both under the law reweighted by the marginal likelihood. Its
difference from `σ² δ_jj' H_μν`, times `r`, tends to the right hand side of (D.238). -/
theorem tendsto_mul_reweighted_predictor_covariance [Finite B] [Fintype o]
    [DecidableEq o]
    (hn : ∀ i ℓ, 0 < n i ℓ) {G : Matrix B B ℝ} (hG : ∀ i, normalizedGram (D i) = G)
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) {α : ℕ → ℝ}
    (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ))) {c' : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c' * m)
    (ℓ : ℕ) (Y : Matrix p o ℝ) {c σ2 : ℝ} (hc : 0 < c) (hσ : 0 < σ2) (μ ν : q) (j j' : o) :
    let k : B → B → ℝ := fun a b => (Cw : ℝ) ^ ℓ * G a b
    let A := (Matrix.of k).submatrix e₁ e₁
    let R := (Matrix.of k).submatrix e₁ e₂
    let Γi := (A + c • 1)⁻¹
    let Q := σ2⁻¹ • (Γi * Y * Yᵀ * Γi) - (Fintype.card o : ℝ) • Γi
    let H := (Matrix.of k).submatrix e₂ e₂ - Rᵀ * Γi * R
    let V := Rᵀ * Γi * Γi * Y
    let g : q → o → (B → B → ℝ) → ℝ := fun μ j t => ((Matrix.of t).submatrix e₂ e₁
      * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j
    let h : (B → B → ℝ) → ℝ := fun t => ((Matrix.of t).submatrix e₂ e₂
      - (Matrix.of t).submatrix e₂ e₁ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
        * (Matrix.of t).submatrix e₁ e₂) μ ν
    let w : (B → B → ℝ) → ℝ := fun t =>
      ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ^ (-(Fintype.card o : ℝ) / 2)
        * Real.exp (-(Yᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2))
    let law := fun i => mixedLinearLaw Cw (fun (_ : Unit) a => a) (fun _ => (1 : ℝ)) (n i) (D i) ℓ
    let E := fun (i : I) (f : (B → B → ℝ) → ℝ) =>
      (∫ z, f (fun a b => normalizedGram z a b) * w (fun a b => normalizedGram z a b) ∂law i)
        / (∫ z, w (fun a b => normalizedGram z a b) ∂law i)
    Tendsto (fun i => r i * (σ2 * (1 : Matrix o o ℝ) j j' * (E i h - H μ ν)
        + (E i (fun t => g μ j t * g ν j' t) - E i (g μ j) * E i (g ν j')))) l
      (𝓝 ((∑ i ∈ Finset.range ℓ, α i)
        * (σ2 * (1 : Matrix o o ℝ) j j'
            * (c ^ 2 • (Rᵀ * Γi * (Q - Γi) * Γi * R)
              - (Γi * A).trace • (H - c • (Rᵀ * Γi * Γi * R))) μ ν
          + (Yᵀ * Γi * A * Γi * Y) j j' * (H - c • (Rᵀ * Γi * Γi * R)) μ ν
          + c ^ 2 * (V μ j' * V ν j)))) := by
  intro k A R Γi Q H V g h w law E
  classical
  have := Fintype.ofFinite B
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hk : (Matrix.of k).PosSemidef := posSemidef_kernel Cw n D (l := l) hG ℓ
  have hΓdet : 0 < (A + c • 1).det := ((hk.submatrix e₁).posDef_add_smul_one hc).det_pos
  have hsymm : (Matrix.of k).submatrix e₂ e₁ = Rᵀ := by
    rw [transpose_submatrix]
    congr 1
    simpa only [conjTranspose_eq_transpose_of_trivial] using hk.isHermitian.eq.symm
  have hhk : h k = H μ ν := by simp only [h, H, hsymm, Γi, A, R]
  have hw := (fderiv_regression_likelihood (σ2 := σ2) e₁ Y hΓdet 0 (Fintype.card o : ℝ)).1
  have hwm := measurable_regression_likelihood e₁ Y c (Fintype.card o : ℝ) σ2
  have hwb := fun t (ht : (Matrix.of t).PosSemidef) =>
    norm_regression_likelihood_le e₁ Y (σ2 := σ2) hc ht
      (Nat.cast_nonneg (Fintype.card o)) hσ.le
  have hwk : w k ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hΓdet _) (Real.exp_pos _)).ne'
  set W := fun (m : ℕ) (a b a' b' : B) => (∑ i ∈ Finset.range m, α i)
    * (((Cw : ℝ) ^ m * G a a') * ((Cw : ℝ) ^ m * G b b')
      + ((Cw : ℝ) ^ m * G a b') * ((Cw : ℝ) ^ m * G b a')) with hW
  have hW0 : ∀ a b a' b', W 0 a b a' b' = 0 := by simp [hW]
  have h₁ := tendsto_mul_reweighted_observable_sub_mixedLinearLaw (C := Unit) Cw
    (fun _ a => a) (v := fun _ => (1 : ℝ)) n D (G := G) (k := fun m a b => (Cw : ℝ) ^ m * G a b)
    (fun _ => zero_le_one) hn hG (by simp) (kernel_recursion Cw G) hr hα hrm (W := W)
    hW0 (wishart_recursion Cw G α) ℓ (g := h) (w := w)
    (contDiffAt_regression_covariance e₁ e₂ hΓdet.ne' μ ν)
    (measurable_regression_covariance e₁ e₂ c μ ν)
    (fun t ht => norm_covariance_le_of_dist e₁ e₂ hc ht k μ ν) hw hwm hwb hwk
  have h₂ := tendsto_mul_reweighted_covariance_mixedLinearLaw (C := Unit) Cw
    (fun _ a => a) (v := fun _ => (1 : ℝ)) n D (G := G) (k := fun m a b => (Cw : ℝ) ^ m * G a b)
    (fun _ => zero_le_one) hn hG (by simp) (kernel_recursion Cw G) hr hα hrm (W := W)
    hW0 (wishart_recursion Cw G α) ℓ (g₁ := g μ j) (g₂ := g ν j') (w := w)
    (contDiffAt_regression_mean e₁ e₂ Y hΓdet.ne' μ j)
    (measurable_regression_mean e₁ e₂ Y c μ j)
    (fun t ht => norm_mean_le_of_dist e₁ e₂ Y hc ht k μ j)
    (contDiffAt_regression_mean e₁ e₂ Y hΓdet.ne' ν j')
    (measurable_regression_mean e₁ e₂ Y c ν j')
    (fun t ht => norm_mean_le_of_dist e₁ e₂ Y hc ht k ν j') hw hwm hwb hwk
  have e₁' := covariance_limit_eq e₁ e₂ Y (σ2 := σ2) hc k hk (∑ i ∈ Finset.range ℓ, α i) μ ν
  have e₂' := cross_limit_eq e₁ e₂ Y hc k hk (∑ i ∈ Finset.range ℓ, α i) μ ν j j'
  have hsum := (h₁.const_mul (σ2 * (1 : Matrix o o ℝ) j j')).add h₂
  rw [← hhk]
  refine (hsum.congr fun i => by simp only [E, law]; ring).trans_eq (congrArg 𝓝 ?_)
  refine (congrArg₂ (fun x y => σ2 * (1 : Matrix o o ℝ) j j' * x + y) e₁' e₂').trans ?_
  ring

end Network

end NeuralNetwork.DeepLinear
