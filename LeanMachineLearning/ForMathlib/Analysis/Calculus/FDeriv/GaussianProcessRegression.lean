/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LogDet
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.Analysis.Calculus.Deriv.Matrix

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

/-- **The contraction of a resolvent with a Wishart covariance.** For the symmetrized rank one
matrices `T x = K·x S·μᵀ + S·μ K·xᵀ`, the sum over `x` of `(M T x N)_{xj}` is
`tr(M K) (Sᵀ N)_{μj} + (Sᵀ Mᵀ Kᵀ N)_{μj}`. -/
theorem sum_mul_wishart_mul_apply {p r o : Type*} [Fintype p] (M K : Matrix p p ℝ)
    (S : Matrix p r ℝ) (N : Matrix p o ℝ) (μ : r) (j : o) :
    ∑ x, (M * Matrix.of (fun z w => K z x * S w μ + S z μ * K w x) * N) x j
      = (M * K).trace * (Sᵀ * N) μ j + (Sᵀ * Mᵀ * Kᵀ * N) μ j := by
  have h : ∀ x, (M * Matrix.of (fun z w => K z x * S w μ + S z μ * K w x) * N) x j
      = (M * K) x x * (Sᵀ * N) μ j + (M * S) x μ * (Kᵀ * N) x j := by
    intro x
    have hT : Matrix.of (fun z w => K z x * S w μ + S z μ * K w x)
        = vecMulVec (fun z => K z x) (fun w => S w μ)
          + vecMulVec (fun z => S z μ) (fun w => K w x) := rfl
    rw [hT, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, mul_vecMulVec, mul_vecMulVec,
      vecMulVec_mul, vecMulVec_mul, vecMulVec_apply, vecMulVec_apply]
    congr 1
  have h2 : ∑ x, (M * S) x μ * (Kᵀ * N) x j = (Sᵀ * Mᵀ * Kᵀ * N) μ j := by
    rw [← transpose_mul, Matrix.mul_assoc (M * S)ᵀ, Matrix.mul_apply]
    simp only [transpose_apply]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h2]
  rfl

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

omit [Fintype B] in
/-- The resolvent of the train kernel is measurable in the kernel. -/
theorem measurable_inv_submatrix_add_smul_one_apply [Finite B] (c : ℝ) (x y : p) :
    Measurable fun s : B → B → ℝ => ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ x y := by
  have h : Continuous fun s : B → B → ℝ => (Matrix.of s).submatrix e₁ e₁ + c • 1 := by
    refine continuous_matrix fun i k => ?_
    simp only [Matrix.add_apply, submatrix_apply, of_apply]
    fun_prop
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact h.matrix_det.measurable.inv.mul (h.matrix_adjugate.matrix_elem x y).measurable

omit [Fintype o] [Fintype B] in
/-- The posterior mean is measurable in the kernel. -/
theorem measurable_regression_mean [Finite B] (c : ℝ) (μ : q) (j : o) :
    Measurable fun s : B → B → ℝ => (((Matrix.of s).submatrix e₁ e₂)ᵀ
      * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j := by
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, of_apply]
  refine Finset.measurable_sum _ fun y _ =>
    (Finset.measurable_sum _ fun x _ => ?_).mul_const _
  have h : Measurable fun s : B → B → ℝ => s (e₁ x) (e₂ μ) :=
    (measurable_pi_apply (e₂ μ)).comp (measurable_pi_apply (e₁ x) : Measurable fun s : B → B → ℝ =>
      s (e₁ x))
  exact h.mul (measurable_inv_submatrix_add_smul_one_apply e₁ c x y)

omit [Fintype B] in
/-- The marginal likelihood is measurable in the kernel. -/
theorem measurable_regression_likelihood [Finite B] (c n σ2 : ℝ) :
    Measurable fun s : B → B → ℝ => ((Matrix.of s).submatrix e₁ e₁ + c • 1).det ^ (-n / 2)
      * Real.exp (-(Yᵀ * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y).trace / (2 * σ2)) := by
  have h : Continuous fun s : B → B → ℝ => (Matrix.of s).submatrix e₁ e₁ + c • 1 := by
    refine continuous_matrix fun i k => ?_
    simp only [Matrix.add_apply, submatrix_apply, of_apply]
    fun_prop
  refine (h.matrix_det.measurable.pow_const _).mul
    (Real.measurable_exp.comp (Measurable.div_const (Measurable.neg ?_) _))
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun y _ =>
    (Finset.measurable_sum _ fun x _ => ?_).mul_const _
  exact (measurable_inv_submatrix_add_smul_one_apply e₁ c x y).const_mul _

omit [Fintype o] in
/-- The posterior mean is a `C²` function of the kernel. -/
theorem contDiffAt_regression_mean (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (μ : q) (j : o) :
    ContDiffAt ℝ 2 (fun s : B → B → ℝ => (((Matrix.of s).submatrix e₁ e₂)ᵀ
      * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) t := by
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, of_apply]
  refine ContDiffAt.sum fun y _ => (ContDiffAt.sum fun x _ => ?_).mul contDiffAt_const
  exact (contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id (e₁ x)) (e₂ μ)).mul
    (ContDiffAt.matrix_inv_apply
      (fun i k => contDiffAt_submatrix_add_smul_one_apply e₁ c t i k) ht x y)

omit [Fintype o] [Fintype B] in
/-- The first derivative of the posterior mean in the kernel. -/
theorem fderiv_regression_mean [Finite B] (ht : ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (u : B → B → ℝ) (μ : q) (j : o) :
    fderiv ℝ (fun s : B → B → ℝ => (((Matrix.of s).submatrix e₁ e₂)ᵀ
        * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) t u
      = (((Matrix.of u).submatrix e₁ e₂)ᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y
        - ((Matrix.of t).submatrix e₁ e₂)ᵀ * (((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
          * (Matrix.of u).submatrix e₁ e₁ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹) * Y)
          μ j := by
  have := Fintype.ofFinite B
  refine (((contDiffAt_regression_mean e₁ e₂ Y ht μ j).differentiableAt
    (by norm_num)).hasFDerivAt.hasLineDerivAt u).unique ?_
  have h := hasDerivWithinAt_mul_of_entries (t := (0 : ℝ)) (s := Set.univ)
    (A := fun s : ℝ => ((Matrix.of (t + s • u)).submatrix e₁ e₂)ᵀ
      * ((Matrix.of (t + s • u)).submatrix e₁ e₁ + c • 1)⁻¹)
    (B := fun _ => Y) (B' := 0)
    (hasDerivWithinAt_mul_of_entries (A := fun s : ℝ => ((Matrix.of (t + s • u)).submatrix e₁ e₂)ᵀ)
      (A' := ((Matrix.of u).submatrix e₁ e₂)ᵀ)
      (B := fun s : ℝ => ((Matrix.of (t + s • u)).submatrix e₁ e₁ + c • 1)⁻¹)
      (B' := -(((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * (Matrix.of u).submatrix e₁ e₁
        * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹))
      (fun i k => (hasDerivAt_line_apply u (e₁ k) (e₂ i)).hasDerivWithinAt)
      (fun i k => (hasDerivAt_inv_submatrix_apply e₁ u (isUnit_iff_ne_zero.2 ht) i k
        ).hasDerivWithinAt))
    (fun i k => hasDerivWithinAt_const _ _ _) μ j
  replace h := h.hasDerivAt univ_mem
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.mul_zero, Matrix.mul_neg, ← sub_eq_add_neg,
    Matrix.sub_mul]

omit [Fintype o] [Fintype B] in
/-- **The Hessian of the posterior mean** in the kernel. -/
theorem fderiv_fderiv_regression_mean [Finite B] (ht :
    ((Matrix.of t).submatrix e₁ e₁ + c • 1).det ≠ 0)
    (v u : B → B → ℝ) (μ : q) (j : o) :
    let Γi := ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹
    let R := (Matrix.of t).submatrix e₁ e₂
    let Av := (Matrix.of v).submatrix e₁ e₁
    let Au := (Matrix.of u).submatrix e₁ e₁
    fderiv ℝ (fderiv ℝ fun s : B → B → ℝ => (((Matrix.of s).submatrix e₁ e₂)ᵀ
        * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j) t v u
      = (Rᵀ * (Γi * Av * Γi) * Au * (Γi * Y)) μ j
        + (Rᵀ * (Γi * Au * Γi) * Av * (Γi * Y)) μ j
        - (((Matrix.of u).submatrix e₁ e₂)ᵀ * Γi * Av * (Γi * Y)) μ j
        - (((Matrix.of v).submatrix e₁ e₂)ᵀ * Γi * Au * (Γi * Y)) μ j := by
  intro Γi R Av Au
  have := Fintype.ofFinite B
  set g := fun s : B → B → ℝ => (((Matrix.of s).submatrix e₁ e₂)ᵀ
    * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j with hg
  have h2 := contDiffAt_regression_mean e₁ e₂ Y ht μ j
  have hD : DifferentiableAt ℝ (fderiv ℝ g) t :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set F := fun s : B → B → ℝ => (((Matrix.of u).submatrix e₁ e₂)ᵀ
      * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Y
    - ((Matrix.of s).submatrix e₁ e₂)ᵀ * (((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹ * Au
      * ((Matrix.of s).submatrix e₁ e₁ + c • 1)⁻¹) * Y) μ j
  have hdet : ∀ᶠ s in 𝓝 t, ((Matrix.of s).submatrix e₁ e₁ + c • 1).det ≠ 0 :=
    (ContDiffAt.matrix_det fun i k =>
      contDiffAt_submatrix_add_smul_one_apply e₁ c t i k).continuousAt.eventually_ne ht
  have hF : (fun s => fderiv ℝ g s u) =ᶠ[𝓝 t] F :=
    hdet.mono fun s hs => fderiv_regression_mean e₁ e₂ Y hs u μ j
  have hD' : DifferentiableAt ℝ (fun s => fderiv ℝ g s u) t :=
    hD.clm_apply (differentiableAt_const u)
  have h1 : fderiv ℝ (fderiv ℝ g) t v u = fderiv ℝ (fun s => fderiv ℝ g s u) t v := by
    rw [fderiv_clm_apply hD (differentiableAt_const u)]
    simp
  rw [h1]
  refine (hD'.hasFDerivAt.hasLineDerivAt v).unique ?_
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s : ℝ => F (t + s • v)) ?_ ?_
  swap
  · have hc : Tendsto (fun s : ℝ => t + s • v) (𝓝 0) (𝓝 t) :=
      Continuous.tendsto' (by fun_prop) _ _ (by rw [zero_smul, add_zero])
    exact hc.eventually hF
  have hi := fun i k =>
    (hasDerivAt_inv_submatrix_apply e₁ v (isUnit_iff_ne_zero.2 ht) i k).hasDerivWithinAt
      (s := Set.univ)
  have hR := fun i k =>
    (hasDerivAt_line_apply (t := t) v (e₁ k) (e₂ i)).hasDerivWithinAt (s := Set.univ)
  have hY : ∀ i k, HasDerivWithinAt (fun _ : ℝ => Y i k) ((0 : Matrix p o ℝ) i k) Set.univ 0 :=
    fun i k => hasDerivWithinAt_const _ _ _
  have hA : ∀ i k, HasDerivWithinAt (fun _ : ℝ => Au i k) ((0 : Matrix p p ℝ) i k) Set.univ 0 :=
    fun i k => hasDerivWithinAt_const _ _ _
  have hU : ∀ i k, HasDerivWithinAt (fun _ : ℝ => ((Matrix.of u).submatrix e₁ e₂)ᵀ i k)
      ((0 : Matrix q p ℝ) i k) Set.univ 0 := fun i k => hasDerivWithinAt_const _ _ _
  have h3 := ((hasDerivWithinAt_mul_of_entries (hasDerivWithinAt_mul_of_entries hU hi) hY μ j).sub
    (hasDerivWithinAt_mul_of_entries (hasDerivWithinAt_mul_of_entries
      (A := fun s : ℝ => ((Matrix.of (t + s • v)).submatrix e₁ e₂)ᵀ)
      (A' := ((Matrix.of v).submatrix e₁ e₂)ᵀ) hR
      (hasDerivWithinAt_mul_of_entries (hasDerivWithinAt_mul_of_entries hi hA) hi)) hY μ j)
    ).hasDerivAt univ_mem
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.neg_apply,
    Matrix.add_apply, Γi, R, Av, Au, Matrix.mul_assoc]
  ring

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

omit [Fintype B] in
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

omit [Fintype o] in
/-- On a positive semidefinite kernel the posterior mean grows at most linearly in the test
kernel. -/
theorem norm_regression_mean_le (hc : 0 < c) (ht : (Matrix.of t).PosSemidef) (μ : q) (j : o) :
    ‖(((Matrix.of t).submatrix e₁ e₂)ᵀ * ((Matrix.of t).submatrix e₁ e₁ + c • 1)⁻¹ * Y) μ j‖
      ≤ c⁻¹ * (Fintype.card p * √(Y.col j ⬝ᵥ Y.col j)) * ‖t‖ := by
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

end Regression

end Matrix
