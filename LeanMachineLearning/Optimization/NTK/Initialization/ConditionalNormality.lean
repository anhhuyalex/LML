/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.Optimization.NTK.Initialization.Setup
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.Optimization.NTK.Shallow.Kernel

/-!
# Theorem 1: exact finite-width conditional normality

Conditional on the input weights, the network output is an exact centered multivariate Gaussian.

## Main results and proof outline

**Theorem 1** (`NTK.exact_conditional_normality`). Conditional on the input weights
$\mathbf{W}$ (the sub-$\sigma$-algebra $\mathcal{F}$), the output vector
$\mathbf{f}_m = (f(\mathbf{x}^1; \boldsymbol{\theta}), \dots, f(\mathbf{x}^m;
\boldsymbol{\theta}))^\top$
is an exact centered multivariate Gaussian,
$$\mathbf{f}_m \mid \mathcal{F} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{\Phi}^{(n)}\right),$$
whose covariance $\boldsymbol{\Phi}^{(n)}$ is symmetric positive semidefinite for every width $n$
(`NTK.empiricalCovariance_posSemidef`). Equivalently, $x \mapsto \text{evalSingle } \varphi\ W\ a\
x$
under `𝒩(0, I_n)` is an exact Gaussian process
(`NTK.isGaussianProcess_exact_conditional_output`, Definition 2.2).

Proof steps:

* Step 1: for a projection vector $\mathbf{c} \in \mathbb{R}^m$, the scalar projection is
  $$\sum_{\alpha=1}^m c_\alpha f(\mathbf{x}^\alpha; \boldsymbol{\theta}) = \sum_{i=1}^n a_i \psi_i,
    \quad \psi_i := \tfrac{1}{\sqrt{n}} \sum_{\alpha} c_\alpha \varphi(\mathbf{w}_i^\top
    \mathbf{x}^\alpha)$$
  (`NTK.projectionCoeff`, `NTK.projection_eq_sum_projectionCoeff`).
* Step 2: $\psi_i$ is $\mathcal{F}$-measurable, so conditionally on $\mathcal{F}$ the coefficients
  are deterministic constants (`NTK.projectionCoeff_measurable`).
* Step 3: the readout weights $a_i$ are independent of $\mathcal{F}$ and i.i.d. standard Gaussian,
  so $\sum_i a_i \psi_i$ is a linear combination of independent zero-mean Gaussians.
* Step 4: its variance is $\sum_i \psi_i^2 = \mathbf{c}^\top \boldsymbol{\Phi}^{(n)} \mathbf{c}$
  (`NTK.sum_projectionCoeff_sq_eq_bilin`), so the one-dimensional pushforward along $\mathbf{c}$ is
  $\mathcal{N}(0, \mathbf{c}^\top \boldsymbol{\Phi}^{(n)} \mathbf{c})$
  (`NTK.map_readout_projection_eq_gaussianReal`).
* Step 5: the joint law of $\mathbf{f}_m$ is $\mathcal{N}(\mathbf{0}, \boldsymbol{\Phi}^{(n)})$,
  because the outputs are linear forms of a standard Gaussian vector with the Gram matrix
  $\boldsymbol{\Phi}^{(n)}$ (`ProbabilityTheory.map_toLp_dotProduct_pi_gaussianReal`).

The conditional mean and covariance statements `NTK.integral_conditional_output_eq_zero` and
`NTK.cov_conditional_output_eq_covariance` are in `Initialization/Peripheral.lean`; positive
semidefiniteness of the limiting Gram matrix (`NTK.limitingCovariance_posSemidef`) is in
`Initialization/NNGPLimit.lean`.

See
`LeanMachineLearning.Optimization.NTK.Initialization`
for the overview of the whole development.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Matrix Complex
open scoped BigOperators MatrixOrder RealInnerProductSpace Kronecker ENNReal

namespace NTK

variable {d n m : ℕ}

section Theorem1

/-! ## Theorem 1: Exact Finite-Width Conditional Normality -/

/-! ### Step 1 & Step 2: Linear Projections and Projection Coefficients -/

/-- The $\mathcal{F}$-measurable projection coefficients `projectionCoeff` (mathematically `ψ_i`)
for each hidden unit `i`:
  `projectionCoeff n φ W X c i = (1/√n) ∑_α c_α φ(W i ⬝ᵥ X α)`. -/
noncomputable def projectionCoeff
    (n : ℕ) (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ)
    (c : Fin m → ℝ) (i : Fin n) : ℝ :=
  (n : ℝ)⁻¹.sqrt * ∑ α : Fin m, c α * φ (W i ⬝ᵥ X α)

/-- The normalized-sum formula for a projection coefficient. This is the public
equation lemma for `projectionCoeff`, so proofs need not unfold its implementation. -/
lemma projectionCoeff_eq_normalized_sum
    (n : ℕ) (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ)
    (c : Fin m → ℝ) (i : Fin n) :
    projectionCoeff n φ W X c i = (n : ℝ)⁻¹.sqrt * ∑ α : Fin m, c α * φ (W i ⬝ᵥ X α) := rfl

/-- For measurable `φ`, each projection coefficient is measurable as a function of the input
weight matrix. This formalizes the `ℱ`-measurability assertion in Step 2. -/
lemma projectionCoeff_measurable
    (n : ℕ) (φ : ℝ → ℝ) (hφ : Measurable φ) (X : Fin m → Fin d → ℝ)
    (c : Fin m → ℝ) (i : Fin n) :
    Measurable (fun W : Fin n → Fin d → ℝ => projectionCoeff n φ W X c i) := by
  simp_rw [projectionCoeff_eq_normalized_sum]
  refine Measurable.const_mul (Finset.measurable_sum _ fun α _ => ?_) _
  exact measurable_const.mul
    (hφ.comp ((measurable_dotProduct_left (X α)).comp (measurable_pi_apply i)))

/-- **Step 1 (Linear projection identity)**:
For any linear combination vector `c : Fin m → ℝ`, the scalar linear projection of
the network output satisfies:
  `∑ α, c α * f(X α; W, a) = ∑ i, a i * projectionCoeff n φ W X c i`. -/
lemma projection_eq_sum_projectionCoeff
    (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ)
    (X : Fin m → Fin d → ℝ) (c : Fin m → ℝ) :
    (∑ α : Fin m, c α * evalSingle φ W a (X α)) =
      ∑ i : Fin n, a i * projectionCoeff n φ W X c i :=
  calc
    (∑ α : Fin m, c α * evalSingle φ W a (X α)) =
        ∑ α : Fin m, c α * ((n : ℝ)⁻¹.sqrt *
          ∑ i : Fin n, a i * φ (W i ⬝ᵥ X α)) := by
      simp_rw [evalSingle_eq_normalized_sum]
    _ = ∑ i : Fin n, a i * ((n : ℝ)⁻¹.sqrt *
          ∑ α : Fin m, c α * φ (W i ⬝ᵥ X α)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by ring
    _ = ∑ i : Fin n, a i * projectionCoeff n φ W X c i := by
      simp_rw [projectionCoeff_eq_normalized_sum]

/-! ### Step 4: Variance and Positive Semidefiniteness -/

/-- The square of a projection coefficient expanded as a double sum. -/
lemma projectionCoeff_sq (n : ℕ) (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ)
    (X : Fin m → Fin d → ℝ) (c : Fin m → ℝ) (i : Fin n) :
    (projectionCoeff n φ W X c i) ^ 2 =
      (n : ℝ)⁻¹ * ∑ α : Fin m, ∑ β : Fin m,
        c α * c β * (φ (W i ⬝ᵥ X α) * φ (W i ⬝ᵥ X β)) :=
  calc
    (projectionCoeff n φ W X c i) ^ 2 =
        ((n : ℝ)⁻¹.sqrt * ∑ α : Fin m, c α * φ (W i ⬝ᵥ X α)) ^ 2 := by
      rw [projectionCoeff_eq_normalized_sum]
    _ = (n : ℝ)⁻¹ * (∑ α : Fin m, c α * φ (W i ⬝ᵥ X α)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ = (n : ℝ)⁻¹ * ∑ α : Fin m, ∑ β : Fin m,
        c α * c β * (φ (W i ⬝ᵥ X α) * φ (W i ⬝ᵥ X β)) := by
      congr 1
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- **Step 4 (Variance identity)**:
The sum of squared coefficients `∑ i, (projectionCoeff ... i)^2` equals the quadratic form
`c ⬝ᵥ Φ^{(n)} *ᵥ c`:
  `∑ i, (projectionCoeff n φ W X c i)^2 = c ⬝ᵥ Φ^{(n)} *ᵥ c`. -/
lemma sum_projectionCoeff_sq_eq_bilin
    (n : ℕ) (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ)
    (c : Fin m → ℝ) :
    ∑ i : Fin n, (projectionCoeff n φ W X c i) ^ 2 =
      c ⬝ᵥ (empiricalCovariance n φ W X) *ᵥ c := by
  simp_rw [projectionCoeff_sq]
  simp only [dotProduct, mulVec, empiricalCovariance]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  calc
    (∑ i : Fin n, (n : ℝ)⁻¹ *
        (c α * c β * (φ (W i ⬝ᵥ X α) * φ (W i ⬝ᵥ X β)))) =
        ∑ i : Fin n, c α * ((n : ℝ)⁻¹ * (φ (W i ⬝ᵥ X α) * φ (W i ⬝ᵥ X β))) * c β :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = c α * ((∑ i : Fin n, (n : ℝ)⁻¹ *
        (φ (W i ⬝ᵥ X α) * φ (W i ⬝ᵥ X β))) * c β) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The empirical covariance matrix `Φ^{(n)}` is symmetric (Hermitian). -/
lemma empiricalCovariance_isHermitian
    (n : ℕ) (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ) :
    (empiricalCovariance n φ W X).IsHermitian := by
  ext α β
  simp only [empiricalCovariance, conjTranspose_apply, star_trivial]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quadratic form with `Φ^{(n)}` is always nonnegative. -/
lemma empiricalCovariance_nonneg
    (n : ℕ) (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ)
    (c : Fin m → ℝ) :
    0 ≤ c ⬝ᵥ (empiricalCovariance n φ W X) *ᵥ c := by
  rw [← sum_projectionCoeff_sq_eq_bilin]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (projectionCoeff n φ W X c i))

/-- The empirical covariance matrix `Φ^{(n)}` is positive semidefinite (`PosSemidef`). -/
theorem empiricalCovariance_posSemidef
    (n : ℕ) (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ) :
    (empiricalCovariance n φ W X).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (empiricalCovariance_isHermitian n φ W X)
    fun x => by simpa using empiricalCovariance_nonneg n φ W X x

/-! ### Step 3, 4 & 5: Conditional Distribution and Theorem 1 -/

/-- **Step 4 (Exact 1D Conditional Normality)**:
Conditional on `W`, every scalar linear projection `∑ α, c α * f(X α; W, a)` is distributed
as a univariate centered Gaussian with variance `c ⬝ᵥ Φ^{(n)} *ᵥ c`. -/
theorem map_readout_projection_eq_gaussianReal
    (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ) (c : Fin m → ℝ) :
    Measure.map (fun a => ∑ α : Fin m, c α * evalSingle φ W a (X α)) (Measure.pi fun _ : Fin n =>
        gaussianReal 0 1) =
      gaussianReal 0 (Real.toNNReal (c ⬝ᵥ (empiricalCovariance n φ W X) *ᵥ c)) := by
  calc
    Measure.map (fun a => ∑ α : Fin m, c α * evalSingle φ W a (X α))
        (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
        Measure.map (fun a => ∑ i : Fin n, a i * projectionCoeff n φ W X c i)
          (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
      congr 1
      funext a
      exact projection_eq_sum_projectionCoeff φ W a X c
    _ = gaussianReal 0 (Real.toNNReal (∑ i : Fin n, (projectionCoeff n φ W X c i) ^ 2)) := by
      simpa only [dotProduct, ← sq] using
        map_gaussianRowMeasure_dotProduct (projectionCoeff n φ W X c)
    _ = gaussianReal 0 (Real.toNNReal (c ⬝ᵥ (empiricalCovariance n φ W X) *ᵥ c)) := by
      rw [sum_projectionCoeff_sq_eq_bilin]

/-- Pushforward under inner product with `t` yields a 1D Gaussian with variance
`t.ofLp ⬝ᵥ Φ^{(n)} *ᵥ t.ofLp`. -/
lemma map_readout_inner_evalVector
    (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    Measure.map (fun a => ⟪t, evalVector φ W a X⟫) (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      gaussianReal 0 (Real.toNNReal (t.ofLp ⬝ᵥ (empiricalCovariance n φ W X) *ᵥ t.ofLp)) := by
  calc
    Measure.map (fun a => ⟪t, evalVector φ W a X⟫) (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
        Measure.map (fun a => ∑ α : Fin m, t.ofLp α * evalSingle φ W a (X α))
          (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
      congr 1
      funext a
      exact evalVector_inner φ W X a t
    _ = gaussianReal 0
        (Real.toNNReal (t.ofLp ⬝ᵥ (empiricalCovariance n φ W X) *ᵥ t.ofLp)) :=
      map_readout_projection_eq_gaussianReal φ W X t.ofLp

/-- **Step 5 / Theorem 1 (Exact Conditional Normality)**:
Conditional on the input weights `W` (the sub-$\sigma$-algebra $\mathcal{F}$), the output
vector `f_m(W, a)` under the readout distribution is an exact centered multivariate Gaussian:
  `f_m | ℱ ~ 𝒩(0, Φ^{(n)})`.

The outputs are the linear forms `a ↦ v α ⬝ᵥ a` of the standard Gaussian vector `a`, where
`v α i = φ (W i ⬝ᵥ X α) / √n`, and `Φ^{(n)}` is the Gram matrix of the vectors `v α`. -/
theorem exact_conditional_normality
    (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ) :
    Measure.map (fun a => evalVector φ W a X) (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (empiricalCovariance n φ W X) := by
  have h := map_toLp_dotProduct_pi_gaussianReal fun (α : Fin m) (i : Fin n) =>
    (n : ℝ)⁻¹.sqrt * φ (W i ⬝ᵥ X α)
  have hsq : (n : ℝ)⁻¹.sqrt * (n : ℝ)⁻¹.sqrt = (n : ℝ)⁻¹ := Real.mul_self_sqrt (by positivity)
  convert h using 2
  · funext a
    refine congrArg (WithLp.toLp 2) (funext fun α => ?_)
    simp only [evalSingle_eq_normalized_sum, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · ext α β
    simp only [empiricalCovariance, of_apply, dotProduct, mul_mul_mul_comm _ (φ _), hsq,
      Finset.mul_sum]

/-- The characteristic function of `evalVector` under `𝒩(0, I_n)`. -/
lemma charFun_readout_evalVector
    (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    charFun (Measure.map (fun a => evalVector φ W a X) (Measure.pi fun _ : Fin n =>
        gaussianReal 0 1)) t =
      Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ (empiricalCovariance n φ W X) *ᵥ t.ofLp) / 2) := by
  rw [exact_conditional_normality, charFun_multivariateGaussian (empiricalCovariance_posSemidef ..)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

/-- The conditional distribution of the output vector satisfies `IsGaussian`. -/
instance isGaussian_conditional_output
    (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) (X : Fin m → Fin d → ℝ) :
    IsGaussian (Measure.map (fun a => evalVector φ W a X) (Measure.pi fun _ : Fin n => gaussianReal
        0 1)) := by
  rw [exact_conditional_normality]
  infer_instance


/-- **Definition 2.2 (Gaussian Process)**:
Conditional on input weights `W`, the scalar random network output function
`x ↦ evalSingle φ W a x` under the readout measure `𝒩(0, I_n)`
is an exact Gaussian process in the sense of Mathlib's `ProbabilityTheory.IsGaussianProcess`. -/
theorem isGaussianProcess_exact_conditional_output
    (φ : ℝ → ℝ) (W : Fin n → Fin d → ℝ) :
    ProbabilityTheory.IsGaussianProcess
      (fun (x : Fin d → ℝ) (a : Fin n → ℝ) => evalSingle φ W a x)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) where
  hasGaussianLaw I := by
    let e := Fintype.equivFin I
    let X : Fin (Fintype.card I) → Fin d → ℝ := fun α => (e.symm α).val
    have h_gauss : HasGaussianLaw (fun a => evalVector φ W a X) (Measure.pi fun _ : Fin n =>
        gaussianReal 0 1) :=
      ⟨(evalVector_measurable φ W X).aemeasurable, isGaussian_conditional_output φ W X⟩
    let L : EuclideanSpace ℝ (Fin (Fintype.card I)) →L[ℝ] (I → ℝ) :=
      { toFun := fun v i => v.ofLp (e i)
        map_add' := fun u v => by ext i; simp
        map_smul' := fun c v => by ext i; simp }
    have h_eq : (fun a => I.restrict (fun x => evalSingle φ W a x)) =
        (fun a => L (evalVector φ W a X)) := by
      ext a i
      simp [L, X, evalVector]
    rw [h_eq]
    exact h_gauss.map L


end Theorem1

end NTK

end
