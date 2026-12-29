/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Initialization.NNGPLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiFinConsSnoc
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.CharFunMapProd
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.StrongLawMixture
import LeanMachineLearning.Optimization.NTK.Foundations.IIDAverage
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Multilayer sequential NNGP

Conditional normality and recurrence convergence for sequentially built multilayer networks.

## Main results and proof outline

* Exact Conditional Normality across layers
  (`NTK.exact_conditional_normality_general_multivariate`):
  Conditional on previous layer activations $\mathbf{H} \in \mathbb{R}^{n \times m}$, the
  preactivations vector is exact centered multivariate Gaussian:
  $$h^{(\ell+1)} \mid \mathbf{H} \sim
    \mathcal{N}\left(\mathbf{0}, \boldsymbol{\Sigma}^{(\ell+1), (n)}\right)$$
  with empirical layer covariance matrix:
  $$\Sigma^{(\ell+1), (n)}_{\alpha \beta} :=
    \sigma_b^2 + \frac{\sigma_w^2}{n} \sum_{j=1}^n
      \varphi(h_{j,\alpha}^{(\ell)}) \varphi(h_{j,\beta}^{(\ell)})$$
  which is symmetric positive semidefinite
  (`NTK.empirical_layer_covariance_posSemidef_multivariate`).
* Strong Law of Large Numbers for the Covariance Recurrence
  (`NTK.empiricalCovariance_tendsto_limitingRecurrence_ae_multivariate`):
  When previous-layer preactivation draws are i.i.d. from $\mathcal{N}(\mathbf{0}, \mathbf{K})$,
  the empirical layer covariance converges entrywise almost surely:
  $$\Sigma^{(\ell+1), (n)}_{\alpha \beta} \xrightarrow{\text{a.s.}}
    \Sigma^{(\ell+1)}_{\alpha \beta} := \sigma_b^2 + \sigma_w^2
      \int \varphi(z_\alpha) \varphi(z_\beta) d\mathcal{N}(\mathbf{0}, \mathbf{K})$$
  and the limiting recurrence matrix is symmetric positive semidefinite
  (`NTK.limitingRecurrence_posSemidef_multivariate`).
* Pointwise characteristic function convergence via Dominated Convergence:
  `NTK.tendsto_charFun_sequential_preactivation_multivariate`.
* Master Theorem (Multivariate Sequential Convergence in Distribution):
  Preactivations converge in distribution to
  $\mathcal{N}(\mathbf{0}, \boldsymbol{\Sigma}^{(\ell+1)})$ for arbitrary $m$:
  `NTK.tendstoInDistribution_sequential_preactivation`.

See
`LeanMachineLearning.Optimization.NTK.Initialization`
for the overview of the whole development.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Matrix Complex
open scoped BigOperators MatrixOrder RealInnerProductSpace Kronecker ENNReal

namespace NTK

variable {d n m : ℕ}

section MultilayerSequentialNNGP


/-! ## Multilayer Sequential NNGP: Conditional Normality & Recurrence Convergence -/

/-! ### Multivariate sequential preactivation convergence -/

/-- The empirical layer covariance is the Gram matrix of the coefficients of the weights and of the
bias in the preactivations. -/
private lemma empirical_layer_covariance_eq (σw σb : ℝ) (n m : ℕ) (H : Fin n → Fin m → ℝ) :
    (Matrix.of fun α β : Fin m => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n, H j α * H j β) =
      Matrix.of fun α β : Fin m =>
        (Fin.snoc (fun j => σw * (n : ℝ)⁻¹.sqrt * H j α) σb : Fin (n + 1) → ℝ) ⬝ᵥ
          Fin.snoc (fun j => σw * (n : ℝ)⁻¹.sqrt * H j β) σb := by
  ext α β
  have hroot : σw ^ 2 * (n : ℝ)⁻¹ = (σw * (n : ℝ)⁻¹.sqrt) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp only [of_apply, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hroot, Finset.mul_sum, add_comm, sq σb]
  exact congrArg (· + σb * σb) (Finset.sum_congr rfl fun j _ => by ring)

/-- The empirical layer covariance `σb² + σw² n⁻¹ ∑ⱼ Hⱼα Hⱼβ` is positive semidefinite. -/
lemma empirical_layer_covariance_posSemidef_multivariate (σw σb : ℝ) (n m : ℕ)
    (H : Fin n → Fin m → ℝ) :
    (show Matrix (Fin m) (Fin m) ℝ from fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) *
      ∑ j : Fin n, H j α * H j β).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (Matrix.of fun α : Fin m =>
    (Fin.snoc (fun j => σw * (n : ℝ)⁻¹.sqrt * H j α) σb : Fin (n + 1) → ℝ))
  exact (congrArg PosSemidef (empirical_layer_covariance_eq σw σb n m H)).mpr h

/-- The quadratic form of the empirical layer covariance is nonnegative. -/
lemma empirical_layer_covariance_nonneg_multivariate (σw σb : ℝ) (n m : ℕ)
    (H : Fin n → Fin m → ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    0 ≤ t.ofLp ⬝ᵥ (fun α β : Fin m => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) *
      ∑ j : Fin n, H j α * H j β) *ᵥ t.ofLp :=
  (empirical_layer_covariance_posSemidef_multivariate σw σb n m H).dotProduct_mulVec_nonneg t.ofLp

/-- Almost-sure convergence of every entry of the empirical covariance recurrence. -/
theorem empiricalCovariance_tendsto_limitingRecurrence_ae_multivariate
    (σw σb : ℝ) (m : ℕ) (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (K : Matrix (Fin m) (Fin m) ℝ)
    (hφ_L2 : ∀ α : Fin m, MemLp (fun z : EuclideanSpace ℝ (Fin m) => φ (z.ofLp α)) 2
      (multivariateGaussian 0 K)) :
    ∀ᵐ Z : ℕ → EuclideanSpace ℝ (Fin m) ∂(Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K),
      Filter.Tendsto
        (fun n : ℕ => fun α β : Fin m => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) *
          ∑ j : Fin n, φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β))
        Filter.atTop
        (nhds (fun α β => σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
          φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K))) := by
  have h_entry : ∀ α β : Fin m,
      ∀ᵐ Z : ℕ → EuclideanSpace ℝ (Fin m) ∂(Measure.infinitePi
          fun _ : ℕ => multivariateGaussian 0 K),
        Filter.Tendsto
          (fun n : ℕ => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) *
            ∑ j : Fin n, φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β))
          Filter.atTop
          (nhds (σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
            φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K))) := by
    intro α β
    set g := fun z : EuclideanSpace ℝ (Fin m) => φ (z.ofLp α) * φ (z.ofLp β)
    have hg_meas : Measurable g :=
      (hφ_meas.comp (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) α).measurable).mul
      (hφ_meas.comp (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) β).measurable)
    have hg_int : Integrable g (multivariateGaussian 0 K) :=
      (hφ_L2 α).integrable_mul (hφ_L2 β)
    have hslln := ae_tendsto_mean_infinitePi (multivariateGaussian 0 K) hg_meas hg_int
    filter_upwards [hslln] with Z hZ
    have h_scale := hZ.const_mul (σw ^ 2)
    simp_rw [← mul_assoc] at h_scale
    refine (h_scale.const_add (σb ^ 2)).congr fun n => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => g (Z i))]
  exact ae_tendsto_matrix_of_forall_entry h_entry

/-- Conditional on deterministic previous-layer activations, the full `m`-vector of
preactivations is exactly Gaussian. -/
lemma exact_conditional_normality_general_multivariate (σw σb : ℝ) (n m : ℕ)
    (H : Fin n → Fin m → ℝ) :
    Measure.map
      (fun p : (Fin n → ℝ) × ℝ => WithLp.toLp 2 fun α : Fin m =>
        σb * p.2 + (σw * (n : ℝ)⁻¹.sqrt) * ∑ j, p.1 j * H j α)
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (fun α β : Fin m => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) *
          ∑ j : Fin n, H j α * H j β) := by
  have h := map_toLp_dotProduct_pi_gaussianReal fun α : Fin m =>
    (Fin.snoc (fun j => σw * (n : ℝ)⁻¹.sqrt * H j α) σb : Fin (n + 1) → ℝ)
  have hsnoc : MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ))
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) :=
    measurePreserving_finSnoc fun _ => gaussianReal 0 1
  rw [← empirical_layer_covariance_eq, ← hsnoc.map_eq,
    Measure.map_map (by fun_prop) hsnoc.measurable] at h
  refine Eq.trans (congrArg (Measure.map · _) (funext fun p => ?_)) h
  refine congrArg (WithLp.toLp 2) (funext fun α => ?_)
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.mul_sum, add_comm]
  exact congrArg (· + σb * p.2) (Finset.sum_congr rfl fun j _ => by ring)

/-- Characteristic function of the conditional preactivation: integrating out the readout weights
and bias gives `exp (-(t ⬝ᵥ Σ⁽ⁿ⁾ *ᵥ t) / 2)`. -/
lemma charFun_conditional_preactivation_multivariate (σw σb : ℝ) (n m : ℕ)
    (H : Fin n → Fin m → ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    charFun
      (Measure.map (fun p : (Fin n → ℝ) × ℝ => WithLp.toLp 2 fun α : Fin m =>
        σb * p.2 + (σw * (n : ℝ)⁻¹.sqrt) * ∑ j, p.1 j * H j α)
        ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1))) t =
      Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
        (fun α β : Fin m => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) *
          ∑ j : Fin n, H j α * H j β) *ᵥ t.ofLp) / 2) := by
  rw [exact_conditional_normality_general_multivariate]
  rw [charFun_multivariateGaussian
    (empirical_layer_covariance_posSemidef_multivariate σw σb n m H)]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub, neg_div]

/-- The limiting recurrence matrix `σb² + σw² 𝔼[φ(zα) φ(zβ)]`, `z ~ 𝒩(0, K)`, is Hermitian. -/
lemma limitingRecurrence_isHermitian_multivariate (σw σb : ℝ) (m : ℕ) (φ : ℝ → ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.IsHermitian (show Matrix (Fin m) (Fin m) ℝ from fun α β => σb ^ 2 + σw ^ 2 *
      ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K)) := by
  ext α β
  rw [conjTranspose_apply]
  simp only [star_trivial]
  congr 2
  congr 1 with z
  ring

/-- The limiting recurrence matrix defines a nonnegative quadratic form (for `L²` activations). -/
lemma limitingRecurrence_nonneg_multivariate (σw σb : ℝ) (m : ℕ) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (K : Matrix (Fin m) (Fin m) ℝ)
    (hφ_L2 : ∀ α : Fin m, MemLp (fun z : EuclideanSpace ℝ (Fin m) => φ (z.ofLp α)) 2
      (multivariateGaussian 0 K)) (c : Fin m → ℝ) :
    0 ≤ c ⬝ᵥ (fun α β => σb ^ 2 + σw ^ 2 *
      ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0
          K)) *ᵥ c := by
  have hslln := empiricalCovariance_tendsto_limitingRecurrence_ae_multivariate σw σb m φ hφ_meas K
      hφ_L2
  rcases hslln.exists with ⟨Z, hZ⟩
  have h_quad : Filter.Tendsto
      (fun n : ℕ => c ⬝ᵥ (fun α β : Fin m => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) *
        ∑ j : Fin n, φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ c)
      Filter.atTop
      (nhds (c ⬝ᵥ (fun α β => σb ^ 2 + σw ^ 2 *
        ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0
            K)) *ᵥ c)) :=
    (continuous_matrix_quadratic c).continuousAt.tendsto.comp hZ
  refine ge_of_tendsto h_quad (Filter.Eventually.of_forall fun n => ?_)
  exact empirical_layer_covariance_nonneg_multivariate σw σb n m
    (fun j α => φ ((Z j).ofLp α)) (WithLp.toLp 2 c)

/-- The limiting recurrence matrix `σb² + σw² 𝔼[φ(zα) φ(zβ)]`, `z ~ 𝒩(0, K)`, is positive
semidefinite. -/
lemma limitingRecurrence_posSemidef_multivariate (σw σb : ℝ) (m : ℕ) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) (K : Matrix (Fin m) (Fin m) ℝ)
    (hφ_L2 : ∀ α : Fin m, MemLp (fun z : EuclideanSpace ℝ (Fin m) => φ (z.ofLp α)) 2
      (multivariateGaussian 0 K)) :
    (show Matrix (Fin m) (Fin m) ℝ from fun α β => σb ^ 2 + σw ^ 2 *
      ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0
          K)).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (limitingRecurrence_isHermitian_multivariate σw σb m φ K)
    fun x => by simpa using limitingRecurrence_nonneg_multivariate σw σb m φ hφ_meas K hφ_L2 x

-- Measurability of the characteristic integrand for the per-layer empirical recurrence.
private lemma measurable_exp_quadratic_layerRecurrence_multivariate
    (σw σb : ℝ) (n m : ℕ) (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (t : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun Z : ℕ → EuclideanSpace ℝ (Fin m) =>
      Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
        (fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n,
          φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ t.ofLp) / 2)) := by
  have h_quad : Measurable (fun Z : ℕ → EuclideanSpace ℝ (Fin m) =>
      t.ofLp ⬝ᵥ (fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n,
        φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ t.ofLp) := by
    simp only [dotProduct, mulVec]
    refine Finset.measurable_sum _ fun α _ => ?_
    refine measurable_const.mul (Finset.measurable_sum _ fun β _ => ?_)
    refine (measurable_const.add (measurable_const.mul (Finset.measurable_sum _
        fun j _ => ?_))).mul_const _
    refine (hφ_meas.comp ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) α).measurable.comp
      (measurable_pi_apply j.val))).mul ?_
    exact hφ_meas.comp ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) β).measurable.comp
      (measurable_pi_apply j.val))
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h_quad).neg.div_const 2)

/-- Dominated convergence for the conditional characteristic functions: `∫ exp (-(t ⬝ᵥ Σ⁽ⁿ⁾(Z) *ᵥ t)
/ 2)` over i.i.d. `𝒩(0, K)` draws converges to `exp (-(t ⬝ᵥ Σ *ᵥ t) / 2)`, where `Σ` is the
limiting recurrence matrix. -/
lemma tendsto_charFun_preactivation_dct_multivariate
    (σw σb : ℝ) (m : ℕ) (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (K : Matrix (Fin m) (Fin m) ℝ)
    (hφ_L2 : ∀ α : Fin m, MemLp (fun z : EuclideanSpace ℝ (Fin m) => φ (z.ofLp α)) 2
      (multivariateGaussian 0 K)) (t : EuclideanSpace ℝ (Fin m)) :
    Filter.Tendsto
      (fun n : ℕ => ∫ Z : ℕ → EuclideanSpace ℝ (Fin m),
        Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
          (fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n,
            φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ t.ofLp) / 2)
        ∂(Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K))
      Filter.atTop
      (nhds (Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
        (fun α β => σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
          φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K)) *ᵥ t.ofLp) / 2))) := by
  have hslln := empiricalCovariance_tendsto_limitingRecurrence_ae_multivariate σw σb m φ hφ_meas K
      hφ_L2
  have h_cont : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ =>
      Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ M *ᵥ t.ofLp) / 2)) :=
    continuous_charFun_integrand t
  have h_ae : ∀ᵐ Z : ℕ → EuclideanSpace ℝ (Fin m) ∂(Measure.infinitePi
      fun _ : ℕ => multivariateGaussian 0 K),
      Filter.Tendsto
        (fun n : ℕ => Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
          (fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n,
            φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ t.ofLp) / 2))
        Filter.atTop
        (nhds (Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
          (fun α β => σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
            φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K)) *ᵥ t.ofLp) / 2))) := by
    filter_upwards [hslln] with Z hZ
    exact (h_cont.tendsto _).comp hZ
  have h_bound : ∀ n : ℕ, ∀ᵐ Z : ℕ → EuclideanSpace ℝ (Fin m)
      ∂(Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K),
      ‖Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
        (fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n,
          φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ t.ofLp) / 2)‖ ≤ (1 : ℝ) := by
    intro n
    refine ae_of_all _ fun Z => norm_exp_neg_ofReal_div_two_le_one ?_
    exact empirical_layer_covariance_nonneg_multivariate σw σb n m
      (fun j α => φ ((Z j).ofLp α)) t
  have h_meas (n : ℕ) : Measurable (fun Z : ℕ → EuclideanSpace ℝ (Fin m) =>
      Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
        (fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n,
          φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ t.ofLp) / 2)) :=
    measurable_exp_quadratic_layerRecurrence_multivariate σw σb n m φ hφ_meas t
  have h_lim := tendsto_integral_of_dominated_convergence (bound := fun _ => (1 : ℝ))
    (fun n => (h_meas n).aestronglyMeasurable) (integrable_const 1) h_bound h_ae
  simpa only [integral_const, probReal_univ, one_smul] using h_lim

-- Measurability of the sequential (input-and-readout) preactivation map.
/-- The sequential preactivation `(Z, (w, b)) ↦ σb b + σw n^{-1/2} ∑ⱼ wⱼ φ(Zⱼ)` is measurable. -/
lemma measurable_sequential_preactivation (σw σb : ℝ) (n m : ℕ) (φ : ℝ → ℝ)
    (hφ_meas : Measurable φ) :
    Measurable (fun (p : (ℕ → EuclideanSpace ℝ (Fin m)) × ((Fin n → ℝ) × ℝ)) =>
      WithLp.toLp 2 fun α : Fin m => σb * p.2.2 + (σw * (n : ℝ)⁻¹.sqrt) *
        ∑ j : Fin n, p.2.1 j * φ ((p.1 j.val).ofLp α)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
  refine measurable_pi_iff.2 fun α => ?_
  refine (measurable_const.mul (measurable_snd.comp measurable_snd)).add ?_
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
  refine ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).mul ?_
  exact hφ_meas.comp ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) α).measurable.comp
    ((measurable_pi_apply j.val).comp measurable_fst))

/-- The characteristic function of the sequential preactivation equals the expectation of `exp (-(t
⬝ᵥ Σ⁽ⁿ⁾(Z) *ᵥ t) / 2)` over the previous layer `Z ~ 𝒩(0, K)^{⊗ℕ}`. -/
lemma charFun_map_sequential_preactivation_multivariate
    (σw σb : ℝ) (n m : ℕ) (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (K : Matrix (Fin m) (Fin m) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    charFun (Measure.map
      (fun (p : (ℕ → EuclideanSpace ℝ (Fin m)) × ((Fin n → ℝ) × ℝ)) =>
        WithLp.toLp 2 fun α : Fin m => σb * p.2.2 + (σw * (n : ℝ)⁻¹.sqrt) *
          ∑ j : Fin n, p.2.1 j * φ ((p.1 j.val).ofLp α))
      ((Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K).prod
        ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1)))) t =
      ∫ Z : ℕ → EuclideanSpace ℝ (Fin m),
        Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
          (fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n,
            φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ t.ofLp) / 2)
        ∂(Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K) := by
  rw [charFun_map_prod (measurable_sequential_preactivation σw σb n m φ hφ_meas) t]
  exact integral_congr_ae (ae_of_all _ fun Z =>
    charFun_conditional_preactivation_multivariate σw σb n m (fun j α => φ ((Z j).ofLp α)) t)

/-- The characteristic functions of the sequential preactivations converge pointwise to that of
`𝒩(0, σb² + σw² 𝔼[φ φ])` (strong law plus dominated convergence). -/
lemma tendsto_charFun_sequential_preactivation_multivariate
    (σw σb : ℝ) (m : ℕ) (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (K : Matrix (Fin m) (Fin m) ℝ)
    (hφ_L2 : ∀ α : Fin m, MemLp (fun z : EuclideanSpace ℝ (Fin m) => φ (z.ofLp α)) 2
      (multivariateGaussian 0 K)) (t : EuclideanSpace ℝ (Fin m)) :
    Filter.Tendsto
      (fun n : ℕ => charFun (Measure.map
        (fun (p : (ℕ → EuclideanSpace ℝ (Fin m)) × ((Fin n → ℝ) × ℝ)) =>
          WithLp.toLp 2 fun α : Fin m => σb * p.2.2 + (σw * (n : ℝ)⁻¹.sqrt) *
            ∑ j : Fin n, p.2.1 j * φ ((p.1 j.val).ofLp α))
        ((Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K).prod
          ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1)))) t)
      Filter.atTop
      (nhds (charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (fun α β => σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
          φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K))) t)) := by
  have hPos : (show Matrix (Fin m) (Fin m) ℝ from fun α β => σb ^ 2 + σw ^ 2 *
      ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0
          K)).PosSemidef :=
    limitingRecurrence_posSemidef_multivariate σw σb m φ hφ_meas K hφ_L2
  have h_cf : charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
      (fun α β => σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
        φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K))) t =
      Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
        (fun α β => σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
          φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K)) *ᵥ t.ofLp) / 2) := by
    rw [charFun_multivariateGaussian hPos]
    simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub, neg_div]
  rw [h_cf]
  have h_eq (n : ℕ) : charFun (Measure.map
      (fun (p : (ℕ → EuclideanSpace ℝ (Fin m)) × ((Fin n → ℝ) × ℝ)) =>
        WithLp.toLp 2 fun α : Fin m => σb * p.2.2 + (σw * (n : ℝ)⁻¹.sqrt) *
          ∑ j : Fin n, p.2.1 j * φ ((p.1 j.val).ofLp α))
      ((Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K).prod
        ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1)))) t =
      ∫ Z : ℕ → EuclideanSpace ℝ (Fin m),
        Complex.exp (- Complex.ofReal (t.ofLp ⬝ᵥ
          (fun α β => σb ^ 2 + (σw ^ 2 * (n : ℝ)⁻¹) * ∑ j : Fin n,
            φ ((Z j.val).ofLp α) * φ ((Z j.val).ofLp β)) *ᵥ t.ofLp) / 2)
        ∂(Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K) :=
    charFun_map_sequential_preactivation_multivariate σw σb n m φ hφ_meas K t
  simp_rw [h_eq]
  exact tendsto_charFun_preactivation_dct_multivariate σw σb m φ hφ_meas K hφ_L2 t


/-- **Sequential Multilayer NNGP Limit.** For a measurable activation `φ` with `φ(zα) ∈ L²(𝒩(0,
K))`, the next-layer preactivation vector built from i.i.d. `𝒩(0, K)` previous-layer draws
converges in distribution to the centered Gaussian with covariance `σb² + σw² 𝔼[φ(zα) φ(zβ)]`. -/
theorem tendstoInDistribution_sequential_preactivation
    (σw σb : ℝ) (m : ℕ) (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (K : Matrix (Fin m) (Fin m) ℝ)
    (hφ_L2 : ∀ α : Fin m, MemLp (fun z : EuclideanSpace ℝ (Fin m) => φ (z.ofLp α)) 2
      (multivariateGaussian 0 K)) :
    TendstoInDistribution
      (fun n (p : (ℕ → EuclideanSpace ℝ (Fin m)) × ((Fin n → ℝ) × ℝ)) =>
        WithLp.toLp 2 fun α : Fin m => σb * p.2.2 + (σw * (n : ℝ)⁻¹.sqrt) *
          ∑ j : Fin n, p.2.1 j * φ ((p.1 j.val).ofLp α))
      Filter.atTop id
      (fun n => (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K).prod
        ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (Matrix.of fun α β => σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
          φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K))) where
  forall_aemeasurable n :=
    (measurable_sequential_preactivation σw σb n m φ hφ_meas).aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have h_meas (n : ℕ) : AEMeasurable
        (fun (p : (ℕ → EuclideanSpace ℝ (Fin m)) × ((Fin n → ℝ) × ℝ)) =>
          WithLp.toLp 2 fun α : Fin m => σb * p.2.2 + (σw * (n : ℝ)⁻¹.sqrt) *
            ∑ j : Fin n, p.2.1 j * φ ((p.1 j.val).ofLp α))
        ((Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K).prod
          ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1))) :=
      (measurable_sequential_preactivation σw σb n m φ hφ_meas).aemeasurable
    have h_weak : Filter.Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))
        (fun n : ℕ => ⟨Measure.map
          (fun (p : (ℕ → EuclideanSpace ℝ (Fin m)) × ((Fin n → ℝ) × ℝ)) =>
            WithLp.toLp 2 fun α : Fin m => σb * p.2.2 + (σw * (n : ℝ)⁻¹.sqrt) *
              ∑ j : Fin n, p.2.1 j * φ ((p.1 j.val).ofLp α))
          ((Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 K).prod
            ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1))),
          (Measure.isProbabilityMeasure_map_iff (h_meas n)).mpr inferInstance⟩)
        Filter.atTop
        (nhds ⟨multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
          (Matrix.of fun α β => σb ^ 2 + σw ^ 2 * ∫ z : EuclideanSpace ℝ (Fin m),
            φ (z.ofLp α) * φ (z.ofLp β) ∂(multivariateGaussian 0 K)), inferInstance⟩) := by
      apply ProbabilityMeasure.tendsto_of_tendsto_charFun
      intro t
      exact tendsto_charFun_sequential_preactivation_multivariate σw σb m φ hφ_meas K hφ_L2 t
    convert! h_weak
    exact congrArg nhds (Subtype.ext Measure.map_id)

end MultilayerSequentialNNGP

end NTK

end
