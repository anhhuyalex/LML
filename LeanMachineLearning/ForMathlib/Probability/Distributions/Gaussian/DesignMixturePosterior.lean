/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPosterior
public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianQuadraticExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaleMixturePosterior

/-!
# Gaussian linear models with a random design

A parameter `θ` of law `ν` and a standard Gaussian vector `u` are observed through
`y = A θ u + noise`, the noise having variance `1 / β`. The posterior of `(θ, u)` splits: `θ` has
the law `ν` reweighted by the evidence
`det (1 + β A Aᵀ) ^ (-1/2) exp (-(β / 2) yᵀ (1 + β A Aᵀ)⁻¹ y)`, and `u` given `θ` is Gaussian.
Hence further linear outputs `B θ u` have a mixture of Gaussian laws.

A deep linear Bayesian network is the case in which `θ` collects the layers after the first one and
`u` is the first layer.

## Main results

* `ProbabilityTheory.integral_tilted_prod_stdGaussian_sq_residual`: the posterior as a mixture.
* `ProbabilityTheory.integral_mulVec_tilted_prod_stdGaussian_sq_residual`,
  `ProbabilityTheory.integral_mulVec_mul_mulVec_tilted_prod_stdGaussian_sq_residual`: the
  predictive mean and second moments.
* `ProbabilityTheory.integral_exp_inner_mul_I_tilted_prod_stdGaussian_sq_residual`: the predictive
  characteristic function.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Section 10.3, equations (10.12)–(10.19).
-/

public section

open Complex MeasureTheory Matrix WithLp
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {Θ ι κ α : Type*} [MeasurableSpace Θ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {ν : Measure Θ} {A : Θ → Matrix κ ι ℝ} {B : Θ → Matrix α ι ℝ} {y : κ → ℝ} {β : ℝ}

omit [DecidableEq κ] in
/-- The likelihood is integrable: it is measurable and at most `1`. -/
lemma integrable_exp_neg_sq_residual_prod [IsFiniteMeasure ν]
    (hA : ∀ i j, Measurable fun θ => A θ i j) (y : κ → ℝ) (hβ : 0 ≤ β) :
    Integrable (fun p : Θ × EuclideanSpace ℝ ι =>
        Real.exp (-(β / 2) * ((y - A p.1 *ᵥ p.2.ofLp) ⬝ᵥ (y - A p.1 *ᵥ p.2.ofLp))))
      (ν.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  refine .of_bound ?_ 1 (.of_forall fun p => ?_)
  · have hm (i : κ) : Measurable fun p : Θ × EuclideanSpace ℝ ι => (A p.1 *ᵥ p.2.ofLp) i := by
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ => ((hA i j).comp measurable_fst).mul (by fun_prop)
    simp only [dotProduct, Pi.sub_apply]
    exact (Real.measurable_exp.comp ((Finset.measurable_sum _ fun i _ =>
      (measurable_const.sub (hm i)).mul (measurable_const.sub (hm i))).const_mul
        _)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- **The posterior is a mixture of Gaussian posteriors** (Zavatone-Veth, (10.16)). The parameter
has the law `ν` reweighted by the evidence, and given the parameter the vector is Gaussian. -/
theorem integral_tilted_prod_stdGaussian_sq_residual [DecidableEq ι] [IsFiniteMeasure ν]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hA : ∀ i j, Measurable fun θ => A θ i j) (y : κ → ℝ) (hβ : 0 < β)
    {f : Θ × EuclideanSpace ℝ ι → F}
    (hf : Integrable f (ν.prod (stdGaussian (EuclideanSpace ℝ ι)))) :
    ∫ p, f p ∂(ν.prod (stdGaussian (EuclideanSpace ℝ ι))).tilted (fun p =>
        -(β / 2) * ((y - A p.1 *ᵥ p.2.ofLp) ⬝ᵥ (y - A p.1 *ᵥ p.2.ofLp))) =
      ∫ θ, ∫ u, f (θ, u)
          ∂multivariateGaussian
            (toLp 2 ((A θ)ᵀ *ᵥ ((β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y)))
            (1 + β • ((A θ)ᵀ * A θ))⁻¹
        ∂ν.tilted fun θ => Real.log ((√(1 + β • (A θ * (A θ)ᵀ)).det)⁻¹ *
          Real.exp (-(β / 2) * (y ⬝ᵥ ((1 + β • (A θ * (A θ)ᵀ))⁻¹ *ᵥ y)))) := by
  have hi := integrable_exp_neg_sq_residual_prod (ν := ν) hA y hβ.le
  have hfi : Integrable (fun p : Θ × EuclideanSpace ℝ ι =>
      Real.exp (-(β / 2) * ((y - A p.1 *ᵥ p.2.ofLp) ⬝ᵥ (y - A p.1 *ᵥ p.2.ofLp))) • f p)
      (ν.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    refine hf.bdd_smul 1 hi.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  rw [integral_tilted_prod hi hfi]
  simp only [integral_exp_sq_residual_stdGaussian _ y hβ,
    tilted_stdGaussian_sq_residual_eq_multivariateGaussian _ y hβ.le,
    smul_inv_one_add_mulVec_transpose_mulVec _ y hβ]

/-- A linear image of the standard Gaussian. -/
private lemma integral_mulVec_sq_stdGaussian [Finite α] (M : Matrix α ι ℝ) (a : α) :
    MemLp (fun u : EuclideanSpace ℝ ι => (M *ᵥ u.ofLp) a) 2
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      ∫ u, (M *ᵥ u.ofLp) a ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) = (M * Mᵀ) a a := by
  classical
  have := Fintype.ofFinite α
  set L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (toLp 2 (M a)) with hL
  have hLa : (fun u : EuclideanSpace ℝ ι => (M *ᵥ u.ofLp) a) = fun u => L u := by
    funext u
    simp [hL, PiLp.inner_apply, mulVec, dotProduct, mul_comm]
  have hmem : MemLp (fun u => L u) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    L.comp_memLp' IsGaussian.memLp_two_id
  refine ⟨hLa ▸ hmem, ?_⟩
  have h0 : ∫ u, L u ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := integral_strongDual_stdGaussian L
  have hvar := variance_dual_stdGaussian (E := EuclideanSpace ℝ ι) L
  rw [variance_of_integral_eq_zero (by fun_prop) h0] at hvar
  simp only [congrFun hLa]
  rw [hvar, hL, innerSL_apply_norm, EuclideanSpace.norm_sq_eq]
  simp [Matrix.mul_apply, sq]

/-- A product of two outputs is integrable when both `B Bᵀ` diagonal entries are. -/
private lemma integrable_mulVec_mul_mulVec_prod [Finite α]
    (hB : ∀ i j, Measurable fun θ => B θ i j) {a b : α}
    (ha : Integrable (fun θ => (B θ * (B θ)ᵀ) a a) ν)
    (hb : Integrable (fun θ => (B θ * (B θ)ᵀ) b b) ν) :
    Integrable (fun p : Θ × EuclideanSpace ℝ ι =>
      (B p.1 *ᵥ p.2.ofLp) a * (B p.1 *ᵥ p.2.ofLp) b)
      (ν.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  have hm (i : α) : Measurable fun p : Θ × EuclideanSpace ℝ ι => (B p.1 *ᵥ p.2.ofLp) i := by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ => ((hB i j).comp measurable_fst).mul (by fun_prop)
  have hsq (i : α) (hi : Integrable (fun θ => (B θ * (B θ)ᵀ) i i) ν) :
      MemLp (fun p : Θ × EuclideanSpace ℝ ι => (B p.1 *ᵥ p.2.ofLp) i) 2
        (ν.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    rw [memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable,
      integrable_prod_iff ((hm i).pow_const 2).aestronglyMeasurable]
    refine ⟨.of_forall fun θ => (integral_mulVec_sq_stdGaussian (B θ) i).1.integrable_sq,
      hi.congr (.of_forall fun θ => ?_)⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact ((integral_mulVec_sq_stdGaussian (B θ) i).2).symm
  exact (hsq a ha).integrable_mul (hsq b hb)

/-- **The predictive mean** (Zavatone-Veth, (10.15) and (10.18)): the mixture of the conditional
means `B Aᵀ (β⁻¹ + A Aᵀ)⁻¹ y`. -/
theorem integral_mulVec_tilted_prod_stdGaussian_sq_residual [Finite α] [IsFiniteMeasure ν]
    (hA : ∀ i j, Measurable fun θ => A θ i j) (hB : ∀ i j, Measurable fun θ => B θ i j)
    (y : κ → ℝ) (hβ : 0 < β) {a : α} (ha : Integrable (fun θ => (B θ * (B θ)ᵀ) a a) ν) :
    ∫ p, (B p.1 *ᵥ p.2.ofLp) a ∂(ν.prod (stdGaussian (EuclideanSpace ℝ ι))).tilted (fun p =>
        -(β / 2) * ((y - A p.1 *ᵥ p.2.ofLp) ⬝ᵥ (y - A p.1 *ᵥ p.2.ofLp))) =
      ∫ θ, ((B θ * (A θ)ᵀ) *ᵥ ((β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y)) a
        ∂ν.tilted fun θ => Real.log ((√(1 + β • (A θ * (A θ)ᵀ)).det)⁻¹ *
          Real.exp (-(β / 2) * (y ⬝ᵥ ((1 + β • (A θ * (A θ)ᵀ))⁻¹ *ᵥ y)))) := by
  classical
  have hm : Measurable fun p : Θ × EuclideanSpace ℝ ι => (B p.1 *ᵥ p.2.ofLp) a := by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ => ((hB a j).comp measurable_fst).mul (by fun_prop)
  have hf : Integrable (fun p : Θ × EuclideanSpace ℝ ι => (B p.1 *ᵥ p.2.ofLp) a)
      (ν.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    refine ((integrable_const (1 : ℝ)).add
      (integrable_mulVec_mul_mulVec_prod hB ha ha)).mono' hm.aestronglyMeasurable
      (.of_forall fun p => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|(B p.1 *ᵥ p.2.ofLp) a| - 1), sq_abs ((B p.1 *ᵥ p.2.ofLp) a)]
  rw [integral_tilted_prod_stdGaussian_sq_residual hA y hβ hf]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have hpd : (1 + β • ((A θ)ᵀ * A θ)).PosDef := PosDef.one.add_posSemidef (PosSemidef.smul
    (by simpa using posSemidef_conjTranspose_mul_self (A θ)) hβ.le)
  have h := ((innerSL ℝ (toLp 2 (B θ a))).integral_comp_id_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian
      (toLp 2 ((A θ)ᵀ *ᵥ ((β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y)))
      (1 + β • ((A θ)ᵀ * A θ))⁻¹)))
  rw [integral_id_multivariateGaussian] at h
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
  dsimp only
  rw [← mulVec_mulVec]
  simp only [mulVec, dotProduct] at h ⊢
  simpa only [mul_comm (B θ a _)] using h

/-- **The predictive second moments** (Zavatone-Veth, (10.19)): the mixture of the conditional
second moments. So the predictive covariance is the average of the conditional covariance plus the
covariance of the conditional mean. The same identity with `B` the training inputs of the first
layer gives the average feature kernel (10.37). -/
theorem integral_mulVec_mul_mulVec_tilted_prod_stdGaussian_sq_residual [Finite α]
    [IsFiniteMeasure ν] (hA : ∀ i j, Measurable fun θ => A θ i j)
    (hB : ∀ i j, Measurable fun θ => B θ i j) (y : κ → ℝ) (hβ : 0 < β) {a b : α}
    (ha : Integrable (fun θ => (B θ * (B θ)ᵀ) a a) ν)
    (hb : Integrable (fun θ => (B θ * (B θ)ᵀ) b b) ν) :
    ∫ p, (B p.1 *ᵥ p.2.ofLp) a * (B p.1 *ᵥ p.2.ofLp) b
        ∂(ν.prod (stdGaussian (EuclideanSpace ℝ ι))).tilted (fun p =>
          -(β / 2) * ((y - A p.1 *ᵥ p.2.ofLp) ⬝ᵥ (y - A p.1 *ᵥ p.2.ofLp))) =
      ∫ θ, (B θ * (B θ)ᵀ + B θ * (A θ)ᵀ *
          (vecMulVec ((β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y) ((β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y) -
            (β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹) * (A θ * (B θ)ᵀ) : Matrix α α ℝ) a b
        ∂ν.tilted fun θ => Real.log ((√(1 + β • (A θ * (A θ)ᵀ)).det)⁻¹ *
          Real.exp (-(β / 2) * (y ⬝ᵥ ((1 + β • (A θ * (A θ)ᵀ))⁻¹ *ᵥ y)))) := by
  classical
  rw [integral_tilted_prod_stdGaussian_sq_residual hA y hβ
    (integrable_mulVec_mul_mulVec_prod hB ha hb)]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have h := integral_mulVec_mul_mulVec_tilted_stdGaussian_sq_residual (A θ) (B θ) y hβ a b
  rw [tilted_stdGaussian_sq_residual_eq_multivariateGaussian _ y hβ.le,
    smul_inv_one_add_mulVec_transpose_mulVec _ y hβ] at h
  exact h

/-- **The predictive characteristic function** (Zavatone-Veth, (10.17) with an imaginary source):
a mixture of Gaussian characteristic functions. -/
theorem integral_exp_inner_mul_I_tilted_prod_stdGaussian_sq_residual [Fintype α]
    [IsFiniteMeasure ν] (hA : ∀ i j, Measurable fun θ => A θ i j)
    (hB : ∀ i j, Measurable fun θ => B θ i j) (y : κ → ℝ) (hβ : 0 < β)
    (j : EuclideanSpace ℝ α) :
    ∫ p, cexp (⟪toLp 2 (B p.1 *ᵥ p.2.ofLp), j⟫_ℝ * I)
        ∂(ν.prod (stdGaussian (EuclideanSpace ℝ ι))).tilted (fun p =>
          -(β / 2) * ((y - A p.1 *ᵥ p.2.ofLp) ⬝ᵥ (y - A p.1 *ᵥ p.2.ofLp))) =
      ∫ θ, cexp (⟪toLp 2 ((B θ * (A θ)ᵀ) *ᵥ ((β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y)), j⟫_ℝ * I -
          j.ofLp ⬝ᵥ (B θ * (B θ)ᵀ - B θ * (A θ)ᵀ * (β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *
            (A θ * (B θ)ᵀ)) *ᵥ j.ofLp / 2)
        ∂ν.tilted fun θ => Real.log ((√(1 + β • (A θ * (A θ)ᵀ)).det)⁻¹ *
          Real.exp (-(β / 2) * (y ⬝ᵥ ((1 + β • (A θ * (A θ)ᵀ))⁻¹ *ᵥ y)))) := by
  classical
  have hf : Integrable (fun p : Θ × EuclideanSpace ℝ ι =>
      cexp (⟪toLp 2 (B p.1 *ᵥ p.2.ofLp), j⟫_ℝ * I))
      (ν.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    have hin : Measurable fun p : Θ × EuclideanSpace ℝ ι => ⟪toLp 2 (B p.1 *ᵥ p.2.ofLp), j⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum _ fun k _ => ((hB i k).comp measurable_fst).mul (by fun_prop)
    have hcexp : Measurable fun x : ℝ => cexp (x * I) := by fun_prop
    refine .of_bound (hcexp.comp hin).aestronglyMeasurable 1 (.of_forall fun p => ?_)
    exact (norm_exp_ofReal_mul_I _).le
  refine (integral_tilted_prod_stdGaussian_sq_residual hA y hβ hf).trans
    (integral_congr_ae (.of_forall fun θ => ?_))
  have h := integral_exp_inner_mul_I_tilted_stdGaussian_sq_residual (A θ) (B θ) y hβ j
  rw [tilted_stdGaussian_sq_residual_eq_multivariateGaussian _ y hβ.le,
    smul_inv_one_add_mulVec_transpose_mulVec _ y hβ] at h
  exact h

end ProbabilityTheory
