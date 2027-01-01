/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Probability.Concentration.GradientExponentialMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.BecknerInequality
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Functional inequalities for Gaussian laws with a general covariance

Let `μ` be a Gaussian law on a finite-dimensional normed space. Its Poincaré inequality and its
logarithmic Sobolev inequality are
`Var f ≤ ∫ Var[f'(x)] dμ(x)` and `Ent (f²) ≤ 2 ∫ Var[f'(x)] dμ(x)`,
where the derivative `f'(x)` is a linear functional and `Var[f'(x)]` its variance under `μ`. If `μ`
is a law on a Euclidean space with the covariance matrix `Γ`, then
`Var[f'(x)] = ⟨Γ ∇f(x), ∇f(x)⟩`. The statements do not need coordinates, an inner product, or a
nondegenerate covariance. They follow from the inequalities for the standard Gaussian law, because
`μ` is an affine image of it.

## Main results

* `ProbabilityTheory.IsGaussian.exists_eq_map_stdGaussian`: `μ` is an affine image of the standard
  Gaussian law.
* `ProbabilityTheory.IsGaussian.memLp_two_and_variance_le`: the Poincaré inequality.
* `ProbabilityTheory.IsGaussian.integrable_sq_mul_log_sq_and_entropy_sq_le`: the logarithmic Sobolev
  inequality.
* `ProbabilityTheory.IsGaussian.integrable_exp_and_cgf_le`: exponential moments of a function from
  those of the variance of its derivative.
* `ProbabilityTheory.IsGaussian.integral_sq_sub_rpow_integral_le`: Beckner's inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 5.13, 5.16 and 14.5.
-/

public section

open MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] {f : E → ℝ}

/-- **Every Gaussian law on a finite-dimensional space is an affine image of the standard Gaussian
law.** The covariance may be degenerate. -/
theorem IsGaussian.exists_eq_map_stdGaussian :
    ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E,
      μ = (stdGaussian _).map fun z ↦ ∫ x, x ∂μ + L z := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  refine ⟨e.symm.toContinuousLinearMap.comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (TauCeti.covMatrix (μ.map e)))), ?_⟩
  have hG : IsGaussian (μ.map e) := isGaussian_map_equiv e
  have h1 : μ.map e = _ := TauCeti.Probability.eq_multivariateGaussian_covMatrix (μ.map e)
  have h2 : e.symm (∫ x, x ∂μ.map e) = ∫ x, x ∂μ := by
    rw [integral_map (by fun_prop) (by fun_prop), ContinuousLinearEquiv.integral_comp_comm]
    simp
  calc μ = (μ.map e).map e.symm := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; simp
    _ = _ := congrArg (Measure.map e.symm) h1
    _ = _ := by
        rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1 with z
        simp [h2]

omit [FiniteDimensional ℝ E] [IsGaussian μ] in
/-- The dual norm of `D ∘ L` is the variance of `D` under the Gaussian law with the linear part
`L`. -/
private theorem norm_comp_sq_eq_variance {L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E}
    (hL : μ = (stdGaussian _).map fun z ↦ ∫ x, x ∂μ + L z) (D : E →L[ℝ] ℝ) :
    ‖D.comp L‖ ^ 2 = Var[D; μ] := by
  rw [hL, variance_map (by fun_prop) (by fun_prop)]
  have h2 : (⇑D ∘ fun z ↦ ∫ x, x ∂μ + L z) = fun z ↦ D (∫ x, x ∂μ) + (D.comp L) z := by
    ext z
    simp
  rw [h2, variance_const_add (by fun_prop), variance_dual_stdGaussian]

/-- A map that carries the standard Gaussian law to `μ` and transforms the norm of the gradient into
the variance of the derivative. -/
private theorem IsGaussian.exists_measurePreserving_norm_fderiv_sq :
    ∃ A : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E, ContDiff ℝ ∞ A ∧
      MeasurePreserving A (stdGaussian _) μ ∧ ∀ f : E → ℝ, Differentiable ℝ f →
        ∀ z, ‖fderiv ℝ (fun z ↦ f (A z)) z‖ ^ 2 = Var[fderiv ℝ f (A z); μ] := by
  obtain ⟨L, hL⟩ := IsGaussian.exists_eq_map_stdGaussian μ
  refine ⟨fun z ↦ ∫ x, x ∂μ + L z, by fun_prop, ⟨by fun_prop, hL.symm⟩, fun f hf z ↦ ?_⟩
  rw [← norm_comp_sq_eq_variance μ hL]
  exact congrArg (‖·‖ ^ 2)
    ((hf _).hasFDerivAt.comp z (L.hasFDerivAt.const_add (∫ x, x ∂μ))).fderiv

/-- **The Poincaré inequality for a general Gaussian law:** `Var f ≤ ∫ Var[f'(x)] dμ(x)`. If `μ` has
the covariance `Γ`, the variance of the linear functional `f'(x)` is `⟨Γ ∇f(x), ∇f(x)⟩`. The
function is locally Lipschitz and differentiable almost everywhere for `μ`, which may be degenerate.
-/
theorem IsGaussian.memLp_two_and_variance_le (hf : LocallyLipschitz f)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x) (hi : Integrable (fun x ↦ Var[fderiv ℝ f x; μ]) μ) :
    MemLp f 2 μ ∧ Var[f; μ] ≤ ∫ x, Var[fderiv ℝ f x; μ] ∂μ := by
  obtain ⟨L, hL⟩ := IsGaussian.exists_eq_map_stdGaussian μ
  simp only [← norm_comp_sq_eq_variance μ hL] at hi ⊢
  have h := memLp_and_variance_le_integral_norm_fderiv_comp_sq_map_stdGaussian (∫ x, x ∂μ) L hf
  rw [← hL] at h
  exact h hd hi

/-- **The logarithmic Sobolev inequality for a general Gaussian law:**
`Ent (f²) ≤ 2 ∫ Var[f'(x)] dμ(x)`, for `C¹` functions. -/
theorem IsGaussian.integrable_sq_mul_log_sq_and_entropy_sq_le (hf : ContDiff ℝ 1 f)
    (hdf : Integrable (fun x ↦ Var[fderiv ℝ f x; μ]) μ) :
    Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ ∧
      μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * ∫ x, Var[fderiv ℝ f x; μ] ∂μ := by
  obtain ⟨A, hAc, hA, hd⟩ := IsGaussian.exists_measurePreserving_norm_fderiv_sq μ
  have hg : ContDiff ℝ 1 fun z ↦ f (A z) := hf.comp (hAc.of_le (mod_cast le_top))
  have hD := hd f (hf.differentiable one_ne_zero)
  have hdg : MemLp (fun z ↦ ‖fderiv ℝ (fun z ↦ f (A z)) z‖) 2 (stdGaussian _) := by
    refine (memLp_two_iff_integrable_sq
      (hg.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable).2 ?_
    simp only [hD]
    exact hA.integrable_comp_of_integrable hdf
  have hL2 := (IsGaussian.memLp_two_and_variance_le μ hf.locallyLipschitz
    (.of_forall (hf.differentiable one_ne_zero)) hdf).1.comp_measurePreserving hA
  have hLS := TauCeti.Probability.logSobolevInequality_stdGaussian
    (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have h1 := hLS.integrable_sq_mul_log_sq hg hL2 hdg
  have key := hLS.apply_of_contDiff_one hg hL2 hdg
  simp only [hD, mul_one] at key
  have hc := hf.continuous
  have hm : AEStronglyMeasurable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [← hA.map_eq] at hm ⊢
    exact (integrable_map_measure hm hA.aemeasurable).2 h1
  · rw [← hA.entropy_comp (g := fun x ↦ f x ^ 2) (by fun_prop)]
    refine key.trans_eq (congrArg (2 * ·) ?_)
    exact (HasLaw.mk hA.aemeasurable hA.map_eq).integral_comp hdf.1

/-- **Exponential moments for a general Gaussian law**, from the exponential moments of the variance
of the derivative: if `t > 0` and `t² < 2 a`, then
`log E exp (t f) ≤ t E f + t² / (2 a - t²) log E exp (a Var[f'])`. -/
theorem IsGaussian.integrable_exp_and_cgf_le (hf : ContDiff ℝ 1 f) {a t : ℝ} (ht : 0 < t)
    (hta : t ^ 2 < 2 * a) (ha : Integrable (fun x ↦ Real.exp (a * Var[fderiv ℝ f x; μ])) μ) :
    Integrable (fun x ↦ Real.exp (t * f x)) μ ∧
      cgf f μ t ≤ t * ∫ x, f x ∂μ + t ^ 2 / (2 * a - t ^ 2) *
        cgf (fun x ↦ Var[fderiv ℝ f x; μ]) μ a := by
  obtain ⟨A, hAc, hA, hd⟩ := IsGaussian.exists_measurePreserving_norm_fderiv_sq μ
  have hg : ContDiff ℝ 1 fun z ↦ f (A z) := hf.comp (hAc.of_le (mod_cast le_top))
  have hD := hd f (hf.differentiable one_ne_zero)
  have hLS := TauCeti.Probability.logSobolevInequality_stdGaussian
    (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have key := hLS.integrable_exp_and_cgf_le one_pos hg (fun z ↦ (hD z).le) ht (by rwa [one_mul])
    (by simpa only [Function.comp_def] using hA.integrable_comp_of_integrable ha)
  have hc := hf.continuous
  have hm : AEStronglyMeasurable (fun x ↦ Real.exp (t * f x)) μ :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  have hlaw : HasLaw A μ (stdGaussian _) := ⟨hA.aemeasurable, hA.map_eq⟩
  have e1 := hlaw.integral_comp hm
  have e2 := hlaw.integral_comp ha.1
  have e3 := hlaw.integral_comp (hc.aestronglyMeasurable (μ := μ))
  simp only [Function.comp_def] at e1 e2 e3
  simp only [one_mul, cgf, mgf, e1, e2, e3] at key ⊢
  refine ⟨?_, key.2⟩
  rw [← hA.map_eq] at hm ⊢
  exact (integrable_map_measure hm hA.aemeasurable).2 key.1

/-- **Beckner's inequality for a general Gaussian law:** for a `C¹` function `f` and `1 ≤ r ≤ 2`,
`E f² - (E |f| ^ r) ^ (2 / r) ≤ (2 - r) ∫ Var[f'(x)] dμ(x)`. -/
theorem IsGaussian.integral_sq_sub_rpow_integral_le (hf : ContDiff ℝ 1 f)
    (hdf : Integrable (fun x ↦ Var[fderiv ℝ f x; μ]) μ) {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    ∫ x, f x ^ 2 ∂μ - (∫ x, |f x| ^ r ∂μ) ^ (2 / r) ≤
      (2 - r) * ∫ x, Var[fderiv ℝ f x; μ] ∂μ := by
  obtain ⟨A, hAc, hA, hd⟩ := IsGaussian.exists_measurePreserving_norm_fderiv_sq μ
  have hD := hd f (hf.differentiable one_ne_zero)
  have key := integral_sq_sub_rpow_integral_le_integral_norm_fderiv_sq_stdGaussian
    (hf.comp (hAc.of_le (mod_cast le_top))).locallyLipschitz
    (by simpa only [Function.comp_def, hD] using hA.integrable_comp_of_integrable hdf) h1 h2
  have hc := hf.continuous
  have hlaw : HasLaw A μ (stdGaussian _) := ⟨hA.aemeasurable, hA.map_eq⟩
  have e1 := hlaw.integral_comp (hc.pow 2).aestronglyMeasurable
  have e2 := hlaw.integral_comp (f := fun x ↦ |f x| ^ r)
    (hc.abs.rpow_const fun _ ↦ .inr (zero_le_one.trans h1)).aestronglyMeasurable
  have e3 := hlaw.integral_comp hdf.1
  simp only [Function.comp_def, Pi.pow_apply] at e1 e2 e3
  simpa only [Function.comp_def, hD, e1, e2, e3] using key

end ProbabilityTheory
