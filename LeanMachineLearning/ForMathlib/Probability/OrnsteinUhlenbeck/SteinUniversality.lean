/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.OrnsteinUhlenbeck.Generator
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LindebergReplacement
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.PotentialDerivatives
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.SteinMethod

/-!
# Universality by Stein's method

Let `X` have independent coordinates with mean zero, variance one and finite third moments, and let
`G` be a standard Gaussian vector. Integrating out one coordinate at a time, a third-order Taylor
expansion shows that `𝔼 X_i ∂ᵢg(X)` is close to `𝔼 ∂ᵢ²g(X)`, which is Gaussian integration by parts
up to an error. So `𝔼 L g(X)` is small for the Ornstein-Uhlenbeck generator `L`. For the potential
`g = 𝒢 f` it is equal to `𝔼 f(G) - 𝔼 f(X)`, which compares the two laws.

Only the third derivatives `∂ᵢ³` along the coordinate axes enter the bounds.

## Main results

* `ProbabilityTheory.abs_integral_ouGenerator_pi_le`: the bound for `𝔼 L g(X)`.
* `ProbabilityTheory.abs_integral_pi_sub_integral_stdGaussian_le`: universality,
  `|𝔼 f(X) - 𝔼 f(G)| ≤ (1 / 2) ∑ᵢ ‖∂ᵢ³f‖_∞ 𝔼 |X_i|³`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Example 9.14.
-/

open MeasureTheory Function TauCeti.Probability
open scoped NNReal

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]

/-- A coordinate with a finite third moment is integrable. -/
private theorem integrable_eval_pi {i : ι} (h3 : Integrable (fun x ↦ |x| ^ 3) (P i)) :
    Integrable (fun x : ι → ℝ ↦ x i) (Measure.pi P) := by
  refine (measurePreserving_eval P i).integrable_comp_of_integrable (g := id) ?_
  refine (integrable_norm_iff aestronglyMeasurable_id).1 ?_
  simpa using integrable_norm_pow_of_le (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    (by norm_num : 1 ≤ 3) h3

/-- **Approximate Gaussian integration by parts in one coordinate.** -/
private theorem abs_integral_iteratedDeriv_sub_le [DecidableEq ι] (i : ι)
    (h3 : Integrable (fun x ↦ |x| ^ 3) (P i)) (h1 : ∫ x, x ∂P i = 0) (h2 : ∫ x, x ^ 2 ∂P i = 1)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 3 g) {B₁ B₂ K : ℝ}
    (hB₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ B₁) (hB₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B₂)
    (hK : ∀ x, |iteratedFDeriv ℝ 3 g x fun _ ↦ EuclideanSpace.single i 1| ≤ K) :
    Integrable (fun x : ι → ℝ ↦ x i * fderiv ℝ g (.toLp 2 x) (EuclideanSpace.single i 1))
        (Measure.pi P) ∧
      Integrable (fun x : ι → ℝ ↦ fderiv ℝ (fderiv ℝ g) (.toLp 2 x) (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) (Measure.pi P) ∧
      ‖∫ x : ι → ℝ, x i * fderiv ℝ g (.toLp 2 x) (EuclideanSpace.single i 1) ∂Measure.pi P -
        ∫ x : ι → ℝ, fderiv ℝ (fderiv ℝ g) (.toLp 2 x) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) ∂Measure.pi P‖ ≤ 3 / 2 * K * ∫ x, |x| ^ 3 ∂P i := by
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have hg1 : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := hg1.fderiv_right (by norm_num)
  have c1 : Continuous fun x ↦ fderiv ℝ g x e := hg1.continuous.clm_apply continuous_const
  have c2 : Continuous fun x ↦ fderiv ℝ (fderiv ℝ g) x e e :=
    (hg2.continuous.clm_apply continuous_const).clm_apply continuous_const
  have I1 : Integrable (fun x : ι → ℝ ↦ x i * fderiv ℝ g (.toLp 2 x) e) (Measure.pi P) :=
    (integrable_eval_pi h3).mul_bdd (c := B₁)
      (c1.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (ContinuousLinearMap.le_of_opNorm_le _ (hB₁ _) e).trans (by simp [he]))
  have I2 : Integrable (fun x : ι → ℝ ↦ fderiv ℝ (fderiv ℝ g) (.toLp 2 x) e e) (Measure.pi P) :=
    .of_bound (c2.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable B₂ (ae_of_all _ fun x ↦
      ((fderiv ℝ (fderiv ℝ g) (.toLp 2 x) e).le_opNorm e).trans (by
        rw [he, mul_one]
        exact (ContinuousLinearMap.le_of_opNorm_le _ (hB₂ _) e).trans (by simp [he])))
  refine ⟨I1, I2, ?_⟩
  refine (norm_integral_pi_sub_le_of_update P i I1 I2
    (integrable_const (3 / 2 * K * ∫ x, |x| ^ 3 ∂P i)) fun x ↦ ?_).trans_eq
    (by simp)
  let γ (t : ℝ) : EuclideanSpace ℝ ι := .toLp 2 (update x i t)
  have hγ (t : ℝ) : HasDerivAt γ e t :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_update x i t)
  have d1 (t : ℝ) : HasDerivAt (fun t ↦ fderiv ℝ g (γ t) e)
      (fderiv ℝ (fderiv ℝ g) (γ t) e e) t := by
    simpa using (((hg1.differentiable (by simp)) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ t)).clm_apply (hasDerivAt_const t e)
  have d2 (t : ℝ) : HasDerivAt (fun t ↦ fderiv ℝ (fderiv ℝ g) (γ t) e e)
      (iteratedFDeriv ℝ 3 g (γ t) fun _ ↦ e) t := by
    have h := ((((hg2.differentiable (by simp)) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ t)).clm_apply (hasDerivAt_const t e)).clm_apply (hasDerivAt_const t e)
    simpa [iteratedFDeriv_succ_apply_right, Fin.init] using h
  have hL (t : ℝ) : ‖fderiv ℝ (fderiv ℝ g) (γ t) e e - fderiv ℝ (fderiv ℝ g) (γ 0) e e‖ ≤
      K * |t| := by
    simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (d2 t).hasDerivWithinAt) (fun t _ ↦ hK (γ t)) (Set.mem_univ 0) (Set.mem_univ t)
  have h := norm_integral_smul_sub_integral_sq_smul_integral_deriv_le h3 h1 d1 hL
  simpa [h2, γ] using h

/-- **Stein's identity holds approximately for independent coordinates.** Let `P i` be laws on `ℝ`
with mean zero, variance one and finite third moments, and let `g` be of class `C³` with bounded
first and second derivatives, and with third derivative along the `i`-th axis at most `K i`. Then
`|𝔼 L g(X)| ≤ (3 / 2) ∑ i, K i 𝔼 |X i|³` for `X ~ ⨂ P i`, where `L` is the Ornstein-Uhlenbeck
generator. -/
theorem abs_integral_ouGenerator_pi_le [DecidableEq ι]
    (h3 : ∀ i, Integrable (fun x ↦ |x| ^ 3) (P i)) (h1 : ∀ i, ∫ x, x ∂P i = 0)
    (h2 : ∀ i, ∫ x, x ^ 2 ∂P i = 1) {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 3 g)
    {B₁ B₂ : ℝ} (hB₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ B₁) (hB₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B₂)
    {K : ι → ℝ} (hK : ∀ i x, |iteratedFDeriv ℝ 3 g x fun _ ↦ EuclideanSpace.single i 1| ≤ K i) :
    |∫ x : ι → ℝ, ouGenerator g (.toLp 2 x) ∂Measure.pi P| ≤
      3 / 2 * ∑ i, K i * ∫ x, |x| ^ 3 ∂P i := by
  have h (i : ι) := abs_integral_iteratedDeriv_sub_le i (h3 i) (h1 i) (h2 i) hg hB₁ hB₂ (hK i)
  simp only [ouGenerator_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ by exact (h i).2.1.sub (h i).1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [integral_sub (h i).2.1 (h i).1, abs_sub_comm, ← mul_assoc]
  exact (h i).2.2

/-- **Universality by Stein's method.** Let `X` have independent coordinates with mean zero,
variance one and finite third moments, and let `f` be of class `C³` with bounded derivatives. If the
third derivative of `f` along the `i`-th axis is at most `K i`, then
`|𝔼 f(X) - 𝔼 f(G)| ≤ (1 / 2) ∑ i, K i 𝔼 |X i|³` for a standard Gaussian vector `G`. -/
theorem abs_integral_pi_sub_integral_stdGaussian_le [DecidableEq ι]
    (h3 : ∀ i, Integrable (fun x ↦ |x| ^ 3) (P i)) (h1 : ∀ i, ∫ x, x ∂P i = 0)
    (h2 : ∀ i, ∫ x, x ^ 2 ∂P i = 1) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (hB : ∀ j ≤ 3, 1 ≤ j → ∃ B, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {K : ι → ℝ} (hK : ∀ i x, |iteratedFDeriv ℝ 3 f x fun _ ↦ EuclideanSpace.single i 1| ≤ K i) :
    |∫ x : ι → ℝ, f (.toLp 2 x) ∂Measure.pi P - ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)| ≤
      1 / 2 * ∑ i, K i * ∫ x, |x| ^ 3 ∂P i := by
  obtain ⟨B₁, hB₁⟩ := hB 1 (by norm_num) le_rfl
  obtain ⟨B₂, hB₂⟩ := hB 2 (by norm_num) (by norm_num)
  have hL : LipschitzWith B₁.toNNReal f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by simp)) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (by simpa using hB₁ y : ‖fderiv ℝ f y‖ ≤ B₁).trans (Real.le_coe_toNNReal B₁)
  have hm : Measurable fun x : ι → ℝ ↦ WithLp.toLp 2 x := by fun_prop
  have hμ : Integrable f ((Measure.pi P).map fun x ↦ WithLp.toLp 2 x) := by
    rw [integrable_map_measure hf.continuous.aestronglyMeasurable hm.aemeasurable]
    exact hL.integrable_comp (integrable_piLp_iff.2 fun i ↦ integrable_eval_pi (h3 i))
  have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi P) hm.aemeasurable).2 inferInstance
  have hS := integral_sub_integral_stdGaussian_eq hL hμ
  have hg := (contDiff_ouPotential_and_iteratedFDeriv_apply 2 hf hB).1
  have b1 := norm_iteratedFDeriv_ouPotential_le 0 (hf.of_le (by norm_num))
    (fun j hj ↦ hB j (by lia)) hB₁
  have b2 := norm_iteratedFDeriv_ouPotential_le 1 (hf.of_le (by norm_num))
    (fun j hj ↦ hB j (by lia)) hB₂
  have b3 (i : ι) := abs_iteratedFDeriv_ouPotential_apply_le 2 hf hB
    (fun _ ↦ EuclideanSpace.single i 1) (hK i)
  have hB2 (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ (fderiv ℝ (ouPotential f)) x‖ ≤ B₂ / 2 := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    simpa [one_add_one_eq_two] using b2 x
  have h := abs_integral_ouGenerator_pi_le h3 h1 h2 hg (B₁ := B₁) (by simpa using b1) hB2 b3
  rw [integral_map hm.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable
      (hg.of_le (by norm_num)).continuous_ouGenerator.aestronglyMeasurable] at hS
  rw [hS, abs_neg]
  refine h.trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  norm_num
  ring

end ProbabilityTheory
