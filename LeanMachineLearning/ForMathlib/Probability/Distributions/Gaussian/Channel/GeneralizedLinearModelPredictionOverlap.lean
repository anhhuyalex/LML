/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelSignObservation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Bayes.TwoSampleDensity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapTerm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelTwoSamples
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The optimal prediction in a generalized linear model and the overlap

The optimal prediction of `k s`, where `s` is the input of a new observation, is the posterior mean
of `k s`. Its mean square is a mean over the signal `X` and a sample `x` of the posterior law: for a
new row `u` of the design, average the product of `k` at the inputs `n ^ (-1/2) ⟨u, X⟩` and
`n ^ (-1/2) ⟨u, x⟩`. The two inputs are centred Gaussian variables. Their variances are the
normalized squared norms of `X` and `x`, and their covariance is the overlap.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.glmPredictionSecondMoment_eq_integral_glmJointLaw`: the
  mean square of the optimal prediction as a mean over the signal and a sample.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 5.1.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

local notation "γ" => Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1

local notation "𝒟" => Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The interpolating model without noise and side channel projects to the original model. -/
private theorem measurePreserving_glm_projection :
    MeasurePreserving (fun p : ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ×
        (((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ))) =>
      ((p.1.1, fun (j : κ) (i : ι) => p.1.2 (.inl (j, i))), (p.2.1.1, p.2.2.1)))
      (((Measure.pi fun _ : κ => ν).prod γ).prod (Measure.prod 𝒫 𝒫))
      (((Measure.pi fun _ : κ => ν).prod 𝒟).prod
        ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ))) := by
  have h1 := (TauCeti.measurePreserving_curry fun (_ : κ) (_ : ι) => gaussianReal 0 1).comp
    (measurePreserving_fst.comp
      (measurePreserving_sumPiEquivProdPi (ι := κ × ι) (ι' := κ ⊕ ι) fun _ => gaussianReal 0 1))
  have h2 : MeasurePreserving (Prod.fst : (ι → ℝ) × (κ → ℝ) → ι → ℝ) 𝒫
      (Measure.pi fun _ : ι => μ) := measurePreserving_fst
  exact ((MeasurePreserving.id (Measure.pi fun _ : κ => ν)).prod h1).prod (h2.prod h2)

omit [MeasurableSpace Y] in
/-- The densities of two samples agree along the projection. -/
private theorem twoSampleDensity_glm_projection (p : ((κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ×
    (((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)))) :
    twoSampleDensity 𝒫 (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ => glmProductLikelihood f z.1
        (glmStatistic ξ.1 ξ.2 (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 z.2))) p =
      twoSampleDensity (Measure.pi fun _ : ι => μ) (fun (z : (κ → Y) × (κ → ι → ℝ)) (x : ι → ℝ) =>
          ∏ j, f (z.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i))
        ((p.1.1, fun j i => p.1.2 (.inl (j, i))), (p.2.1.1, p.2.2.1)) := by
  have h (ξ : (ι → ℝ) × (κ → ℝ)) : glmProductLikelihood f p.1.1
      (glmStatistic ξ.1 ξ.2 (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 p.1.2)) =
        ∏ j, f (p.1.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, p.1.2 (.inl (j, i)) * ξ.1 i) := by
    simp [glmProductLikelihood_def, glmStatistic_apply, glmParam_def, mul_assoc, ← Finset.mul_sum]
  simp only [twoSampleDensity_def, h]
  rw [integral_fun_fst (μ := Measure.pi fun _ : ι => μ)
    (ν := Measure.pi fun _ : κ => gaussianReal 0 1) fun x : ι → ℝ =>
      ∏ j, f (p.1.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, p.1.2 (.inl (j, i)) * x i)]
  simp

/-- The mean of a product of two values of a bounded function is a bounded measurable function. -/
private theorem measurable_integral_mul_and_norm_le {U X : Type*} [MeasurableSpace U]
    [MeasurableSpace X] {τ : Measure U} [IsProbabilityMeasure τ] {k : U → X → ℝ}
    (hk : Measurable (Function.uncurry k)) {K : ℝ} (hK : ∀ u x, |k u x| ≤ K) :
    Measurable (fun v : X × X => ∫ u, k u v.1 * k u v.2 ∂τ) ∧
      ∀ v : X × X, ‖∫ u, k u v.1 * k u v.2 ∂τ‖ ≤ K * K := by
  refine ⟨((hk.comp (f := fun p : (X × X) × U => (p.2, p.1.1)) (by fun_prop)).mul
    (hk.comp (f := fun p : (X × X) × U => (p.2, p.1.2)) (by fun_prop))).integral_prod_right',
    fun v => (norm_integral_le_of_norm_le_const (C := K * K) (.of_forall fun u => ?_)).trans
      (by simp)⟩
  rw [norm_mul]
  exact mul_le_mul (hK _ _) (hK _ _) (abs_nonneg _) ((abs_nonneg _).trans (hK u v.1))

omit [IsProbabilityMeasure μ] [SigmaFinite ν] in
/-- The input of a channel as a function of the row `u` of the design and the signal `x`. -/
private theorem measurable_comp_input {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (Function.uncurry fun (u x : ι → ℝ) =>
      k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * x i)) :=
  hk.comp (f := fun w : (ι → ℝ) × (ι → ℝ) => (√(Fintype.card ι))⁻¹ * ∑ i, w.1 i * w.2 i)
    (by fun_prop)

/-- The mean square of the optimal prediction in terms of two samples of the posterior law. -/
private theorem glmPredictionSecondMoment_eq_integral_twoSampleDensity
    (hi : Integrable (twoSampleDensity (Measure.pi fun _ : ι => μ)
      fun (z : (κ → Y) × (κ → ι → ℝ)) (x : ι → ℝ) =>
        ∏ j, f (z.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i))
      (((Measure.pi fun _ : κ => ν).prod 𝒟).prod
        ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ))))
    {k : ℝ → ℝ} (hk : Measurable k) {K : ℝ} (hK : ∀ s, |k s| ≤ K) :
    glmPredictionSecondMoment κ ι μ ν f k =
      ∫ p, twoSampleDensity (Measure.pi fun _ : ι => μ)
          (fun (z : (κ → Y) × (κ → ι → ℝ)) (x : ι → ℝ) =>
            ∏ j, f (z.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i)) p *
        ∫ u : ι → ℝ, k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * p.2.1 i) *
          k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * p.2.2 i) ∂(Measure.pi fun _ => gaussianReal 0 1)
        ∂((Measure.pi fun _ : κ => ν).prod 𝒟).prod
          ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ)) := by
  obtain ⟨h1, h2⟩ := integrable_and_integral_mul_sq_integral_div_eq
    (τ := Measure.pi fun _ : ι => gaussianReal 0 1) hi (measurable_comp_input hk) fun _ _ => hK _
  rw [← h2]
  -- the definition integrates over the design before the observations
  have hS := ((MeasurePreserving.id (Measure.pi fun _ : ι => gaussianReal 0 1)).prod
    (Measure.measurePreserving_swap (μ := 𝒟) (ν := Measure.pi fun _ : κ => ν))).comp
      (measurePreserving_prodAssoc (Measure.pi fun _ : ι => gaussianReal 0 1) 𝒟
        (Measure.pi fun _ : κ => ν))
  refine Eq.trans ?_ ((integral_prod _ (hS.integrable_comp_of_integrable h1)).symm.trans
    (hS.integral_comp_of_aestronglyMeasurable h1.aestronglyMeasurable))
  simp only [glmPredictionSecondMoment_def, glmLikelihood_def, Matrix.of_apply]
  rfl

namespace IsRegularOutputChannel

variable {C m M : Y → ℝ} (hf : IsRegularOutputChannel ν f C m M) {B : ℝ} (hB : ∀ᵐ x ∂μ, |x| ≤ B)
  {k : ℝ → ℝ} (hk : Measurable k) {K : ℝ} (hK : ∀ s, |k s| ≤ K)
include hf hB hk hK

/-- **The mean square of the optimal prediction is a mean over the signal and a sample of its
posterior law.** -/
theorem glmPredictionSecondMoment_eq_integral_glmJointLaw :
    glmPredictionSecondMoment κ ι μ ν f k =
      ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), (∫ u : ι → ℝ, k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * z.1.2.1 i) *
          k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * ξ.1 i) ∂Measure.pi fun _ => gaussianReal 0 1)
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ (√(Fintype.card ι))⁻¹ 0 0 0 := by
  have hfc (y : Y) := (hf.hasLogBoundedDerivs y).contDiff.continuous
  have hhc (y : κ → Y) : Continuous (glmProductLikelihood f y) := by
    rw [funext (glmProductLikelihood_def f y)]
    fun_prop
  have hi := integrable_twoSampleDensity_glmParam (ι := ι) hB
    (measurable_glmProductLikelihood (κ := κ) hf.measurable_density) hhc
    (fun y => Finset.prod_pos fun j _ => hf.lower_pos (y j))
    (glmProductLikelihood_mem_Icc hf.lower_pos hf.mem_Icc)
    (.fintype_prod fun _ => hf.integrable_upper) (√(Fintype.card ι))⁻¹ 0 0 0
  have hT := measurePreserving_glm_projection (κ := κ) (ι := ι) (μ := μ) (ν := ν)
  have hLm : Measurable (Function.uncurry fun (z : (κ → Y) × (κ → ι → ℝ)) (x : ι → ℝ) =>
      ∏ j, f (z.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i)) :=
    Finset.measurable_fun_prod _ fun j _ => hf.measurable_density.comp
      (f := fun w : ((κ → Y) × (κ → ι → ℝ)) × (ι → ℝ) =>
        (w.1.1 j, (√(Fintype.card ι))⁻¹ * ∑ i, w.1.2 j i * w.2 i)) (by fun_prop)
  -- the mean of the product of the two predicted values, over a new row of the design
  obtain ⟨F, hF⟩ : ∃ F : (ι → ℝ) × (ι → ℝ) → ℝ, ∀ a b, ∫ u : ι → ℝ,
      k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * a i) * k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * b i)
        ∂(Measure.pi fun _ => gaussianReal 0 1) = F (a, b) :=
    ⟨fun v => ∫ u : ι → ℝ, k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * v.1 i) *
      k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * v.2 i) ∂(Measure.pi fun _ => gaussianReal 0 1),
      fun _ _ => rfl⟩
  obtain ⟨hFm, hFb⟩ := measurable_integral_mul_and_norm_le
    (τ := Measure.pi fun _ : ι => gaussianReal 0 1) (measurable_comp_input (ι := ι) hk)
      fun _ _ => hK _
  simp only [hF, Prod.mk.eta] at hFm hFb
  have hm := measurable_twoSampleDensity (μ := Measure.pi fun _ : ι => μ) hLm
  have hi' := (hT.integrable_comp hm.aestronglyMeasurable).1
    (hi.congr (.of_forall twoSampleDensity_glm_projection))
  have h1 := integral_integral_tilted_glmJointLaw_eq (κ := κ) (ι := ι) (ν := ν) (μ := μ)
    hf.measurable_density hf.density_pos (√(Fintype.card ι))⁻¹ 0 0 0
    (F := fun v => F (v.1.1, v.2.1)) (hFm.comp (by fun_prop)).stronglyMeasurable
      (hi.mul_bdd (hFm.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun p => hFb _))
  rw [glmPredictionSecondMoment_eq_integral_twoSampleDensity hi' hk hK]
  simp only [hF, Prod.mk.eta]
  refine Eq.trans ?_ h1.symm
  simp only [smul_eq_mul, twoSampleDensity_glm_projection]
  exact (hT.integral_comp_of_aestronglyMeasurable (g := fun p => twoSampleDensity _ _ p * F p.2)
    (hm.mul (hFm.comp measurable_snd)).aestronglyMeasurable).symm

end IsRegularOutputChannel

end ProbabilityTheory
