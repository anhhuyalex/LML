/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelSignObservation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapLaw
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyProductDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Bayes.ObservationExchange
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.PairMeasurableContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Bayes.TwoSampleDensity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapTerm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelTwoSamples
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Moments.Pi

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
* `IsRegularOutputChannel.tendsto_glmPredictionSecondMoment_sub_integral_glmOverlapLaw`:
  in the limit it is the mean of a function of the overlap.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 5.1.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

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

/-- The mean of the product of `k` at two linear forms of a standard Gaussian vector. -/
private theorem integral_comp_input_mul_comp_input {k : ℝ → ℝ} (hk : Measurable k)
    (a b : ι → ℝ) :
    ∫ u : ι → ℝ, k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * a i) *
        k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * b i) ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (Matrix.of fun r s => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ![a, b] r i * ![a, b] s i) := by
  have hS : (Matrix.of fun r s => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ![a, b] r i * ![a, b] s i) =
      (Matrix.of fun r s => ((√(Fintype.card ι))⁻¹ • ![a, b] r) ⬝ᵥ
        ((√(Fintype.card ι))⁻¹ • ![a, b] s)) := by
    ext r s
    simp only [Matrix.of_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, mul_self_sqrt (Nat.cast_nonneg _)]
    rfl
  have hm : Measurable fun ξ : ι → ℝ => WithLp.toLp 2 fun r : Fin 2 =>
      ((√(Fintype.card ι))⁻¹ • ![a, b] r) ⬝ᵥ ξ :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun r => by
      simp only [dotProduct]
      fun_prop)
  have hF : Measurable fun x : EuclideanSpace ℝ (Fin 2) => k (x 0) * k (x 1) :=
    (hk.comp (PiLp.continuous_apply 2 _ 0).measurable).mul
      (hk.comp (PiLp.continuous_apply 2 _ 1).measurable)
  rw [hS, ← map_toLp_dotProduct_pi_gaussianReal,
    integral_map hm.aemeasurable hF.aestronglyMeasurable]
  simp only [dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc, mul_comm (a _), mul_comm (b _)]

/-- A normalized Gram matrix is positive semidefinite. -/
private theorem posSemidef_normalized_gram (a : Fin 2 → ι → ℝ) :
    (Matrix.of fun r s => (Fintype.card ι : ℝ)⁻¹ * ∑ i, a r i * a s i).PosSemidef := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose (Matrix.of a)).smul
    (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)))
  convert h using 1
  ext r s
  simp [Matrix.mul_apply]

/-- The weak law of large numbers for the normalized squared norm of a vector with independent
bounded coordinates. -/
theorem measureReal_le_abs_inv_card_mul_sum_mul_self_sub_le [Nonempty ι] {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : ι => μ).real {x | t ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i * x i -
      ∫ x, x ^ 2 ∂μ|} ≤ Var[fun x => x ^ 2; μ] / (Fintype.card ι * t ^ 2) := by
  have h4 : MemLp (fun x : ℝ => x ^ 2) 2 μ := .of_bound (by fun_prop) (B ^ 2)
    (hB.mono fun x hx => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg x) hx 2)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := ι) h4 ht)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))] at h
  simpa only [div_eq_inv_mul, sq, measureReal_def] using h

omit [SigmaFinite ν] in
/-- Vectors with independent coordinates of second moment `ρ`: apart from a set of small measure,
the normalized squared norm is close to `ρ`, and it vanishes if `ρ = 0`. -/
private theorem measurableSet_and_measureReal_normalized_norm_sq_le [Nonempty ι] {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {t : ℝ} (ht : 0 < t) :
    MeasurableSet {x : ι → ℝ | |(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i * x i - ∫ x, x ^ 2 ∂μ| < t ∧
        (∫ x, x ^ 2 ∂μ = 0 → (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i * x i = 0)}ᶜ ∧
      (Measure.pi fun _ : ι => μ).real {x | |(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i * x i -
        ∫ x, x ^ 2 ∂μ| < t ∧ (∫ x, x ^ 2 ∂μ = 0 →
          (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i * x i = 0)}ᶜ ≤
        Var[fun x => x ^ 2; μ] / (Fintype.card ι * t ^ 2) := by
  have hm : Measurable fun x : ι → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i * x i := by fun_prop
  have h1 : MeasurableSet {x : ι → ℝ |
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i * x i - ∫ x, x ^ 2 ∂μ| < t} :=
    measurableSet_lt (by fun_prop) measurable_const
  refine ⟨(h1.inter (.imp (.const (∫ x, x ^ 2 ∂μ = 0))
    (hm (measurableSet_singleton 0)))).compl, ?_⟩
  refine le_trans ?_ (measureReal_le_abs_inv_card_mul_sum_mul_self_sub_le (ι := ι) hB ht)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have h0 : ∫ x, x ^ 2 ∂μ = 0 → ∀ᵐ x ∂Measure.pi fun _ : ι => μ, ∀ i, x i = 0 := fun h => by
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg x)
      (TauCeti.integrable_pow_of_ae_abs_le hB 2)).1 h
    exact ae_all_iff.2 fun i =>
      (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae
        (h1.mono fun x hx => pow_eq_zero_iff two_ne_zero |>.1 hx)
  by_cases hρ : ∫ x, x ^ 2 ∂μ = 0
  · filter_upwards [h0 hρ] with x hx h
    exact absurd ⟨by simpa [hx, hρ] using ht, fun _ => by simp [hx]⟩ h
  · exact .of_forall fun x h => not_lt.1 fun h1 => h ⟨h1, fun h2 => absurd h2 hρ⟩

namespace IsRegularOutputChannel

variable {C m M : Y → ℝ} (hf : IsRegularOutputChannel ν f C m M) {B : ℝ} (hB : ∀ᵐ x ∂μ, |x| ≤ B)
  {k : ℝ → ℝ} (hk : Measurable k) {K : ℝ} (hK : ∀ s, |k s| ≤ K)
include hf

omit [SigmaFinite ν] [IsProbabilityMeasure μ] in
/-- The likelihood is a measurable function of the observations, the design and the signal. -/
private theorem measurable_design_likelihood :
    Measurable (Function.uncurry fun (z : (κ → Y) × (κ → ι → ℝ)) (x : ι → ℝ) =>
      ∏ j, f (z.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i)) :=
  Finset.measurable_fun_prod _ fun j _ => hf.measurable_density.comp
    (f := fun w : ((κ → Y) × (κ → ι → ℝ)) × (ι → ℝ) =>
      (w.1.1 j, (√(Fintype.card ι))⁻¹ * ∑ i, w.1.2 j i * w.2 i)) (by fun_prop)

omit [IsProbabilityMeasure μ] in
/-- The likelihood of the original model is a probability density. -/
private theorem integral_design_likelihood_eq_one (x : ι → ℝ) :
    ∫ z : (κ → Y) × (κ → ι → ℝ), ∏ j, f (z.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i)
      ∂(Measure.pi fun _ : κ => ν).prod
        (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) = 1 := by
  have h1 (D : κ → ι → ℝ) : ∫ y : κ → Y, ∏ j, f (y j) ((√(Fintype.card ι))⁻¹ * ∑ i, D j i * x i)
      ∂Measure.pi (fun _ : κ => ν) = 1 :=
    integral_pi_prod_eq_one (p := fun j y => f y ((√(Fintype.card ι))⁻¹ * ∑ i, D j i * x i))
      fun _ => hf.integral_eq_one _
  have hm : Measurable (Function.uncurry fun (y : κ → Y) (D : κ → ι → ℝ) =>
      ∏ j, f (y j) ((√(Fintype.card ι))⁻¹ * ∑ i, D j i * x i)) :=
    Finset.measurable_fun_prod _ fun j _ => hf.measurable_density.comp
      (f := fun w : (κ → Y) × (κ → ι → ℝ) =>
        (w.1 j, (√(Fintype.card ι))⁻¹ * ∑ i, w.2 j i * x i)) (by fun_prop)
  have hi := integrable_uncurry_of_integral_eq_one
    (μ := Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) hm
    (fun y D => Finset.prod_nonneg fun j _ => (hf.density_pos _ _).le) h1
  refine (integral_prod_symm _ hi).trans ?_
  simp only [Function.uncurry_apply_pair, h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

include hB

/-- **The signal and a sample of the posterior law in the original model.** For a bounded function
`F` of two signals, the mean over the joint law of the model and the posterior law is the mean over
two samples of the posterior law. -/
theorem integrable_and_integral_tilted_glmJointLaw_design_eq {F : (ι → ℝ) × (ι → ℝ) → ℝ}
    (hFm : Measurable F) {R : ℝ} (hFb : ∀ v, ‖F v‖ ≤ R) :
    Integrable (twoSampleDensity (Measure.pi fun _ : ι => μ)
      fun (z : (κ → Y) × (κ → ι → ℝ)) (x : ι → ℝ) =>
        ∏ j, f (z.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i))
      (((Measure.pi fun _ : κ => ν).prod 𝒟).prod
        ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ))) ∧
    ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), F (z.1.2.1, ξ.1)
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ (√(Fintype.card ι))⁻¹ 0 0 0 =
      ∫ p, twoSampleDensity (Measure.pi fun _ : ι => μ)
          (fun (z : (κ → Y) × (κ → ι → ℝ)) (x : ι → ℝ) =>
            ∏ j, f (z.1 j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i)) p * F p.2
        ∂((Measure.pi fun _ : κ => ν).prod 𝒟).prod
          ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ)) := by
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
  have hm := measurable_twoSampleDensity (μ := Measure.pi fun _ : ι => μ)
    (hf.measurable_design_likelihood (κ := κ) (ι := ι))
  refine ⟨(hT.integrable_comp hm.aestronglyMeasurable).1
    (hi.congr (.of_forall twoSampleDensity_glm_projection)), ?_⟩
  refine (integral_integral_tilted_glmJointLaw_eq (κ := κ) (ι := ι) (ν := ν) (μ := μ)
    hf.measurable_density hf.density_pos (√(Fintype.card ι))⁻¹ 0 0 0
    (F := fun v => F (v.1.1, v.2.1)) (hFm.comp (by fun_prop)).stronglyMeasurable
      (hi.mul_bdd (hFm.comp (by fun_prop)).aestronglyMeasurable
        (.of_forall fun p => hFb _))).trans ?_
  simp only [smul_eq_mul, twoSampleDensity_glm_projection]
  exact hT.integral_comp_of_aestronglyMeasurable (g := fun p => twoSampleDensity _ _ p * F p.2)
    (hm.mul (hFm.comp measurable_snd)).aestronglyMeasurable

include hk hK

/-- **The mean square of the optimal prediction is a mean over the signal and a sample of its
posterior law.** -/
theorem glmPredictionSecondMoment_eq_integral_glmJointLaw :
    glmPredictionSecondMoment κ ι μ ν f k =
      ∫ z, ∫ ξ : (ι → ℝ) × (κ → ℝ), (∫ u : ι → ℝ, k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * z.1.2.1 i) *
          k ((√(Fintype.card ι))⁻¹ * ∑ i, u i * ξ.1 i) ∂Measure.pi fun _ => gaussianReal 0 1)
        ∂Measure.tilted 𝒫 (fun ξ => log (glmProductLikelihood f z.2
          (glmStatistic ξ.1 ξ.2 (glmParam (√(Fintype.card ι))⁻¹ 0 0 0 z.1.1))))
        ∂glmJointLaw (κ := κ) ν f μ (√(Fintype.card ι))⁻¹ 0 0 0 := by
  obtain ⟨hFm, hFb⟩ := measurable_integral_mul_and_norm_le
    (τ := Measure.pi fun _ : ι => gaussianReal 0 1) (measurable_comp_input (ι := ι) hk)
      fun _ _ => hK _
  obtain ⟨hi, h⟩ := hf.integrable_and_integral_tilted_glmJointLaw_design_eq (κ := κ) hB hFm hFb
  exact (glmPredictionSecondMoment_eq_integral_twoSampleDensity hi hk hK).trans h.symm

/-- **The optimal prediction is a function of the overlap, up to a small error.** Let `ρ` be the
second moment of the prior, and let `k` be bounded and measurable. The mean square of the optimal
prediction of `k s` differs little from the mean of a function of the overlap. This function is the
mean of `k (x 0) * k (x 1)` for centred Gaussian variables of variance `ρ` whose covariance is the
overlap, truncated to `[-ρ, ρ]`. The error is at most `ε + A / n` for every `ε > 0`, where `n` is
the number of unknowns and `A` does not depend on `n` or on the number of observations. -/
theorem exists_forall_abs_glmPredictionSecondMoment_sub_integral_glmOverlapLaw_le
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ (κ ι : Type*) [Fintype κ] [Fintype ι] [Nonempty ι],
      |glmPredictionSecondMoment κ ι μ ν f k -
        ∫ t, ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
            !![∫ x, x ^ 2 ∂μ, max (-∫ x, x ^ 2 ∂μ) (min t (∫ x, x ^ 2 ∂μ));
              max (-∫ x, x ^ 2 ∂μ) (min t (∫ x, x ^ 2 ∂μ)), ∫ x, x ^ 2 ∂μ]
          ∂glmOverlapLaw κ ι μ ν f (√(Fintype.card ι))⁻¹ 0 0 0| ≤ ε + A / Fintype.card ι := by
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg x
  have hFK (x : EuclideanSpace ℝ (Fin 2)) : ‖k (x 0) * k (x 1)‖ ≤ K * K :=
    norm_mul_le_of_le (hK _) (hK _)
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_abs_integral_mul_multivariateGaussian_sub_lt_of_nonneg
    hk hK hρ hε
  have hGc := continuous_integral_mul_multivariateGaussian_truncated hk hK hρ
  have hGK (S : Matrix (Fin 2) (Fin 2) ℝ) :
      ‖∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S‖ ≤ K * K :=
    (norm_integral_le_of_norm_le_const (.of_forall hFK)).trans_eq (by simp)
  generalize hρ' : ∫ x, x ^ 2 ∂μ = ρ at *
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ t, ∫ x, k (x 0) * k (x 1)
      ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![ρ, max (-ρ) (min t ρ); max (-ρ) (min t ρ), ρ] = G t := ⟨_, fun _ => rfl⟩
  have hGb (t : ℝ) : ‖G t‖ ≤ K * K := hG t ▸ hGK _
  simp only [hG] at h hGc ⊢
  refine ⟨4 * (K * K) * (Var[fun x => x ^ 2; μ] / (δ / 2) ^ 2), fun κ ι _ _ _ => ?_⟩
  obtain ⟨hFm, hFb⟩ := measurable_integral_mul_and_norm_le
    (τ := Measure.pi fun _ : ι => gaussianReal 0 1) (measurable_comp_input (ι := ι) hk)
      fun _ _ => hK _
  have hGm : Measurable fun v : (ι → ℝ) × (ι → ℝ) =>
      G ((Fintype.card ι : ℝ)⁻¹ * ∑ i, v.1 i * v.2 i) := hGc.measurable.comp (by fun_prop)
  obtain ⟨hi, hQ⟩ := hf.integrable_and_integral_tilted_glmJointLaw_design_eq (κ := κ) hB hGm
    fun v => hGb _
  have := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ) (ι := ι)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card ι))⁻¹ 0 0 0
  rw [integral_glmOverlapLaw hf.measurable_density hf.density_pos hGc.stronglyMeasurable
    (.of_bound hGc.aestronglyMeasurable (K * K) (.of_forall hGb)), hQ,
    glmPredictionSecondMoment_eq_integral_twoSampleDensity hi hk hK]
  have hA := measurableSet_and_measureReal_normalized_norm_sq_le (ι := ι) hB (half_pos hδ)
  rw [hρ'] at hA
  refine (abs_integral_twoSampleDensity_mul_sub_le (hf.measurable_design_likelihood (κ := κ))
    (fun z x => Finset.prod_nonneg fun j _ => (hf.density_pos _ _).le)
    (hf.integral_design_likelihood_eq_one (κ := κ)) hi hFm hGm hFb (fun v => hGb _) hε.le hA.1
    fun v h1 h2 => ?_).trans ?_
  · simp only [mem_compl_iff, not_not, mem_ofPred_eq] at h1 h2
    rw [integral_comp_input_mul_comp_input hk]
    exact (h _ (posSemidef_normalized_gram _) (by simpa using add_lt_add h1.1 h2.1)
      fun h0 => by simpa using And.intro (h1.2 h0) (h2.2 h0)).le
  · have hK0 : 0 ≤ 4 * (K * K) := mul_nonneg zero_le_four (mul_self_nonneg K)
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hA.2 hK0).trans_eq ?_)
    field_simp

/-- **The optimal prediction and the overlap in the limit.** As the number of unknowns tends to
infinity, the mean square of the optimal prediction and the mean of the function of the overlap in
`exists_forall_abs_glmPredictionSecondMoment_sub_integral_glmOverlapLaw_le` have the same limits. No
condition on the number of observations is needed. -/
theorem tendsto_glmPredictionSecondMoment_sub_integral_glmOverlapLaw
    {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)]
    [∀ i, Nonempty (ι i)] (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => glmPredictionSecondMoment (κ i) (ι i) μ ν f k -
      ∫ t, ∫ x, k (x 0) * k (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![∫ x, x ^ 2 ∂μ, max (-∫ x, x ^ 2 ∂μ) (min t (∫ x, x ^ 2 ∂μ));
            max (-∫ x, x ^ 2 ∂μ) (min t (∫ x, x ^ 2 ∂μ)), ∫ x, x ^ 2 ∂μ]
        ∂glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ := hf.exists_forall_abs_glmPredictionSecondMoment_sub_integral_glmOverlapLaw_le
    hB hk hK (half_pos hε)
  have h := (tendsto_const_nhds (x := A)).div_atTop (tendsto_natCast_atTop_atTop.comp hcard)
  filter_upwards [h.eventually_lt_const (half_pos hε)] with i hi
  rw [Real.dist_0_eq_abs]
  exact (hA (κ i) (ι i)).trans_lt ((add_lt_add_of_le_of_lt le_rfl hi).trans_eq (add_halves ε))

end IsRegularOutputChannel

end ProbabilityTheory
