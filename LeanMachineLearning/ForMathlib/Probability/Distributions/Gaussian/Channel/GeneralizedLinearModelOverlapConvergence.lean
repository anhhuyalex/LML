/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOptimalOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapLaw
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelSignObservation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianCovarianceMap
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityTestFunctions
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPredictionLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPredictionOverlap
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.PairMeasurableContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.CorrelatedPairMonotone
import LeanMachineLearning.ForMathlib.Probability.Moments.MonotoneMomentFamily
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The overlap in a generalized linear model converges

Let `Q` be the overlap of the signal and a sample of its posterior law in a generalized linear
model. If the replica-symmetric formula has only one optimal overlap `q`, and the channel is
informative, then `|Q|` converges to `q` in probability. The absolute value is needed, since the
model can be symmetric under a change of sign of the signal.

The upper bound comes from a side channel of vanishing strength. For the lower bound, compare two
facts on the optimal prediction of a function `k` of the input of a new observation. Its mean square
is asymptotically at least `M q`, where `M c` is the mean of `k Z * k Z'` for Gaussian variables
with covariance `c`. On the other hand it is asymptotically the mean of `M Q`. The function `M`
increases strictly, so `|Q|` cannot stay below `q`.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.tendsto_measureReal_le_abs_abs_sub_glmOverlapLaw`: the
  convergence of the absolute value of the overlap.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_measureReal_le_abs_sub_glmOverlapLaw`: the
  convergence of the overlap itself if the channel distinguishes an input from its negative.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_glmPredictionSecondMoment`,
  `ProbabilityTheory.IsRegularOutputChannel.tendsto_glmPredictionSecondMoment_of_measurable`: the
  limit of the mean square of the optimal prediction for a new observation.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Theorem 2 and Section 5.3.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

namespace IsRegularOutputChannel

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ → ℝ} {C m M : Y → ℝ}

/-- A continuous function that is not constant has a positive variance under a Gaussian law. -/
private theorem variance_gaussianReal_ne_zero {k : ℝ → ℝ} (hk : Continuous k) {v : NNReal}
    (hv : v ≠ 0) (hk2 : MemLp k 2 (gaussianReal 0 v)) {s t : ℝ} (hst : k s ≠ k t) :
    Var[k; gaussianReal 0 v] ≠ 0 := by
  have : (gaussianReal 0 v).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  intro h
  have h1 := (evariance_eq_zero_iff hk.aemeasurable).1
    ((ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right hk2.evariance_ne_top)
  have h2 := (hk.ae_eq_iff_eq _ continuous_const).1 h1
  exact hst ((congrFun h2 s).trans (congrFun h2 t).symm)

/-- The mean of `k Z * k Z'` for centred Gaussian variables of variance `ρ`, as a function of their
covariance, truncated to `[-ρ, ρ]`: it is continuous, bounded, nondecreasing for positive
covariances, at most the value at the absolute value, and smaller below every point of `[0, ρ]`. -/
private theorem truncated_mean_properties {k : ℝ → ℝ} (hkc : Continuous k) (hk1 : ∀ s, |k s| ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {s t : ℝ} (hst : k s ≠ k t)
    {G : ℝ → ℝ} (hG : ∀ c, G c = ∫ x, k (x 0) * k (x 1)
      ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![ρ, max (-ρ) (min c ρ); max (-ρ) (min c ρ), ρ]) :
    Continuous G ∧ (∀ c, |G c| ≤ 1) ∧ MonotoneOn G (Ici 0) ∧ (∀ c, G c ≤ G |c|) ∧
      ∀ q ∈ Icc 0 ρ, ∀ a ∈ Ico 0 q, G a < G q := by
  obtain rfl := funext hG
  have hFK (x : EuclideanSpace ℝ (Fin 2)) : ‖k (x 0) * k (x 1)‖ ≤ 1 :=
    (norm_mul_le_of_le (hk1 _) (hk1 _)).trans_eq (one_mul 1)
  have hk2 : MemLp k 2 (gaussianReal 0 ρ.toNNReal) :=
    .of_bound hkc.aestronglyMeasurable 1 (.of_forall hk1)
  have hpos (c : ℝ) (hc : 0 ≤ c) : max (-ρ) (min c ρ) = min c ρ :=
    max_eq_right ((neg_nonpos.2 hρ).trans (le_min hc hρ))
  have hlt (hρ0 : 0 < ρ) := strictMonoOn_integral_mul_multivariateGaussian hkc.measurable hk2
    (variance_gaussianReal_ne_zero hkc (toNNReal_pos.2 hρ0).ne' hk2 hst)
  refine ⟨continuous_integral_mul_multivariateGaussian_truncated hkc.measurable hk1 hρ, fun c => ?_,
    fun a ha b hb hab => ?_, fun c => ?_, fun q hq a ha => ?_⟩
  · exact (norm_integral_le_of_norm_le_const (.of_forall hFK)).trans_eq (by simp)
  · beta_reduce
    rw [hpos a ha, hpos b hb]
    rcases hρ.eq_or_lt with rfl | hρ0
    · rw [min_eq_right ha, min_eq_right hb]
    · exact (hlt hρ0).monotoneOn ⟨le_min ha hρ, min_le_right _ _⟩ ⟨le_min hb hρ, min_le_right _ _⟩
        (min_le_min_right ρ hab)
  · have h1 : |max (-ρ) (min c ρ)| = max (-ρ) (min |c| ρ) := by grind
    beta_reduce
    rw [← h1]
    exact integral_mul_multivariateGaussian_le_abs hkc.measurable hk2
      (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)
  · beta_reduce
    rw [hpos a ha.1, hpos q hq.1, min_eq_left hq.2, min_eq_left (ha.2.le.trans hq.2)]
    exact hlt ((ha.1.trans_lt ha.2).trans_le hq.2) ⟨ha.1, ha.2.le.trans hq.2⟩ hq ha.2

/-- The means of the function `G` of the overlap that belongs to the mean output `k` are
asymptotically at least `G q`. -/
private theorem eventually_lt_integral_glmOverlapLaw [SigmaFinite ν]
    (hf : IsRegularOutputChannel ν f C m M) {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {h : Y → ℝ} (hh : Measurable h) (hh1 : ∀ y, |h y| ≤ 1)
    {k : ℝ → ℝ} (hk : ∀ s, ∫ y, h y * f y s ∂ν = k s) {T : Type*}
    {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)]
    [∀ i, Nonempty (ι i)] {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α 0 p → p = q) (hq01 : q ∈ Icc 0 (∫ x, x ^ 2 ∂μ))
    {G : ℝ → ℝ} (hG : ∀ c, G c = ∫ x, k (x 0) * k (x 1)
      ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![∫ x, x ^ 2 ∂μ, max (-∫ x, x ^ 2 ∂μ) (min c (∫ x, x ^ 2 ∂μ));
          max (-∫ x, x ^ 2 ∂μ) (min c (∫ x, x ^ 2 ∂μ)), ∫ x, x ^ 2 ∂μ]) {c : ℝ} (hc : c < G q) :
    ∀ᶠ i in l, c < ∫ x, G x ∂glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0 := by
  obtain rfl := funext hk
  have hkc := hf.continuous_integral_mul_density hh hh1
  have hk1 := hf.abs_integral_mul_density_le hh1
  have hcmp := hf.tendsto_glmPredictionSecondMoment_sub_integral_glmOverlapLaw hB hkc.measurable hk1
    hcard (κ := κ) (l := l)
  simp only [← hG] at hcmp
  have e : max (-∫ x, x ^ 2 ∂μ) (min q (∫ x, x ^ 2 ∂μ)) = q := by
    rw [min_eq_left hq01.2, max_eq_right (by linarith [hq01.1, hq01.2])]
  rw [hG, e, integral_mul_multivariateGaussian_eq_gaussianCovMap hkc.measurable hk1 hq01.1
    hq01.2] at hc
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  filter_upwards [hf.eventually_lt_glmPredictionSecondMoment hB hh hh1 hα hlim hcard hq hd,
    hcmp.eventually_lt_const (sub_pos.2 hcd)] with i h3 h4
  linarith

/-- **The overlap in a generalized linear model converges.** Let the prior be bounded, let the
number of unknowns tend to infinity, and let the number of observations per unknown tend to `α > 0`.
Suppose that `q` is the only optimal overlap of the replica-symmetric formula, and that the channel
is informative: the laws of the observation are different for some two inputs `s₁` and `s₂`. Then
the absolute value of the overlap of the signal and a sample of its posterior law converges to `q`
in probability. -/
theorem tendsto_measureReal_le_abs_abs_sub_glmOverlapLaw [SigmaFinite ν]
    (hf : IsRegularOutputChannel ν f C m M) {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)]
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α 0 p → p = q) {s₁ s₂ : ℝ}
    (hs : ¬ (fun y => f y s₁) =ᵐ[ν] fun y => f y s₂) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0).real
      {x | ε ≤ |(|x| - q)|}) l (𝓝 0) := by
  have h2 : Integrable (fun x => x ^ 2) μ := TauCeti.integrable_pow_of_ae_abs_le hB 2
  obtain ⟨p, hp⟩ := hf.exists_isOptimalGLMOverlap h2 hα.le le_rfl
  have hq01 : q ∈ Icc 0 (∫ x, x ^ 2 ∂μ) := hq p hp ▸ hp.mem_Icc h2 le_rfl
  obtain ⟨h, hh, hh1, hne⟩ := exists_integral_mul_ne_of_not_ae_eq (hf.integrable_density s₁)
    (hf.integrable_density s₂) hs
  have hkc := hf.continuous_integral_mul_density hh hh1
  have hk1 := hf.abs_integral_mul_density_le hh1
  have hup (b : ℝ) (hb : b > q) := hf.tendsto_measureReal_le_abs_glmOverlapLaw hB hlim hcard le_rfl
    hq hb
  have hP (i : T) := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ i) (ι := ι i)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card (ι i)))⁻¹ 0 0 0
  rw [sqrt_zero] at hup
  obtain ⟨hG, hGb, hmono, habs, hlt⟩ :=
    truncated_mean_properties hkc hk1 (hq01.1.trans hq01.2) hne fun _ => rfl
  exact tendsto_measureReal_le_abs_abs_sub_of_forall_eventually_lt_integral hG hGb hmono habs
    (hlt q hq01) hup (fun c hc => hf.eventually_lt_integral_glmOverlapLaw hB hh hh1 (fun _ => rfl)
      hα hlim hcard hq hq01 (fun _ => rfl) hc) hε

/-- **The overlap converges without the absolute value** if the channel is not symmetric. In the
situation of `tendsto_measureReal_le_abs_abs_sub_glmOverlapLaw`, let the laws of the observation be
different for the inputs `s` and `-s`. Then the overlap of the signal and a sample of its posterior
law converges to `q` in probability. -/
theorem tendsto_measureReal_le_abs_sub_glmOverlapLaw [SigmaFinite ν]
    (hf : IsRegularOutputChannel ν f C m M) {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)]
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α 0 p → p = q) {s : ℝ}
    (hs : ¬ (fun y => f y s) =ᵐ[ν] fun y => f y (-s)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0).real
      {x | ε ≤ |x - q|}) l (𝓝 0) := by
  have h2 : Integrable (fun x => x ^ 2) μ := TauCeti.integrable_pow_of_ae_abs_le hB 2
  obtain ⟨p, hp⟩ := hf.exists_isOptimalGLMOverlap h2 hα.le le_rfl
  have hq01 : q ∈ Icc 0 (∫ x, x ^ 2 ∂μ) := hq p hp ▸ hp.mem_Icc h2 le_rfl
  obtain ⟨h, hh, hh1, hne⟩ := exists_integral_mul_ne_of_not_ae_eq (hf.integrable_density s)
    (hf.integrable_density (-s)) hs
  have hkc := hf.continuous_integral_mul_density hh hh1
  have hk1 := hf.abs_integral_mul_density_le hh1
  have hP (i : T) := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ i) (ι := ι i)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card (ι i)))⁻¹ 0 0 0
  obtain ⟨hG, hGb, -, habs, -⟩ :=
    truncated_mean_properties hkc hk1 (hq01.1.trans hq01.2) hne fun _ => rfl
  refine tendsto_measureReal_le_abs_sub_of_forall_eventually_lt_integral hG hGb habs hq01.1
    (fun hq0 => ?_)
    (fun ε hε => hf.tendsto_measureReal_le_abs_abs_sub_glmOverlapLaw hB hα hlim hcard hq hs hε)
    (fun c hc => hf.eventually_lt_integral_glmOverlapLaw hB hh hh1 (fun _ => rfl) hα hlim hcard hq
      hq01 (fun _ => rfl) hc) hε
  have hρ : 0 < ∫ x, x ^ 2 ∂μ := hq0.trans_le hq01.2
  have e1 : max (-∫ x, x ^ 2 ∂μ) (min q (∫ x, x ^ 2 ∂μ)) = q := by
    rw [min_eq_left hq01.2, max_eq_right (by linarith)]
  have e2 : max (-∫ x, x ^ 2 ∂μ) (min (-q) (∫ x, x ^ 2 ∂μ)) = -q := by
    rw [min_eq_left (by linarith), max_eq_right (neg_le_neg hq01.2)]
  beta_reduce
  rw [e1, e2]
  have : (gaussianReal 0 (∫ x, x ^ 2 ∂μ).toNNReal).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (toNNReal_pos.2 hρ).ne').isOpenPosMeasure
  exact integral_mul_multivariateGaussian_neg_lt hkc.measurable
    (.of_bound hkc.aestronglyMeasurable 1 (.of_forall hk1))
    (fun h => hne (congrFun ((hkc.ae_eq_iff_eq _ (hkc.comp continuous_neg)).1 h) s)) ⟨hq0, hq01.2⟩

/-- **The optimal prediction of any bounded function.** In the situation of
`tendsto_measureReal_le_abs_sub_glmOverlapLaw`, let `k` be a bounded measurable function; it need
not be continuous. The mean square of the optimal prediction of `k s`, where `s` is the input of a
new observation, tends to `E[E[k (√q z + √(ρ - q) w) | z] ^ 2]`, where `z` and `w` are independent
standard Gaussian variables and `ρ` is the second moment of the prior. -/
theorem tendsto_glmPredictionSecondMoment_of_measurable [SigmaFinite ν]
    (hf : IsRegularOutputChannel ν f C m M) {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)]
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α 0 p → p = q) {s : ℝ}
    (hs : ¬ (fun y => f y s) =ᵐ[ν] fun y => f y (-s)) {k : ℝ → ℝ} (hk : Measurable k) {K : ℝ}
    (hK : ∀ s, |k s| ≤ K) :
    Tendsto (fun i => glmPredictionSecondMoment (κ i) (ι i) μ ν f k) l
      (𝓝 (gaussianCovMap k (∫ x, x ^ 2 ∂μ) q)) := by
  have h2 : Integrable (fun x => x ^ 2) μ := TauCeti.integrable_pow_of_ae_abs_le hB 2
  obtain ⟨p, hp⟩ := hf.exists_isOptimalGLMOverlap h2 hα.le le_rfl
  have hq01 : q ∈ Icc 0 (∫ x, x ^ 2 ∂μ) := hq p hp ▸ hp.mem_Icc h2 le_rfl
  have hP (i : T) := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ i) (ι := ι i)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card (ι i)))⁻¹ 0 0 0
  have hG := continuous_integral_mul_multivariateGaussian_truncated hk hK (hq01.1.trans hq01.2)
  have h1 := tendsto_integral_comp_of_tendsto_measureReal_le_dist (X := fun _ x => x)
    (fun i => glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0)
    (hG.continuousAt (x := q)) (fun i => hG.aestronglyMeasurable) (C := K * K)
    (.of_forall fun i => .of_forall fun t => (norm_integral_le_of_norm_le_const (.of_forall fun x =>
      norm_mul_le_of_le (hK _) (hK _))).trans_eq (by simp))
    (fun ε hε => hf.tendsto_measureReal_le_abs_sub_glmOverlapLaw hB hα hlim hcard hq hs hε)
  rw [min_eq_left hq01.2, max_eq_right (by linarith [hq01.1, hq01.2]),
    integral_mul_multivariateGaussian_eq_gaussianCovMap hk hK hq01.1 hq01.2] at h1
  have h3 := hf.tendsto_glmPredictionSecondMoment_sub_integral_glmOverlapLaw hB hk hK hcard
    (κ := κ) (l := l)
  simpa only [sub_add_cancel, zero_add] using h3.add h1

/-- **The optimal prediction for a new observation.** Let the prior be bounded, let the number of
unknowns tend to infinity, and let the number of observations per unknown tend to `α > 0`. Suppose
that `q` is the only optimal overlap of the replica-symmetric formula. Let `k s` be the mean of a
function `h` with values in `[-1, 1]` of an observation with the input `s`. Then the mean square of
the optimal prediction of `k s` for a new observation tends to
`E[E[k (√q z + √(ρ - q) w) | z] ^ 2]`, where `z` and `w` are independent standard Gaussian variables
and `ρ` is the second moment of the prior. -/
theorem tendsto_glmPredictionSecondMoment [SigmaFinite ν]
    (hf : IsRegularOutputChannel ν f C m M) {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) {h : Y → ℝ} (hh : Measurable h) (hh1 : ∀ y, |h y| ≤ 1) {T : Type*}
    {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)]
    [∀ i, Nonempty (ι i)] {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α 0 p → p = q) :
    Tendsto (fun i => glmPredictionSecondMoment (κ i) (ι i) μ ν f fun s => ∫ y, h y * f y s ∂ν) l
      (𝓝 (gaussianCovMap (fun s => ∫ y, h y * f y s ∂ν) (∫ x, x ^ 2 ∂μ) q)) := by
  have h2 : Integrable (fun x => x ^ 2) μ := TauCeti.integrable_pow_of_ae_abs_le hB 2
  obtain ⟨p, hp⟩ := hf.exists_isOptimalGLMOverlap h2 hα.le le_rfl
  have hq01 : q ∈ Icc 0 (∫ x, x ^ 2 ∂μ) := hq p hp ▸ hp.mem_Icc h2 le_rfl
  have hkc := hf.continuous_integral_mul_density hh hh1
  have hk1 := hf.abs_integral_mul_density_le hh1
  have hcmp := hf.tendsto_glmPredictionSecondMoment_sub_integral_glmOverlapLaw hB hkc.measurable hk1
    hcard (κ := κ) (l := l)
  have hP (i : T) := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ i) (ι := ι i)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card (ι i)))⁻¹ 0 0 0
  have e : max (-∫ x, x ^ 2 ∂μ) (min q (∫ x, x ^ 2 ∂μ)) = q := by
    rw [min_eq_left hq01.2, max_eq_right (by linarith [hq01.1, hq01.2])]
  have hcov := integral_mul_multivariateGaussian_eq_gaussianCovMap hkc.measurable hk1 hq01.1 hq01.2
  by_cases hne : ∃ s₁ s₂, ∫ y, h y * f y s₁ ∂ν ≠ ∫ y, h y * f y s₂ ∂ν
  · obtain ⟨s₁, s₂, hne⟩ := hne
    have hQ (ε : ℝ) (hε : 0 < ε) := hf.tendsto_measureReal_le_abs_abs_sub_glmOverlapLaw hB hα hlim
      hcard hq (s₁ := s₁) (s₂ := s₂) (fun hs => hne (integral_congr_ae (hs.mono fun y hy => by
        beta_reduce at hy ⊢
        rw [hy]))) hε
    have hlow (b : ℝ) := hf.eventually_lt_glmPredictionSecondMoment (b := b) hB hh hh1 hα hlim hcard
      hq
    obtain ⟨hG, hGb, -, habs, -⟩ := truncated_mean_properties hkc hk1 (hq01.1.trans hq01.2) hne
      fun _ => rfl
    obtain ⟨G, hG'⟩ : ∃ G : ℝ → ℝ, ∀ c, ∫ x, (∫ y, h y * f y (x 0) ∂ν) * (∫ y, h y * f y (x 1) ∂ν)
      ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![∫ x, x ^ 2 ∂μ, max (-∫ x, x ^ 2 ∂μ) (min c (∫ x, x ^ 2 ∂μ));
          max (-∫ x, x ^ 2 ∂μ) (min c (∫ x, x ^ 2 ∂μ)), ∫ x, x ^ 2 ∂μ] = G c := ⟨_, fun _ => rfl⟩
    rw [← hcov, ← e, hG'] at hlow ⊢
    simp only [hG'] at hcmp hG hGb habs
    have hup := tendsto_integral_comp_of_tendsto_measureReal_le_dist (X := fun _ x => |x|)
      (fun i => glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0)
      (hG.continuousAt (x := q)) (fun i => (hG.comp continuous_abs).aestronglyMeasurable)
      (.of_forall fun i => .of_forall fun x => hGb |x|) hQ
    refine tendsto_order.2 ⟨hlow, fun b hb => ?_⟩
    filter_upwards [(hcmp.add hup).eventually_lt_const (by rwa [zero_add])] with i hi
    have h3 : ∫ x, G x ∂glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0 ≤
        ∫ x, G |x| ∂glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 0 0 :=
      integral_mono (.of_bound hG.aestronglyMeasurable 1 (.of_forall hGb))
        (.of_bound (hG.comp continuous_abs).aestronglyMeasurable 1 (.of_forall fun x => hGb |x|))
          habs
    linarith
  · push Not at hne
    obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, ∀ s, ∫ y, h y * f y s ∂ν = k s := ⟨_, fun _ => rfl⟩
    have hk0 (s : ℝ) : k s = k 0 := by rw [← hk, ← hk, hne]
    simp only [hk] at hcmp hcov ⊢
    rw [← hcov]
    simp only [hk0] at hcmp ⊢
    simpa using hcmp.add_const (k 0 * k 0)

end IsRegularOutputChannel

end ProbabilityTheory
