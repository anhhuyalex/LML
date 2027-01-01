/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOptimalOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPredictionLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPredictionOverlap
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.CorrelatedPairMonotone
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianCovarianceMap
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

/-- If the laws of the observation for two inputs are different, then a bounded function of the
observation has different means. -/
private theorem exists_integral_mul_density_ne (hf : IsRegularOutputChannel ν f C m M) {s t : ℝ}
    (hst : ¬ (fun y => f y s) =ᵐ[ν] fun y => f y t) :
    ∃ h : Y → ℝ, Measurable h ∧ (∀ y, |h y| ≤ 1) ∧
      ∫ y, h y * f y s ∂ν ≠ ∫ y, h y * f y t ∂ν := by
  have hm (u : ℝ) : Measurable fun y => f y u := hf.measurable_density.comp
    (f := fun y => (y, u)) (by fun_prop)
  have hA : MeasurableSet {y | f y t ≤ f y s} := measurableSet_le (hm t) (hm s)
  set h : Y → ℝ := fun y => if f y t ≤ f y s then 1 else -1 with hh
  have hhm : Measurable h := .ite hA measurable_const measurable_const
  have hh1 (y : Y) : |h y| ≤ 1 := by
    by_cases hy : f y t ≤ f y s <;> simp [hh, hy]
  have hi (u : ℝ) : Integrable (fun y => h y * f y u) ν :=
    (hf.integrable_density u).bdd_mul (c := 1) hhm.aestronglyMeasurable (.of_forall hh1)
  refine ⟨h, hhm, hh1, fun he => hst ?_⟩
  have h1 : ∫ y, |f y s - f y t| ∂ν = 0 := by
    rw [← sub_eq_zero.2 he, ← integral_sub (hi s) (hi t)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : f y t ≤ f y s
    · simp [hh, hy, abs_of_nonneg (sub_nonneg.2 hy)]
    · beta_reduce
      rw [abs_of_neg (sub_neg.2 (not_le.1 hy))]
      simp only [hh, hy, ite_false]
      ring
  have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    ((hf.integrable_density s).sub (hf.integrable_density t)).abs).1 h1
  exact h2.mono fun y hy => sub_eq_zero.1 (abs_eq_zero.1 hy)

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
  have hF : Continuous fun x : EuclideanSpace ℝ (Fin 2) => k (x 0) * k (x 1) := by fun_prop
  have hFK (x : EuclideanSpace ℝ (Fin 2)) : ‖k (x 0) * k (x 1)‖ ≤ 1 :=
    (norm_mul_le_of_le (hk1 _) (hk1 _)).trans_eq (one_mul 1)
  have hk2 : MemLp k 2 (gaussianReal 0 ρ.toNNReal) :=
    .of_bound hkc.aestronglyMeasurable 1 (.of_forall hk1)
  have hpos (c : ℝ) (hc : 0 ≤ c) : max (-ρ) (min c ρ) = min c ρ :=
    max_eq_right ((neg_nonpos.2 hρ).trans (le_min hc hρ))
  have hlt (hρ0 : 0 < ρ) := strictMonoOn_integral_mul_multivariateGaussian hkc.measurable hk2
    (variance_gaussianReal_ne_zero hkc (toNNReal_pos.2 hρ0).ne' hk2 hst)
  refine ⟨continuous_integral_multivariateGaussian_truncated hF hFK hρ, fun c => ?_,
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
  obtain ⟨h, hh, hh1, hne⟩ := hf.exists_integral_mul_density_ne hs
  have hkc := hf.continuous_integral_mul_density hh hh1
  have hk1 := hf.abs_integral_mul_density_le hh1
  have hlow (b : ℝ) := hf.eventually_lt_glmPredictionSecondMoment (b := b) hB hh hh1 hα hlim hcard
    hq
  have hcmp := hf.tendsto_glmPredictionSecondMoment_sub_integral_glmOverlapLaw hB hk1 hkc hcard
    (κ := κ) (l := l)
  have hup (b : ℝ) (hb : b > q) := hf.tendsto_measureReal_le_abs_glmOverlapLaw hB hlim hcard le_rfl
    hq hb
  have hP (i : T) := hf.isProbabilityMeasure_glmOverlapLaw (κ := κ i) (ι := ι i) hB
    (√(Fintype.card (ι i)))⁻¹ 0 0 0
  rw [sqrt_zero] at hup
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, ∀ s, ∫ y, h y * f y s ∂ν = k s := ⟨_, fun _ => rfl⟩
  simp only [hk] at hne hkc hk1 hlow hcmp
  generalize ∫ x, x ^ 2 ∂μ = ρ at *
  obtain ⟨hG, hGb, hmono, habs, hlt⟩ :=
    truncated_mean_properties hkc hk1 (hq01.1.trans hq01.2) hne fun _ => rfl
  refine tendsto_measureReal_le_abs_abs_sub_of_forall_eventually_lt_integral hG hGb hmono habs
    (hlt q hq01) hup (fun c hc => ?_) hε
  have e : max (-ρ) (min q ρ) = q := by
    rw [min_eq_left hq01.2, max_eq_right (by linarith [hq01.1, hq01.2])]
  rw [e, integral_mul_multivariateGaussian_eq_gaussianCovMap hkc.measurable hk1 hq01.1 hq01.2] at hc
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  filter_upwards [hlow d hd, hcmp.eventually_lt_const (sub_pos.2 hcd)] with i h3 h4
  linarith

end IsRegularOutputChannel

end ProbabilityTheory
