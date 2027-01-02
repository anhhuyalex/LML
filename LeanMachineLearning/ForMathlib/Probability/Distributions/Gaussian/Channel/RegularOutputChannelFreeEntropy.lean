/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
import LeanMachineLearning.ForMathlib.Analysis.Convex.BoundedSupportingSlope
import LeanMachineLearning.ForMathlib.Order.SupInfExchange
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelEndValues
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelLipschitz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelUniformBounds
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment

/-!
# The free entropy of a regular output channel

For a regular output channel, the free entropy `Ψ q` of the channel with a Gaussian input of
variance `c`, of which a part of variance `q` is known, is convex, nondecreasing and Lipschitz in
`q`. The Lipschitz constant is half the integral of `C ^ 2 * M`, which does not depend on `c`. So
the supremum in the replica-symmetric formula of a generalized linear model is over a bounded
interval.

The Lipschitz bound is the case of one observation and no signal of the bound for generalized
linear models.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.abs_outputFreeEntropy_sub_le`: the Lipschitz bound.
* `ProbabilityTheory.IsRegularOutputChannel.convexOn_outputFreeEntropy`: convexity.
* `ProbabilityTheory.IsRegularOutputChannel.exists_supporting_slope_outputFreeEntropy`: supporting
  lines with bounded slopes.
* `ProbabilityTheory.IsRegularOutputChannel.glmSideRSFreeEntropy_eq_iSup_Icc`: the supremum in the
  replica-symmetric formula is over a bounded interval.
* `ProbabilityTheory.IsRegularOutputChannel.coe_glmRSFreeEntropy_eq_iSup_iInf`: the formula with the
  supremum over the overlap and the infimum over the signal-to-noise ratio.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Propositions 18 and 19.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory.IsRegularOutputChannel

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}
  {C m M : Y → ℝ} {c : ℝ} (hf : IsRegularOutputChannel ν f C m M)
include hf

/-- The entropy integrals of the channel are integrable over the observations. -/
theorem integrable_splitIntegral {q : ℝ} (hq : q ∈ Icc 0 c) :
    Integrable (fun y => splitIntegral (fun x => x * log x) (f y)
      (gaussianReal 0 q.toNNReal) (gaussianReal 0 (c - q).toNNReal)) ν := by
  have h := (integral_output_density_eq_one_and_integrable hf.measurable_density hf.lower_pos
    hf.mem_Icc hf.integral_eq_one hf.integrable_upper hf.integrable_mul_log √q
      √(c - q)).2.integral_prod_left
  refine h.congr (.of_forall fun y => ?_)
  have h1 := splitIntegral_gaussianReal_sq (J := fun x => x * log x) (by fun_prop)
    (hf.measurable_apply y) √q √(c - q)
  rw [sq_sqrt hq.1, sq_sqrt (sub_nonneg.2 hq.2)] at h1
  exact h1.symm

/-- **The free entropy of a regular output channel is Lipschitz in the variance of the known part of
the input.** -/
theorem abs_outputFreeEntropy_sub_le {x y : ℝ} (hx : x ∈ Icc 0 c) (hy : y ∈ Icc 0 c) :
    |outputFreeEntropy ν f c y - outputFreeEntropy ν f c x| ≤
      (∫ z, C z ^ 2 * M z ∂ν) / 2 * |y - x| := by
  have hB : ∀ᵐ x ∂Measure.dirac (0 : ℝ), |x| ≤ 0 := by simp
  obtain ⟨V, -, hV⟩ := hf.exists_forall_variance_log_glmPartition_le hB zero_le_one le_rfl
  have h := abs_integral_integral_mul_log_glm_sub_le (κ := Unit) (ι := Unit) (φ := 0) (D := 0) hB
    hf.measurable_density hf.measurable_derivBound hf.measurable_upper hf.hasLogBoundedDerivs
    hf.lower_pos hf.mem_Icc hf.integral_eq_one hf.integrable_sq_mul
    (fun c d σ hd => hV Unit Unit (by simp) 0 c d σ (by simp) hd) hx.1 hy.1
    (left_mem_Icc.2 le_rfl) (left_mem_Icc.2 le_rfl) (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.2)
  have e (z : ℝ) (hz : z ∈ Icc 0 c) := integral_integral_mul_log_glm_zero (κ := Unit) (ι := Unit) hB
    hf.measurable_density hf.lower_pos hf.mem_Icc hf.integral_eq_one hf.integrable_upper
    hf.integrable_mul_log (c := √z) (σ := √(c - z)) (sqrt_nonneg 0)
  rw [e x hx, e y hy] at h
  simp only [sq_sqrt hx.1, sq_sqrt hy.1, sq_sqrt (sub_nonneg.2 hx.2), sq_sqrt (sub_nonneg.2 hy.2),
    add_sub_cancel, add_sub_add_right_eq_sub, Fintype.card_unit, Nat.cast_one, one_mul,
    sub_self, abs_zero, zero_mul, add_zero] at h
  exact h.trans_eq (by ring)

theorem continuousOn_outputFreeEntropy (c : ℝ) :
    ContinuousOn (outputFreeEntropy ν f c) (Icc 0 c) :=
  (LipschitzOnWith.of_dist_le_mul (K := ((∫ z, C z ^ 2 * M z ∂ν) / 2).toNNReal)
    fun x hx y hy => by
      rw [coe_toNNReal _ (div_nonneg (integral_nonneg fun z =>
        mul_nonneg (sq_nonneg _) (hf.upper_pos z).le) zero_le_two)]
      exact hf.abs_outputFreeEntropy_sub_le hy hx).continuousOn

theorem convexOn_outputFreeEntropy : ConvexOn ℝ (Icc 0 c) (outputFreeEntropy ν f c) :=
  ProbabilityTheory.convexOn_outputFreeEntropy hf.measurable_apply
    (fun y => (hf.lower_pos y).le) hf.mem_Icc fun _ => hf.integrable_splitIntegral

theorem monotoneOn_outputFreeEntropy : MonotoneOn (outputFreeEntropy ν f c) (Icc 0 c) :=
  ProbabilityTheory.monotoneOn_outputFreeEntropy hf.measurable_apply
    (fun y => (hf.lower_pos y).le) hf.mem_Icc fun _ => hf.integrable_splitIntegral

omit [SigmaFinite ν] in
/-- Half the integral of `C ^ 2 * M`, the Lipschitz constant of the free entropy, is
nonnegative. -/
theorem integral_sq_mul_div_two_nonneg : 0 ≤ (∫ z, C z ^ 2 * M z ∂ν) / 2 :=
  div_nonneg (integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hf.upper_pos y).le) zero_le_two

/-- The free entropy of a regular output channel is bounded. -/
theorem exists_forall_abs_outputFreeEntropy_le (c : ℝ) :
    ∃ W, 0 ≤ W ∧ ∀ x ∈ Icc 0 c, |outputFreeEntropy ν f c x| ≤ W := by
  have hK := hf.integral_sq_mul_div_two_nonneg
  refine ⟨|outputFreeEntropy ν f c 0| + (∫ z, C z ^ 2 * M z ∂ν) / 2 * |c|, by positivity,
    fun x hx => ?_⟩
  have h := hf.abs_outputFreeEntropy_sub_le (left_mem_Icc.2 (hx.1.trans hx.2)) hx
  rw [sub_zero, abs_of_nonneg hx.1] at h
  have h1 := mul_le_mul_of_nonneg_left (hx.2.trans (le_abs_self c)) hK
  linarith [abs_sub_abs_le_abs_sub (outputFreeEntropy ν f c x) (outputFreeEntropy ν f c 0)]

/-- **Supporting lines of the free entropy of a regular output channel.** -/
theorem exists_supporting_slope_outputFreeEntropy {x : ℝ} (hx : x ∈ Icc 0 c) :
    ∃ s ∈ Icc 0 ((∫ z, C z ^ 2 * M z ∂ν) / 2), ∀ y ∈ Icc 0 c,
      outputFreeEntropy ν f c x + s * (y - x) ≤ outputFreeEntropy ν f c y :=
  hf.convexOn_outputFreeEntropy.exists_supporting_slope_mem_Icc hf.integral_sq_mul_div_two_nonneg
    hf.monotoneOn_outputFreeEntropy (fun x hx y hy hxy => by
      have h := (le_abs_self _).trans (hf.abs_outputFreeEntropy_sub_le hx hy)
      rwa [abs_of_nonneg (sub_nonneg.2 hxy)] at h) hx

/-- **The supremum in the replica-symmetric formula is over a bounded interval**, for a regular
output channel. The number `α` is the number of observations per coordinate of the signal. -/
theorem glmSideRSFreeEntropy_eq_iSup_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {α γ R : ℝ}
    (hμ : Integrable (fun x => x ^ 2) μ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hR : α * ∫ y, C y ^ 2 * M y ∂ν ≤ R) :
    glmSideRSFreeEntropy μ ν f α γ = ⨆ r : Icc 0 R, ⨅ q : Icc 0 (∫ x, x ^ 2 ∂μ),
      (α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q + scalarChannelFreeEntropy μ (γ + r) -
        1 / 2 * r * q) := by
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hK := hf.integral_sq_mul_div_two_nonneg
  refine ProbabilityTheory.glmSideRSFreeEntropy_eq_iSup_Icc hμ hα hγ
    ((mul_nonneg hα (by linarith)).trans hR) (fun q hq => ?_)
    (K := (∫ y, C y ^ 2 * M y ∂ν) / 2) ((by ring : _ = _).trans_le hR)
  have h := (le_abs_self _).trans (hf.abs_outputFreeEntropy_sub_le hq (right_mem_Icc.2 hρ))
  rwa [abs_of_nonneg (sub_nonneg.2 hq.2)] at h

/-- **The replica-symmetric formula with the supremum over the overlap.** The formula
`sup_r inf_q` of `glmRSFreeEntropy` is equal to `sup_q inf_r` of the same potential. The infimum
over `r ≥ 0` is an extended real number, since it can be `-∞` for `q = ρ`. -/
theorem coe_glmRSFreeEntropy_eq_iSup_iInf {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hμ : Integrable (fun x => x ^ 2) μ) (hα : 0 ≤ α) :
    (glmRSFreeEntropy μ ν f α : EReal) = ⨆ q : Icc 0 (∫ x, x ^ 2 ∂μ), ⨅ r : Ici (0 : ℝ),
      ((α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q + scalarChannelFreeEntropy μ r -
        1 / 2 * r * q : ℝ) : EReal) := by
  obtain ⟨W, hW0, hW⟩ := hf.exists_forall_abs_outputFreeEntropy_le (∫ x, x ^ 2 ∂μ)
  have hW' (q : Icc 0 (∫ x, x ^ 2 ∂μ)) :
      |α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q| ≤ α * W := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (hW q q.property) hα
  rw [glmRSFreeEntropy_def]
  refine EReal.coe_ciSup_ciInf_eq_iSup_iInf_of_forall_exists (a₀ := ⟨0, le_rfl⟩) (fun r => ?_)
    ⟨α * W + scalarChannelFreeEntropy μ 0, forall_mem_range.2 fun q => ?_⟩ (fun r => ?_) fun q => ?_
  · refine ⟨-(α * W) + scalarChannelFreeEntropy μ r - 1 / 2 * r * ∫ x, x ^ 2 ∂μ,
      forall_mem_range.2 fun q => ?_⟩
    have h1 := (abs_le.1 (hW' q)).1
    have h2 := mul_le_mul_of_nonneg_left q.property.2 (mul_nonneg one_half_pos.le r.property)
    linarith
  · have h1 := (abs_le.1 (hW' q)).2
    simp only [mul_zero, zero_mul]
    linarith
  · refine ⟨⟨scalarChannelOverlap μ r, scalarChannelOverlap_nonneg μ r,
      scalarChannelOverlap_le hμ r.property⟩, fun r' => ?_⟩
    have h := scalarChannelFreeEntropy_add_mul_sub_le hμ r.property r'.property
    dsimp only
    linarith
  · obtain ⟨s, hs, h⟩ := hf.exists_supporting_slope_outputFreeEntropy q.property
    refine ⟨⟨2 * (α * s), mul_nonneg zero_le_two (mul_nonneg hα hs.1)⟩, fun q' => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (h q' q'.property) hα
    dsimp only
    linarith

end ProbabilityTheory.IsRegularOutputChannel
