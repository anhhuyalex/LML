/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Upper bounds for the replica-symmetric formula of a generalized linear model

The replica-symmetric free entropy of a generalized linear model is a supremum over `r ≥ 0` of an
infimum over the overlap `q`. To bound it from above, it is enough to find for every overlap `q` of
the scalar channel one value of `r` at which the potential is small. This needs no regularity of the
output channel, so it applies to labels without noise.

## Main results

* `ProbabilityTheory.neg_measureReal_univ_le_outputFreeEntropy`: a lower bound for the free entropy
  of an output channel.
* `ProbabilityTheory.glmRSFreeEntropy_le_of_forall`: the upper bound.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
-/

public section

open MeasureTheory Real Set

namespace MeasureTheory

/-- A lower bound that is at most zero passes to the integral, integrable or not. -/
theorem mul_measureReal_univ_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} {c : ℝ} (hc : c ≤ 0) (h : ∀ x, c ≤ g x) :
    c * μ.real univ ≤ ∫ x, g x ∂μ := by
  by_cases hg : Integrable g μ
  · refine le_of_eq_of_le ?_ (integral_mono (integrable_const c) hg h)
    rw [integral_const, smul_eq_mul, mul_comm]
  · rw [integral_undef hg]
    exact mul_nonpos_of_nonpos_of_nonneg hc measureReal_nonneg

end MeasureTheory

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ → ℝ} {μ : Measure ℝ}

/-- The free entropy of an output channel is at least minus the mass of the reference measure. -/
theorem neg_measureReal_univ_le_outputFreeEntropy [IsFiniteMeasure ν]
    (hf : ∀ y s, 0 ≤ f y s) (c q : ℝ) :
    -ν.real univ ≤ outputFreeEntropy ν f c q := by
  rw [outputFreeEntropy_def, ← neg_one_mul]
  refine mul_measureReal_univ_le_integral (by norm_num) fun y => ?_
  rw [splitIntegral_def]
  refine le_of_eq_of_le (by simp) (mul_measureReal_univ_le_integral (c := -1)
    (μ := gaussianReal 0 q.toNNReal) (by norm_num) fun v => ?_)
  have h0 : 0 ≤ ∫ w, f y (v + w) ∂gaussianReal 0 (c - q).toNNReal :=
    integral_nonneg fun w => hf y _
  have h := self_sub_one_le_mul_log h0
  linarith

/-- **An upper bound for the replica-symmetric formula**, for every nonnegative output density. The
formula is the supremum over `r` of an infimum over the overlap `q`. At the overlap `q` of the
scalar channel with the signal-to-noise ratio `r`, the number `r` minimizes the potential in its
first variable. So any other value `r'` gives an upper bound. -/
theorem glmRSFreeEntropy_le_of_forall [IsProbabilityMeasure μ] [IsFiniteMeasure ν] {α V : ℝ}
    (hμ : Integrable (fun x => x ^ 2) μ) (hα : 0 ≤ α)
    (hf : ∀ y s, 0 ≤ f y s) (h : ∀ r, 0 ≤ r → ∃ r', 0 ≤ r' ∧
      α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) (scalarChannelOverlap μ r) +
        scalarChannelFreeEntropy μ r' - 1 / 2 * r' * scalarChannelOverlap μ r ≤ V) :
    glmRSFreeEntropy μ ν f α ≤ V := by
  rw [glmRSFreeEntropy_def]
  have : Nonempty (Ici (0 : ℝ)) := ⟨0, le_rfl⟩
  refine ciSup_le fun r => ?_
  obtain ⟨r', hr', h1⟩ := h r r.property
  have h2 := scalarChannelFreeEntropy_add_mul_sub_le hμ r.property hr'
  refine (ciInf_le ⟨α * -ν.real univ + scalarChannelFreeEntropy μ r -
    1 / 2 * r * ∫ x, x ^ 2 ∂μ, forall_mem_range.2 fun q => ?_⟩
      ⟨scalarChannelOverlap μ r, scalarChannelOverlap_nonneg μ r,
        scalarChannelOverlap_le hμ r.property⟩).trans ?_
  · have h3 := mul_le_mul_of_nonneg_left (neg_measureReal_univ_le_outputFreeEntropy (ν := ν)
      (f := f) hf (∫ x, x ^ 2 ∂μ) q) hα
    have h4 := mul_le_mul_of_nonneg_left q.property.2 (mul_nonneg one_half_pos.le r.property)
    linarith
  · dsimp only
    linarith

end ProbabilityTheory
