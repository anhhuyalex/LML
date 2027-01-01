/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotoneFamilySupInf
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannel

/-!
# Generalized linear models

The signal `x` has independent coordinates `x i`, `i ∈ ι`, with the law `μ`, and the design `Φ` is a
`κ × ι` matrix with independent standard Gaussian entries, known to the observer. For every row
`k ∈ κ` there is an observation `y k`, and given the design and the signal the observations are
independent with the densities `f (y k) s`, `s = (Φ x) k / √|ι|`, relative to a measure `ν`.
Examples are linear regression, the perceptron with a teacher, and phase retrieval.

Given the design, the density of all observations relative to the product of the measures `ν` is
`Z y = E ∏ k, f (y k) ((Φ x) k / √|ι|)`, and the free entropy of the model is the mean of
`∫ Z y * log (Z y) dν y` over the design. Up to a sign and the entropy of the channel it is the
mutual information between the signal and the observations. The replica-symmetric formula predicts
its limit per coordinate of the signal, if `|κ| / |ι|` tends to `α`.

## Main definitions

* `ProbabilityTheory.glmLikelihood`: the density `Z` of the observations given the design.
* `ProbabilityTheory.glmFreeEntropy`: the free entropy.
* `ProbabilityTheory.glmRSFreeEntropy`: the replica-symmetric formula.
* `ProbabilityTheory.glmSideRSFreeEntropy`: the formula if the signal is also observed through a
  scalar Gaussian channel.

## Main results

* `ProbabilityTheory.glmSideRSFreeEntropy_eq_iSup_Icc`: in the formula the supremum over
  `r ≥ 0` can be restricted to a bounded interval, if the free entropy of the output
  channel is Lipschitz.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
-/

@[expose] public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Y κ ι : Type*} [MeasurableSpace Y] [Fintype κ] [Fintype ι]

/-- The density of the observations `y` of a generalized linear model given the design `Φ`, relative
to a product measure. The coordinates of the signal have the law `μ`, and `f y s` is the density of
one observation at `y` if the normalized product of the row of the design with the signal is `s`. -/
noncomputable def glmLikelihood (μ : Measure ℝ) (f : Y → ℝ → ℝ) (Φ : Matrix κ ι ℝ) (y : κ → Y) :
    ℝ :=
  ∫ x, ∏ k, f (y k) ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i) ∂Measure.pi fun _ : ι => μ

omit [MeasurableSpace Y] in
theorem glmLikelihood_def (μ : Measure ℝ) (f : Y → ℝ → ℝ) (Φ : Matrix κ ι ℝ) (y : κ → Y) :
    glmLikelihood μ f Φ y =
      ∫ x, ∏ k, f (y k) ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i) ∂Measure.pi fun _ : ι => μ :=
  (rfl)

variable (κ ι) in
/-- The free entropy of a generalized linear model with standard Gaussian design: the mean over the
design of the integral of `Z * log Z`, where `Z` is the density of the observations relative to the
product of the measures `ν`. -/
noncomputable def glmFreeEntropy (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ) : ℝ :=
  ∫ Φ : κ → ι → ℝ, ∫ y, glmLikelihood μ f (.of Φ) y * log (glmLikelihood μ f (.of Φ) y)
    ∂(Measure.pi fun _ : κ => ν) ∂Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

variable (κ ι) in
theorem glmFreeEntropy_def (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ) :
    glmFreeEntropy κ ι μ ν f =
      ∫ Φ : κ → ι → ℝ, ∫ y, glmLikelihood μ f (.of Φ) y * log (glmLikelihood μ f (.of Φ) y)
        ∂(Measure.pi fun _ : κ => ν) ∂Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1 :=
  (rfl)

/-- The replica-symmetric free entropy of a generalized linear model with the prior `μ` and `α`
observations per coordinate of the signal:
`sup_{r ≥ 0} inf_{0 ≤ q ≤ ρ} (α Ψ q + ψ r - r q / 2)`, where `ρ` is the second moment of the
prior, `ψ` is the free entropy of the scalar Gaussian channel with the prior `μ`, and `Ψ` is the
free entropy of the output channel for a Gaussian input of variance `ρ`. In this order of the
supremum and the infimum both are finite. -/
noncomputable def glmRSFreeEntropy (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ) (α : ℝ) : ℝ :=
  ⨆ r : Ici (0 : ℝ), ⨅ q : Icc 0 (∫ x, x ^ 2 ∂μ),
    (α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q + scalarChannelFreeEntropy μ r - 1 / 2 * r * q)

theorem glmRSFreeEntropy_def (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ) (α : ℝ) :
    glmRSFreeEntropy μ ν f α = ⨆ r : Ici (0 : ℝ), ⨅ q : Icc 0 (∫ x, x ^ 2 ∂μ),
      (α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q + scalarChannelFreeEntropy μ r -
        1 / 2 * r * q) := (rfl)

/-- The replica-symmetric free entropy of a generalized linear model in which every coordinate of
the signal is also observed through a scalar Gaussian channel with the signal-to-noise ratio `γ`.
This adds `γ` to the argument `r` of the free entropy of the scalar channel. -/
noncomputable def glmSideRSFreeEntropy (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ)
    (α γ : ℝ) : ℝ :=
  ⨆ r : Ici (0 : ℝ), ⨅ q : Icc 0 (∫ x, x ^ 2 ∂μ), (α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q +
    scalarChannelFreeEntropy μ (γ + r) - 1 / 2 * r * q)

theorem glmSideRSFreeEntropy_def (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ) (α γ : ℝ) :
    glmSideRSFreeEntropy μ ν f α γ = ⨆ r : Ici (0 : ℝ), ⨅ q : Icc 0 (∫ x, x ^ 2 ∂μ),
      (α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q + scalarChannelFreeEntropy μ (γ + r) -
        1 / 2 * r * q) := (rfl)

@[simp]
theorem glmSideRSFreeEntropy_zero (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ) (α : ℝ) :
    glmSideRSFreeEntropy μ ν f α 0 = glmRSFreeEntropy μ ν f α := by
  simp only [glmSideRSFreeEntropy_def, glmRSFreeEntropy_def, zero_add]

/-- **The supremum in the replica-symmetric formula is over a bounded interval.** If the free
entropy of the output channel increases with slope at most `K`, then values `r > R` do not
contribute, for every `R ≥ 2 α K`. -/
theorem glmSideRSFreeEntropy_eq_iSup_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : Measure Y}
    {f : Y → ℝ → ℝ} {α γ K R : ℝ} (hμ : Integrable (fun x => x ^ 2) μ) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hR : 0 ≤ R)
    (hK : ∀ q ∈ Icc 0 (∫ x, x ^ 2 ∂μ), outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) (∫ x, x ^ 2 ∂μ) -
      outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q ≤ K * (∫ x, x ^ 2 ∂μ - q)) (hKR : 2 * α * K ≤ R) :
    glmSideRSFreeEntropy μ ν f α γ = ⨆ r : Icc 0 R, ⨅ q : Icc 0 (∫ x, x ^ 2 ∂μ),
      (α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q + scalarChannelFreeEntropy μ (γ + r) -
        1 / 2 * r * q) := by
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hL := lipschitzOnWith_scalarChannelFreeEntropy hμ
  refine iSup_Ici_iInf_eq_iSup_Icc
    (A := fun q => α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q)
    (B := fun r => scalarChannelFreeEntropy μ (γ + r)) one_half_pos.le hρ hR
    (fun q hq => ?_) (fun r hr => ?_)
    (isCompact_Icc.bddAbove_image (hL.continuousOn.comp (by fun_prop) fun r hr =>
      add_nonneg hγ hr.1))
  · rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left (hK q hq) hα).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hq.2)
  · have h := hL.dist_le_mul (γ + r) (add_nonneg hγ (hR.trans hr)) (γ + R) (add_nonneg hγ hR)
    rw [dist_add_left, Real.dist_eq, Real.dist_eq, coe_toNNReal _ (by positivity)] at h
    rw [abs_of_nonneg (sub_nonneg.2 hr)] at h
    linarith [le_abs_self (scalarChannelFreeEntropy μ (γ + r) -
      scalarChannelFreeEntropy μ (γ + R))]

end ProbabilityTheory
