/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
import LeanMachineLearning.ForMathlib.Analysis.Convex.BoundedSupportingSlope
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
import LeanMachineLearning.ForMathlib.Analysis.Convex.QuadraticPerturbation
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.ContinuousSelection
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
import LeanMachineLearning.ForMathlib.Analysis.Convex.SupInfPotential
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannelFreeEntropy

/-!
# The optimal overlaps of a generalized linear model

The replica-symmetric formula for a generalized linear model with a side channel of signal-to-noise
ratio `γ` is a supremum over `r` of an infimum over the overlap `q`. This file shows that it is the
maximum of the potential `α Ψ q + ψ (γ + r) - r q / 2` over `r ≥ 0`, where `q` is the overlap of the
scalar channel with the signal-to-noise ratio `γ + r`. The overlaps at the maximizers are the
optimal overlaps.

An optimal overlap `q` at `γ` gives the supporting line of the formula with the slope `q / 2`. So
the formula is convex in `γ`, and its derivative is half the optimal overlap, which is unique at
every point where the formula is differentiable.

## Main definitions

* `ProbabilityTheory.IsOptimalGLMOverlap`: the optimal overlaps.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.exists_isOptimalGLMOverlap`: they exist.
* `ProbabilityTheory.IsRegularOutputChannel.glmSideRSFreeEntropy_add_mul_sub_le`: the supporting
  lines.
* `ProbabilityTheory.IsRegularOutputChannel.convexOn_glmSideRSFreeEntropy`: convexity in `γ`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Lemma 11. The source computes the derivative from the Legendre transform of `ψ`.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y]

/-- **The optimal overlaps of a generalized linear model** with `α` observations per coordinate and
a side channel of signal-to-noise ratio `γ`. The number `q` is the overlap of the scalar channel
with the signal-to-noise ratio `γ + r` for some `r ≥ 0`, and the potential at `(q, r)` is equal to
the replica-symmetric formula. -/
@[expose] def IsOptimalGLMOverlap (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ) (α γ q : ℝ) :
    Prop :=
  ∃ r, 0 ≤ r ∧ q = scalarChannelOverlap μ (γ + r) ∧
    glmSideRSFreeEntropy μ ν f α γ = α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q +
      scalarChannelFreeEntropy μ (γ + r) - 1 / 2 * r * q

theorem isOptimalGLMOverlap_def (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ) (α γ q : ℝ) :
    IsOptimalGLMOverlap μ ν f α γ q ↔ ∃ r, 0 ≤ r ∧ q = scalarChannelOverlap μ (γ + r) ∧
      glmSideRSFreeEntropy μ ν f α γ = α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q +
        scalarChannelFreeEntropy μ (γ + r) - 1 / 2 * r * q := .rfl

variable {ν : Measure Y} {f : Y → ℝ → ℝ} {μ : Measure ℝ} {α γ : ℝ}

/-- An optimal overlap is between zero and the second moment of the prior. -/
theorem IsOptimalGLMOverlap.mem_Icc [IsProbabilityMeasure μ] {q : ℝ}
    (h : IsOptimalGLMOverlap μ ν f α γ q) (h2 : Integrable (fun x => x ^ 2) μ) (hγ : 0 ≤ γ) :
    q ∈ Icc 0 (∫ x, x ^ 2 ∂μ) := by
  obtain ⟨r, hr, rfl, -⟩ := h
  exact ⟨scalarChannelOverlap_nonneg μ _, scalarChannelOverlap_le h2 (add_nonneg hγ hr)⟩

namespace IsRegularOutputChannel

variable [SigmaFinite ν] [IsProbabilityMeasure μ] {C m M : Y → ℝ}
  (hf : IsRegularOutputChannel ν f C m M) (h2 : Integrable (fun x => x ^ 2) μ)
include hf h2

/-- The potential is a continuous function of `γ ≥ 0` and `r ≥ 0`. -/
private theorem continuousOn_potential : ContinuousOn (fun p : ℝ × ℝ =>
    α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) (scalarChannelOverlap μ (p.1 + p.2)) +
      scalarChannelFreeEntropy μ (p.1 + p.2) - 1 / 2 * p.2 * scalarChannelOverlap μ (p.1 + p.2))
    (Ici 0 ×ˢ Ici 0) := by
  have ha : MapsTo (fun p : ℝ × ℝ => p.1 + p.2) (Ici 0 ×ˢ Ici 0) (Ici 0) := fun p hp =>
    add_nonneg hp.1 hp.2
  have h1 := (continuousOn_scalarChannelOverlap h2).comp
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => p.1 + p.2) (Ici 0 ×ˢ Ici 0)) ha
  have h3 := (continuousOn_scalarChannelFreeEntropy h2).comp
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => p.1 + p.2) (Ici 0 ×ˢ Ici 0)) ha
  have h4 := (hf.continuousOn_outputFreeEntropy _).comp h1 fun p hp =>
    ⟨scalarChannelOverlap_nonneg μ _, scalarChannelOverlap_le h2 (ha hp)⟩
  exact ((h4.const_mul α).add h3).sub
    ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ => 1 / 2 * p.2) _).mul h1)

/-- **The formula is the maximum of the potential**, and the maximum is attained in `[0, R]`, if `R`
is at least `α` times the integral of `C ^ 2 * M`. -/
private theorem exists_mem_Icc_eq_and_forall_le (hα : 0 ≤ α) (hγ : 0 ≤ γ) {R : ℝ}
    (hR : α * ∫ y, C y ^ 2 * M y ∂ν ≤ R) : ∃ r₀ ∈ Icc 0 R, glmSideRSFreeEntropy μ ν f α γ =
      α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) (scalarChannelOverlap μ (γ + r₀)) +
        scalarChannelFreeEntropy μ (γ + r₀) - 1 / 2 * r₀ * scalarChannelOverlap μ (γ + r₀) ∧
    ∀ r, 0 ≤ r → α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) (scalarChannelOverlap μ (γ + r)) +
      scalarChannelFreeEntropy μ (γ + r) - 1 / 2 * r * scalarChannelOverlap μ (γ + r) ≤
        glmSideRSFreeEntropy μ ν f α γ := by
  choose! a ha ha' using fun (q : ℝ) (hq : q ∈ Icc 0 (∫ x, x ^ 2 ∂μ)) =>
    hf.exists_supporting_slope_outputFreeEntropy hq
  have hR0 : 0 ≤ R :=
    (mul_nonneg hα (by linarith [hf.integral_sq_mul_div_two_nonneg])).trans hR
  have hcont := (hf.continuousOn_potential h2 (α := α)).comp
    (by fun_prop : ContinuousOn (fun r : ℝ => (γ, r)) (Icc 0 R)) fun r hr => ⟨hγ, hr.1⟩
  simp only [Function.comp_def] at hcont
  rw [glmSideRSFreeEntropy_def]
  obtain ⟨r₀, hr₀, heq, hle⟩ := exists_iSup_iInf_add_sub_mul_eq (c := 1 / 2) (S := Ici 0)
    (A := fun q => α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q) (a := fun q => 2 * (α * a q))
    (B := fun r => scalarChannelFreeEntropy μ (γ + r))
    (b := fun r => scalarChannelOverlap μ (γ + r)) (isCompact_Icc (a := 0) (b := R))
    (nonempty_Icc.2 hR0) Icc_subset_Ici_self
    (fun x hx y hy => by linarith [mul_le_mul_of_nonneg_left (ha' x hx y hy) hα])
    (fun r hr t ht => by
      linarith [scalarChannelFreeEntropy_add_mul_sub_le h2 (add_nonneg hγ hr) (add_nonneg hγ ht)])
    (fun q hq => ⟨mul_nonneg zero_le_two (mul_nonneg hα (ha q hq).1),
      by linarith [mul_le_mul_of_nonneg_left (ha q hq).2 hα]⟩)
    (fun r hr => ⟨scalarChannelOverlap_nonneg μ _, scalarChannelOverlap_le h2 (add_nonneg hγ hr)⟩)
    hcont
  exact ⟨r₀, hr₀, heq, fun r hr => (hle r hr).trans_eq heq.symm⟩

/-- **A lower bound of the formula for every `r ≥ 0`**: the potential at `r` and the overlap of the
scalar channel with the signal-to-noise ratio `γ + r`. -/
theorem add_sub_le_glmSideRSFreeEntropy (hα : 0 ≤ α) (hγ : 0 ≤ γ) {r : ℝ} (hr : 0 ≤ r) :
    α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) (scalarChannelOverlap μ (γ + r)) +
      scalarChannelFreeEntropy μ (γ + r) - 1 / 2 * r * scalarChannelOverlap μ (γ + r) ≤
        glmSideRSFreeEntropy μ ν f α γ :=
  (hf.exists_mem_Icc_eq_and_forall_le h2 hα hγ le_rfl).elim fun _ h => h.2.2 r hr

/-- **Optimal overlaps exist.** -/
theorem exists_isOptimalGLMOverlap (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    ∃ q, IsOptimalGLMOverlap μ ν f α γ q :=
  (hf.exists_mem_Icc_eq_and_forall_le h2 hα hγ le_rfl).elim fun r h => ⟨_, r, h.1.1, rfl, h.2.1⟩

/-- **A supporting line of the formula.** The line through the value at `γ` with the slope `q / 2`
lies below the formula on `[0, ∞)`, for every optimal overlap `q` at `γ`. -/
theorem glmSideRSFreeEntropy_add_mul_sub_le (hα : 0 ≤ α) (hγ : 0 ≤ γ) {q : ℝ}
    (hq : IsOptimalGLMOverlap μ ν f α γ q) {x : ℝ} (hx : 0 ≤ x) :
    glmSideRSFreeEntropy μ ν f α γ + q / 2 * (x - γ) ≤ glmSideRSFreeEntropy μ ν f α x := by
  have hqm := hq.mem_Icc h2 hγ
  obtain ⟨r, hr, rfl, h⟩ := hq
  rw [h]
  have hγr := add_nonneg hγ hr
  rcases le_total x (γ + r) with hxr | hxr
  · have h1 := hf.add_sub_le_glmSideRSFreeEntropy h2 hα hx (sub_nonneg.2 hxr)
    rw [add_sub_cancel] at h1
    linarith
  · have h1 := hf.add_sub_le_glmSideRSFreeEntropy h2 hα hx le_rfl
    have h3 := scalarChannelFreeEntropy_add_mul_sub_le h2 hγr hx
    have h4 := mul_le_mul_of_nonneg_left (hf.monotoneOn_outputFreeEntropy hqm
      ⟨scalarChannelOverlap_nonneg μ x, scalarChannelOverlap_le h2 hx⟩
      (monotoneOn_scalarChannelOverlap_Ici h2 hγr hx hxr)) hα
    rw [add_zero] at h1
    linarith

/-- **The formula is convex in the signal-to-noise ratio of the side channel.** -/
theorem convexOn_glmSideRSFreeEntropy (hα : 0 ≤ α) :
    ConvexOn ℝ (Ici 0) (glmSideRSFreeEntropy μ ν f α) :=
  convexOn_of_forall_exists_add_mul_sub_le (convex_Ici 0) fun _ hγ =>
    let ⟨_, hq⟩ := hf.exists_isOptimalGLMOverlap h2 hα hγ
    ⟨_, fun _ hx => hf.glmSideRSFreeEntropy_add_mul_sub_le h2 hα hγ hq hx⟩

/-- **The formula is differentiable for all but countably many signal-to-noise ratios** of the side
channel. -/
theorem countable_not_differentiableAt_glmSideRSFreeEntropy (hα : 0 ≤ α) :
    {γ ∈ Ioi (0 : ℝ) | ¬DifferentiableAt ℝ (glmSideRSFreeEntropy μ ν f α) γ}.Countable := by
  simpa only [interior_Ici] using
    (hf.convexOn_glmSideRSFreeEntropy h2 hα).countable_not_differentiableAt

/-- **The derivative of the formula is half the optimal overlap**, wherever it exists. -/
theorem deriv_glmSideRSFreeEntropy (hα : 0 ≤ α) (hγ : 0 < γ) {q : ℝ}
    (hq : IsOptimalGLMOverlap μ ν f α γ q)
    (hdiff : DifferentiableAt ℝ (glmSideRSFreeEntropy μ ν f α) γ) :
    deriv (glmSideRSFreeEntropy μ ν f α) γ = q / 2 :=
  (hdiff.hasDerivAt.eq_of_forall_add_mul_sub_le (Ici_mem_nhds hγ) fun _ hx =>
    hf.glmSideRSFreeEntropy_add_mul_sub_le h2 hα hγ.le hq hx).symm

/-- **The formula is differentiable where the optimal overlap is unique.** At `γ = 0` this is the
derivative from the right. -/
theorem hasDerivWithinAt_glmSideRSFreeEntropy (hα : 0 ≤ α) (hγ : 0 ≤ γ) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α γ p → p = q) :
    HasDerivWithinAt (glmSideRSFreeEntropy μ ν f α) (q / 2) (Ici 0) γ := by
  choose! r hr heq hle using fun x (hx : 0 ≤ x) =>
    hf.exists_mem_Icc_eq_and_forall_le (γ := x) h2 hα hx le_rfl
  have hopt (x : ℝ) (hx : 0 ≤ x) :
      IsOptimalGLMOverlap μ ν f α x (scalarChannelOverlap μ (x + r x)) :=
    ⟨r x, (hr x hx).1, rfl, heq x hx⟩
  have ht : Tendsto (fun x => scalarChannelOverlap μ (x + r x)) (𝓝[Ici 0] γ) (𝓝 q) := by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (eventually_mem_nhdsWithin.mono fun x hx => (hopt x hx).mem_Icc h2 hx) fun p _ hcl => hq p ?_
    obtain ⟨U, hU, hp⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have hU0 : ∀ᶠ x in (U : Filter ℝ), 0 ≤ x := hU self_mem_nhdsWithin
    obtain ⟨r₀, hr₀, hUr⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map r) (hU0.mono hr)
    have hx : Tendsto (fun x => x) (U : Filter ℝ) (𝓝 γ) := hU.trans nhdsWithin_le_nhds
    have hpot := (hf.continuousOn_potential h2 (α := α) (γ, r₀) ⟨hγ, hr₀.1⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx.prodMk_nhds hUr, hU0.mono fun x hx => ⟨hx, (hr x hx).1⟩⟩)
    have hlow : Tendsto (fun x => glmSideRSFreeEntropy μ ν f α γ +
        scalarChannelOverlap μ (γ + r γ) / 2 * (x - γ)) (U : Filter ℝ)
        (𝓝 (glmSideRSFreeEntropy μ ν f α γ)) := by
      simpa using ((hx.sub_const γ).const_mul _).const_add (glmSideRSFreeEntropy μ ν f α γ)
    have hpq := tendsto_nhds_unique hp
      (((continuousOn_scalarChannelOverlap h2) (γ + r₀) (add_nonneg hγ hr₀.1)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hx.add hUr, hU0.mono fun x hx => add_nonneg hx (hr x hx).1⟩))
    refine ⟨r₀, hr₀.1, hpq, hpq ▸ le_antisymm ?_ (hle γ hγ r₀ hr₀.1)⟩
    exact le_of_tendsto_of_tendsto hlow hpot (hU0.mono fun x hx =>
      (hf.glmSideRSFreeEntropy_add_mul_sub_le h2 hα hγ (hopt γ hγ) hx).trans_eq (heq x hx))
  have hγq := hq _ (hopt γ hγ)
  refine hγq ▸ hasDerivWithinAt_of_continuousWithinAt_of_le
    (g := fun x => scalarChannelOverlap μ (x + r x) / 2) hγ
    (fun x hx y hy => hf.glmSideRSFreeEntropy_add_mul_sub_le h2 hα hx (hopt x hx) hy) ?_
  rw [ContinuousWithinAt, hγq]
  exact ht.div_const 2

end IsRegularOutputChannel

end ProbabilityTheory
