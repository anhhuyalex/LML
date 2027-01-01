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

/-- The potential is a continuous function of `α`, `γ ≥ 0` and `r ≥ 0`. -/
private theorem continuousOn_potential : ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
    p.1.1 * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) (scalarChannelOverlap μ (p.1.2 + p.2)) +
      scalarChannelFreeEntropy μ (p.1.2 + p.2) -
        1 / 2 * p.2 * scalarChannelOverlap μ (p.1.2 + p.2)) ((univ ×ˢ Ici 0) ×ˢ Ici 0) := by
  have ha : MapsTo (fun p : (ℝ × ℝ) × ℝ => p.1.2 + p.2) ((univ ×ˢ Ici 0) ×ˢ Ici 0) (Ici 0) :=
    fun p hp => add_nonneg hp.1.2 hp.2
  have hc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => p.1.2 + p.2) ((univ ×ˢ Ici 0) ×ˢ Ici 0) := by
    fun_prop
  have h1 := (continuousOn_scalarChannelOverlap h2).comp hc ha
  have h3 := (continuousOn_scalarChannelFreeEntropy h2).comp hc ha
  have h4 := (hf.continuousOn_outputFreeEntropy _).comp h1 fun p hp =>
    ⟨scalarChannelOverlap_nonneg μ _, scalarChannelOverlap_le h2 (ha hp)⟩
  exact (((by fun_prop : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => p.1.1) _).mul h4).add h3).sub
    ((by fun_prop : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => 1 / 2 * p.2) _).mul h1)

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
  have hcont := (hf.continuousOn_potential h2).comp
    (by fun_prop : ContinuousOn (fun r : ℝ => ((α, γ), r)) (Icc 0 R))
      fun r hr => ⟨⟨mem_univ _, hγ⟩, hr.1⟩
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

/-- **Optimal overlaps are continuous where they are unique.** There is a choice of an optimal
overlap for all `α ≥ 0` and `γ ≥ 0` that is continuous at a point with a unique optimal overlap. -/
theorem exists_isOptimalGLMOverlap_tendsto (hα : 0 ≤ α) (hγ : 0 ≤ γ) {q : ℝ}
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α γ p → p = q) :
    ∃ Q : ℝ × ℝ → ℝ, (∀ a g, 0 ≤ a → 0 ≤ g → IsOptimalGLMOverlap μ ν f a g (Q (a, g))) ∧
      Tendsto Q (𝓝[Ici 0 ×ˢ Ici 0] (α, γ)) (𝓝 q) := by
  choose! r hr heq hle using fun (z : ℝ × ℝ) (hz : z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) =>
    hf.exists_mem_Icc_eq_and_forall_le h2 (α := z.1) (γ := z.2) hz.1 hz.2 le_rfl
  have hopt (z : ℝ × ℝ) (hz : z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :
      IsOptimalGLMOverlap μ ν f z.1 z.2 (scalarChannelOverlap μ (z.2 + r z)) :=
    ⟨r z, (hr z hz).1, rfl, heq z hz⟩
  have h0 : (α, γ) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨hα, hγ⟩
  refine ⟨fun z => scalarChannelOverlap μ (z.2 + r z), fun a g ha hg => hopt (a, g) ⟨ha, hg⟩,
    isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (eventually_mem_nhdsWithin.mono fun z hz => (hopt z hz).mem_Icc h2 hz.2)
      fun p _ hcl => hq p ?_⟩
  obtain ⟨U, hU, hp⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hU0 : ∀ᶠ z in (U : Filter (ℝ × ℝ)), z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := hU self_mem_nhdsWithin
  have hz : Tendsto (fun z => z) (U : Filter (ℝ × ℝ)) (𝓝 (α, γ)) := hU.trans nhdsWithin_le_nhds
  have hz2 := (continuous_snd.tendsto _).comp hz
  have hbd : ∀ᶠ z in (U : Filter (ℝ × ℝ)), r z ∈ Icc 0 ((α + 1) * ∫ y, C y ^ 2 * M y ∂ν) := by
    filter_upwards [hU0, ((continuous_fst.tendsto _).comp hz).eventually_le_const
      (lt_add_one α)] with z hz0 hz1
    exact ⟨(hr z hz0).1, (hr z hz0).2.trans (mul_le_mul_of_nonneg_right hz1
      (by linarith [hf.integral_sq_mul_div_two_nonneg]))⟩
  obtain ⟨r₀, hr₀, hUr⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map r) hbd
  have hpot {u : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hu : Tendsto u (U : Filter (ℝ × ℝ)) (𝓝 t))
      (hu0 : ∀ᶠ z in (U : Filter (ℝ × ℝ)), 0 ≤ u z) :=
    (hf.continuousOn_potential h2 ((α, γ), t) ⟨⟨mem_univ _, hγ⟩, ht⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hz.prodMk_nhds hu,
        (hU0.and hu0).mono fun z hz => ⟨⟨mem_univ _, hz.1.2⟩, hz.2⟩⟩)
  have hpq := tendsto_nhds_unique hp
    (((continuousOn_scalarChannelOverlap h2) (γ + r₀) (add_nonneg hγ hr₀.1)).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨hz2.add hUr, hU0.mono fun z hz => add_nonneg hz.2 (hr z hz).1⟩))
  refine ⟨r₀, hr₀.1, hpq, hpq ▸ le_antisymm ?_ (hle _ h0 r₀ hr₀.1)⟩
  refine (heq _ h0).trans_le (le_of_tendsto_of_tendsto
    (hpot (hr _ h0).1 tendsto_const_nhds (.of_forall fun _ => (hr _ h0).1))
    (hpot hr₀.1 hUr (hU0.mono fun z hz => (hr z hz).1)) (hU0.mono fun z hz => ?_))
  exact (hle z hz _ (hr _ h0).1).trans_eq (heq z hz)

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
  obtain ⟨Q, hopt, ht⟩ := hf.exists_isOptimalGLMOverlap_tendsto h2 hα hγ hq
  have hγq := hq _ (hopt α γ hα hγ)
  have ht' : Tendsto (fun x => Q (α, x)) (𝓝[Ici 0] γ) (𝓝 q) := by
    refine ht.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx =>
      ⟨hα, hx⟩⟩)
    exact ((Continuous.prodMk_right α).tendsto γ).mono_left nhdsWithin_le_nhds
  refine hγq ▸ hasDerivWithinAt_of_continuousWithinAt_of_le (g := fun x => Q (α, x) / 2) hγ
    (fun x hx y hy => hf.glmSideRSFreeEntropy_add_mul_sub_le h2 hα hx (hopt α x hα hx) hy) ?_
  rw [ContinuousWithinAt, hγq]
  exact ht'.div_const 2

end IsRegularOutputChannel

end ProbabilityTheory
