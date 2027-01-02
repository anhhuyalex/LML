/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOptimalOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapLaw
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelAveragedError
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelMeanOverlap
import LeanMachineLearning.ForMathlib.Probability.Moments.MonotoneMomentFamily
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The limit of the overlap in a generalized linear model

A signal with bounded independent coordinates is observed through a Gaussian design and a regular
output channel. The number of coordinates tends to infinity, and the number of observations per
coordinate tends to `α`. Let `q` be the unique optimal overlap of the replica-symmetric formula.
Then the overlap of the signal and a sample of its posterior law is at most `q + ε` in absolute
value, with a probability that tends to one.

The overlap concentrates for almost every strength of an additional side channel. Without the side
channel only the moments of the overlap are controlled: more data increase all of them, so they are
at most the moments for a side channel of small strength. In the source the moments are instead
controlled by the observation of a tensor.

If the side channel has a positive strength, then the overlap converges to `q` in quadratic mean.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.eventually_integral_pow_glmOverlapLaw_lt`: upper bounds
  for all moments of the overlap.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_measureReal_le_abs_glmOverlapLaw`: the upper
  bound in probability.
* `ProbabilityTheory.IsRegularOutputChannel.tendsto_integral_sq_sub_glmOverlapLaw`: the limit of the
  overlap with a side channel.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Proposition 9.
-/

public section

open Filter MeasureTheory Real Set TauCeti
open scoped Topology

namespace ProbabilityTheory.IsRegularOutputChannel

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {C m M : Y → ℝ} {B : ℝ}
  (hf : IsRegularOutputChannel ν f C m M) (hB : ∀ᵐ x ∂μ, |x| ≤ B)
  {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)]
  [∀ i, Nonempty (ι i)] {α γ q : ℝ}
  (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
  (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop)
include hf hB hlim hcard

/-- The standard deviation of the overlap tends to zero on average over the strength of the side
channel. -/
private theorem tendsto_lintegral_sqrt_integral_sq_sub_glmOverlapLaw {s : ℝ} (hs : 0 < s) (S : ℝ) :
    Tendsto (fun i => ∫⁻ t in Icc s S, ENNReal.ofReal √(∫ x, (x -
      ∫ y, y ∂glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 √t 0) ^ 2
        ∂glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 √t 0)) l (𝓝 0) := by
  simp only [hf.integral_sq_sub_glmOverlapLaw hB]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact .of_forall fun _ => le_top
  obtain ⟨n₀, hn₀⟩ := hf.exists_forall_lintegral_sqrt_glmOverlapVariance_le hB
    (abs_nonneg (α + 1)) hs S (ENNReal.toReal_pos hε.ne' hε')
  filter_upwards [hcard.eventually_ge_atTop n₀,
    hlim.eventually_le_const ((lt_add_one α).trans_le (le_abs_self _))] with i hi hα
  have hn : (0 : ℝ) < Fintype.card (ι i) := by positivity
  refine (hn₀ (κ i) (ι i) hi ((div_le_iff₀ hn).1 hα) _ 0 0 ?_).trans_eq (ENNReal.ofReal_toReal hε')
  rw [inv_pow, sq_sqrt hn.le, mul_inv_cancel₀ hn.ne']

/-- **Upper bounds for all moments of the overlap.** Let `q` be the unique optimal overlap at the
signal-to-noise ratio `γ ≥ 0` of the side channel. Then the `k`-th moment of the overlap is
eventually below every number `c > q ^ k`. The case `γ = 0` is the model without a side channel. -/
theorem eventually_integral_pow_glmOverlapLaw_lt (hγ : 0 ≤ γ)
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α γ p → p = q) (k : ℕ) {c : ℝ} (hc : q ^ k < c) :
    ∀ᶠ i in l, ∫ x, x ^ k
      ∂glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 √γ 0 < c := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hα : 0 ≤ α := ge_of_tendsto' hlim fun i => by positivity
  have hd := (hf.hasDerivWithinAt_glmSideRSFreeEntropy (integrable_pow_of_ae_abs_le hB 2) hα hγ
    hq).mono (Ici_subset_Ici.2 hγ)
  have (i : T) (t : ℝ) := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ i) (ι := ι i)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card (ι i)))⁻¹ 0 √t 0
  refine eventually_integral_pow_lt_of_monotoneOn
    (P := fun i t => glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 √t 0)
    (fun i t => ae_abs_le_glmOverlapLaw hB _ _ _ _) (fun i k t _ t' _ h => ?_) (fun i t => ?_)
    (fun b hb => ?_) (fun s hs S => hf.tendsto_lintegral_sqrt_integral_sq_sub_glmOverlapLaw hB hlim
      hcard (hγ.trans_lt hs) S) k hc
  · exact (hf.integral_pow_glmOverlapLaw_nonneg_and_mono hB _ 0 0
      ((abs_of_nonneg (sqrt_nonneg t)).trans_le (sqrt_le_sqrt h)) k).2
  · simpa only [pow_one] using (hf.integral_pow_glmOverlapLaw_nonneg_and_mono hB _ 0 0
      (abs_of_nonneg (sqrt_nonneg t)).le 1).1
  · have h := eventually_eventually_lt_of_forall_add_mul_sub_le self_mem_nhdsWithin
      (fun t (ht : γ ≤ t) y (hy : γ ≤ y) => .of_forall fun i => hf.glmSideFreeEntropy_add_mul_sub_le
        hB (κ i) (ι i) (√(Fintype.card (ι i)))⁻¹ 0 0 (hγ.trans ht) (hγ.trans hy))
      (fun y hy => hf.tendsto_glmSideFreeEntropy hB (hγ.trans hy) hlim hcard) hd
      (div_lt_div_of_pos_right hb two_pos)
    refine h.mono fun t ht => ht.mono fun i hi => ?_
    rw [hf.integral_id_glmOverlapLaw hB]
    exact (div_lt_div_iff_of_pos_right two_pos).1 hi

/-- **The upper bound for the overlap in probability.** Let `q` be the unique optimal overlap at the
signal-to-noise ratio `γ ≥ 0` of the side channel. Then the probability that the overlap is at least
`b` in absolute value tends to zero for every `b > q`. The case `γ = 0` is the model without a side
channel. -/
theorem tendsto_measureReal_le_abs_glmOverlapLaw (hγ : 0 ≤ γ)
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α γ p → p = q) {b : ℝ} (hb : q < b) :
    Tendsto (fun i => (glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 √γ 0).real
      {x | b ≤ |x|}) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hα : 0 ≤ α := ge_of_tendsto' hlim fun i => by positivity
  have h2 := integrable_pow_of_ae_abs_le hB 2
  obtain ⟨p, hp⟩ := hf.exists_isOptimalGLMOverlap h2 hα hγ
  have (i : T) := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ i) (ι := ι i)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card (ι i)))⁻¹ 0 √γ 0
  exact tendsto_measureReal_le_abs_of_eventually_integral_pow_lt
    (fun i => ae_abs_le_glmOverlapLaw hB _ _ _ _) ((hp.mem_Icc h2 hγ).1.trans_eq (hq p hp))
    (fun k c hc => hf.eventually_integral_pow_glmOverlapLaw_lt hB hlim hcard hγ hq k hc) hb

/-- **The limit of the overlap with a side channel.** Let `q` be the unique optimal overlap at the
signal-to-noise ratio `γ > 0` of the side channel. Then the overlap of the signal and a sample of
its posterior law converges to `q` in quadratic mean. -/
theorem tendsto_integral_sq_sub_glmOverlapLaw (hγ : 0 < γ)
    (hq : ∀ p, IsOptimalGLMOverlap μ ν f α γ p → p = q) :
    Tendsto (fun i => ∫ x, (x - q) ^ 2
      ∂glmOverlapLaw (κ i) (ι i) μ ν f (√(Fintype.card (ι i)))⁻¹ 0 √γ 0) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hα : 0 ≤ α := ge_of_tendsto' hlim fun i => by positivity
  have h2 := integrable_pow_of_ae_abs_le hB 2
  obtain ⟨p, hp⟩ := hf.exists_isOptimalGLMOverlap h2 hα hγ.le
  have hd := (hf.hasDerivWithinAt_glmSideRSFreeEntropy h2 hα hγ.le hq).hasDerivAt (Ici_mem_nhds hγ)
  have (i : T) := isProbabilityMeasure_glmOverlapLaw (μ := μ) (κ := κ i) (ι := ι i)
    hf.measurable_density (fun y s => (hf.density_pos y s).le) hf.integral_eq_one
    (√(Fintype.card (ι i)))⁻¹ 0 √γ 0
  refine tendsto_integral_sq_sub_of_tendsto_integral
    (fun i => ae_abs_le_glmOverlapLaw hB _ _ _ _) ?_
    fun c hc => hf.eventually_integral_pow_glmOverlapLaw_lt hB hlim hcard hγ.le hq 2 hc
  simp only [hf.integral_id_glmOverlapLaw hB]
  exact hf.tendsto_glmMeanOverlap hB hγ hlim hcard (hq p hp ▸ hp)
    hd.differentiableAt

end ProbabilityTheory.IsRegularOutputChannel
