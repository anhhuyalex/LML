/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Statistics.Nonparametric.GaussianSequence.SoftThreshold

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SmoothedPosPart
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The state evolution equation of the lasso

The asymptotic risk of the lasso is described by the equation
`τ² = σ² + δ⁻¹ 𝔼 (η_{ατ} (X + τ Z) - X)²`, where `η` is soft thresholding, `X` has the law `μ` of
the signal and `Z` is a standard Gaussian.  For noise `σ > 0` it has a positive solution if and only
if the risk of soft thresholding at the origin is below `δ`, and the solution is then unique.  No
moment of `X` is needed, and the existence statement does not see the dimension of the signal: the
abstract theorem lets `X` live in any space with a continuous real scalar action.

The proof divides by `τ²`: the right side becomes `σ² / τ² + δ⁻¹ 𝔼 r_α (X / τ)`, where the risk
`r_α θ` of soft thresholding increases with `|θ|`.

## Main results

* `TauCeti.softThresholdRisk_le_of_abs_le`: the risk of soft thresholding increases with `|θ|`.
* `TauCeti.monotoneOn_mul_softThresholdRisk_inv_sqrt`: the state evolution map of soft
  thresholding increases with the variance.
* `ProbabilityTheory.existsUnique_sq_add_sq_mul_integral_comp_div_eq_iff`: the equation
  `σ² + τ² ∫ ρ (τ⁻¹ • x) ∂μ = τ²` for a bounded continuous `ρ` increasing along rays.
* `ProbabilityTheory.existsUnique_softThreshold_stateEvolution_iff`: the lasso equation.

## References

* D. Donoho, A. Maleki and A. Montanari, *Message-passing algorithms for compressed sensing*,
  PNAS 106, 2009.
* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform. Theory 58,
  2012, Proposition 1.3.
* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 12.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TauCeti

/-- The risk of soft thresholding is an even function of the mean. -/
@[simp]
theorem softThresholdRisk_neg (lam θ : ℝ) :
    softThresholdRisk lam (-θ) = softThresholdRisk lam θ := by
  have hneg : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  rw [softThresholdRisk_def, softThresholdRisk_def,
    ← hneg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (softThreshold lam (-θ + -z) - -θ) ^ 2 = (softThreshold lam (θ + z) - θ) ^ 2
  rw [← neg_add, softThreshold_neg]
  ring

/-- The derivative of the risk of soft thresholding in the mean. -/
theorem hasDerivAt_softThresholdRisk {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    HasDerivAt (softThresholdRisk lam)
      (2 * θ * (1 - ((gaussianReal 0 1).real (Ioi (lam - θ)) +
        (gaussianReal 0 1).real (Ioi (lam + θ))))) θ := by
  have h := (hasDerivAt_softThresholdRisk_sub_sq hlam θ).add (hasDerivAt_pow 2 θ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp
  · simp
    ring

/-- The risk of soft thresholding is continuous in the mean. -/
theorem continuous_softThresholdRisk {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (softThresholdRisk lam) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_softThresholdRisk hlam θ).continuousAt

/-- **The risk of soft thresholding increases with the absolute value of the mean.** -/
theorem softThresholdRisk_le_of_abs_le {lam : ℝ} (hlam : 0 ≤ lam) {a b : ℝ} (hab : |a| ≤ |b|) :
    softThresholdRisk lam a ≤ softThresholdRisk lam b := by
  have habs (t : ℝ) : softThresholdRisk lam t = softThresholdRisk lam |t| := by
    rcases abs_choice t with h | h <;> simp [h]
  have hmono : MonotoneOn (softThresholdRisk lam) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_softThresholdRisk hlam).continuousOn
      (fun θ _ => (hasDerivAt_softThresholdRisk hlam θ).hasDerivWithinAt) fun θ hθ => ?_
    rw [interior_Ici, mem_Ioi] at hθ
    have hneg : (gaussianReal 0 1).real (Ioi (lam - θ)) =
        (gaussianReal 0 1).real (Iio (θ - lam)) := by
      have hmap : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := 0) (v := 1)
      conv_lhs => rw [← hmap]
      rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
      congr 1
      ext z
      simp only [mem_preimage, mem_Ioi, mem_Iio]
      constructor <;> intro h <;> linarith
    have hle : (gaussianReal 0 1).real (Iio (θ - lam)) ≤
        (gaussianReal 0 1).real (Iic (lam + θ)) :=
      measureReal_mono fun z hz => (le_of_lt hz).trans (by linarith)
    have hcompl : (gaussianReal 0 1).real (Ioi (lam + θ)) =
        1 - (gaussianReal 0 1).real (Iic (lam + θ)) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    exact mul_nonneg (by positivity) (by linarith)
  rw [habs a, habs b]
  exact hmono (abs_nonneg a) (abs_nonneg b) hab

/-- The mean squared error of soft thresholding at noise level `τ` and threshold `ατ` is `τ²` times
the risk of unit noise at the rescaled signal `x / τ`. -/
theorem integral_sq_softThreshold_mul_add_mul_sub {τ : ℝ} (hτ : 0 < τ) (α x : ℝ) :
    ∫ z, (softThreshold (α * τ) (x + τ * z) - x) ^ 2 ∂gaussianReal 0 1 =
      τ ^ 2 * softThresholdRisk α (τ⁻¹ * x) := by
  rw [softThresholdRisk_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hx : x = τ * (τ⁻¹ * x) := by field_simp
  have e : x + τ * z = τ * (τ⁻¹ * x + z) := by rw [mul_add, ← hx]
  change (softThreshold (α * τ) (x + τ * z) - x) ^ 2 =
    τ ^ 2 * (softThreshold α (τ⁻¹ * x + z) - τ⁻¹ * x) ^ 2
  rw [e, mul_comm α, softThreshold_mul hτ.le]
  conv_lhs => arg 1; arg 2; rw [hx]
  rw [← mul_sub, mul_pow]

/-- The part of the risk coming from the observations which are set to zero. -/
theorem sq_mul_le_softThresholdRisk {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    θ ^ 2 * (1 - ((gaussianReal 0 1).real (Ioi (lam - θ)) +
      (gaussianReal 0 1).real (Ioi (lam + θ)))) ≤ softThresholdRisk lam θ := by
  set A : Set ℝ := {z | |θ + z| ≤ lam} with hA
  have hAm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hsym : (gaussianReal 0 1).real (Iio (-lam - θ)) =
      (gaussianReal 0 1).real (Ioi (lam + θ)) := by
    have hmap : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_rhs => rw [← hmap]
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext z
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro h <;> linarith
  have hcover : (univ : Set ℝ) ⊆ A ∪ (Ioi (lam - θ) ∪ Iio (-lam - θ)) := fun z _ => by
    by_cases h : |θ + z| ≤ lam
    · exact Or.inl h
    rw [abs_le, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact Or.inr (Or.inr (by rw [mem_Iio]; linarith))
    · exact Or.inr (Or.inl (by rw [mem_Ioi]; linarith))
  have h1 : 1 ≤ (gaussianReal 0 1).real A + ((gaussianReal 0 1).real (Ioi (lam - θ)) +
      (gaussianReal 0 1).real (Ioi (lam + θ))) := by
    rw [← probReal_univ (μ := gaussianReal 0 1), ← hsym]
    refine (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add_right (measureReal_union_le _ _) _
  have hmem : MemLp (fun z => softThreshold lam (θ + z) - θ) 2 (gaussianReal 0 1) :=
    ((lipschitzWith_softThreshold hlam).comp_memLp (softThreshold_of_abs_le (by simpa))
      ((memLp_const θ).add IsGaussian.memLp_two_id)).sub (memLp_const θ)
  calc _ ≤ θ ^ 2 * (gaussianReal 0 1).real A :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ)
    _ = ∫ z, A.indicator (fun _ => θ ^ 2) z ∂gaussianReal 0 1 := by
        rw [integral_indicator_const _ hAm, smul_eq_mul, mul_comm]
    _ ≤ ∫ z, (softThreshold lam (θ + z) - θ) ^ 2 ∂gaussianReal 0 1 := by
        refine integral_mono ((integrable_const _).indicator hAm) hmem.integrable_sq fun z => ?_
        by_cases hz : z ∈ A
        · rw [indicator_of_mem hz, softThreshold_of_abs_le hz, zero_sub, neg_sq]
        · rw [indicator_of_notMem hz]
          exact sq_nonneg _
    _ = softThresholdRisk lam θ := (softThresholdRisk_def lam θ).symm

/-- **The state evolution map of soft thresholding is increasing**: `s r_α (x / √s)`, the mean
squared error at noise variance `s` with threshold `α √s`, increases with `s`. -/
theorem monotoneOn_mul_softThresholdRisk_inv_sqrt {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    MonotoneOn (fun s => s * softThresholdRisk α ((√s)⁻¹ * x)) (Ioi 0) := by
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun s => s * softThresholdRisk α ((√s)⁻¹ * x))
      (softThresholdRisk α ((√s)⁻¹ * x) - ((√s)⁻¹ * x) ^ 2 *
        (1 - ((gaussianReal 0 1).real (Ioi (α - (√s)⁻¹ * x)) +
          (gaussianReal 0 1).real (Ioi (α + (√s)⁻¹ * x))))) s := by
    have h0 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have h1 := (((hasDerivAt_id s).sqrt hs.ne').inv h0).mul_const x
    have h2 := (hasDerivAt_id s).mul
      ((hasDerivAt_softThresholdRisk hα ((√s)⁻¹ * x)).comp s h1)
    refine h2.congr_deriv ?_
    have hss : √s ^ 2 = s := Real.sq_sqrt hs.le
    simp only [id_eq, Function.comp_apply, Pi.inv_apply]
    set t := √s with ht
    rw [← hss]
    simp only [ht]
    field_simp
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s _ => ?_
  exact sub_nonneg.2 (sq_mul_le_softThresholdRisk hα _)

end TauCeti

namespace ProbabilityTheory

/-- The probability that `|f x + g z|` exceeds a level is measurable in the parameter `x`. -/
theorem measurable_measureReal_lt_abs_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] (θ : ℝ) {f : α → ℝ} {g : β → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => ν.real {z | θ < |f x + g z|} := by
  have hs : MeasurableSet {w : α × β | θ < |f w.1 + g w.2|} :=
    measurableSet_lt measurable_const
      (by fun_prop)
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

open TauCeti

variable {E : Type*} [TopologicalSpace E] [Zero E] [MulActionWithZero ℝ E] [ContinuousSMul ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {ρ : E → ℝ} {σ C : ℝ}

omit [TopologicalSpace E] [ContinuousSMul ℝ E] [OpensMeasurableSpace E] [IsProbabilityMeasure μ] in
/-- The function `τ ↦ σ² / τ² + ∫ ρ (τ⁻¹ • x) ∂μ` is strictly decreasing on the positive reals if
`ρ` increases along the rays from the origin and `σ > 0`. -/
theorem strictAntiOn_sq_div_add_integral
    (hρm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ (t • x) ≤ ρ x) (hσ : 0 < σ)
    (hint : ∀ τ : ℝ, Integrable (fun x => ρ (τ⁻¹ • x)) μ) :
    StrictAntiOn (fun τ : ℝ => σ ^ 2 / τ ^ 2 + ∫ x, ρ (τ⁻¹ • x) ∂μ) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have hsmul (x : E) : b⁻¹ • x = (a / b) • a⁻¹ • x := by
    rw [smul_smul]
    congr 1
    field_simp
  refine add_lt_add_of_lt_of_le ?_ (integral_mono (hint b) (hint a) fun x => ?_)
  · exact div_lt_div_of_pos_left (pow_pos hσ 2) (pow_pos ha 2)
      (pow_lt_pow_left₀ hab ha.le two_ne_zero)
  · simp only [hsmul x]
    exact hρm _ ⟨(div_pos ha hb).le, (div_le_one hb).2 hab.le⟩ _

private theorem continuousOn_integral_comp_inv_smul (hρc : Continuous ρ) (hρC : ∀ x, ‖ρ x‖ ≤ C) :
    ContinuousOn (fun τ : ℝ => ∫ x, ρ (τ⁻¹ • x) ∂μ) (Ioi 0) := by
  refine continuousOn_of_dominated (bound := fun _ => C)
    (fun τ _ => (hρc.comp (continuous_const_smul τ⁻¹)).aestronglyMeasurable)
    (fun τ _ => ae_of_all _ fun x => hρC _) (integrable_const _)
    (ae_of_all _ fun x => hρc.comp_continuousOn ?_)
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun τ hτ => ne_of_gt hτ
  exact (continuousOn_inv₀.mono hsub).smul continuousOn_const

private theorem tendsto_integral_comp_inv_smul (hρc : Continuous ρ) (hρC : ∀ x, ‖ρ x‖ ≤ C) :
    Tendsto (fun τ : ℝ => ∫ x, ρ (τ⁻¹ • x) ∂μ) atTop (𝓝 (ρ 0)) := by
  have h : Tendsto (fun τ : ℝ => ∫ x, ρ (τ⁻¹ • x) ∂μ) atTop (𝓝 (∫ _, ρ 0 ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun τ => (hρc.comp (continuous_const_smul τ⁻¹)).aestronglyMeasurable)
      (Eventually.of_forall fun τ => ae_of_all _ fun x => hρC _) (integrable_const _)
      (ae_of_all _ fun x => (hρc.tendsto 0).comp
        (zero_smul ℝ x ▸ tendsto_inv_atTop_zero.smul_const x))
  simpa using h

/-- **A scale-invariant state evolution equation has exactly one solution.**  Let `ρ` be
continuous, bounded above and increasing along the rays from the origin, and let `σ > 0`.  The
equation `σ² + τ² ∫ ρ (τ⁻¹ • x) ∂μ x = τ²` has a positive solution if and only if `ρ 0 < 1`,
and the solution is then unique. -/
theorem existsUnique_sq_add_sq_mul_integral_comp_div_eq_iff (hρc : Continuous ρ)
    (hρm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ (t • x) ≤ ρ x) (hρC : ∀ θ, ρ θ ≤ C) (hσ : 0 < σ) :
    (∃! τ, 0 < τ ∧ σ ^ 2 + τ ^ 2 * ∫ x, ρ (τ⁻¹ • x) ∂μ = τ ^ 2) ↔ ρ 0 < 1 := by
  have h0 (θ : E) : ρ 0 ≤ ρ θ := by simpa using hρm 0 (by simp) θ
  have hbound (θ : E) : ‖ρ θ‖ ≤ max C (-ρ 0) := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [h0 θ, le_max_right C (-ρ 0)], (hρC θ).trans (le_max_left _ _)⟩
  have hmeas (τ : ℝ) : AEStronglyMeasurable (fun x => ρ (τ⁻¹ • x)) μ :=
    (hρc.comp (continuous_const_smul τ⁻¹)).aestronglyMeasurable
  have hint (τ : ℝ) : Integrable (fun x => ρ (τ⁻¹ • x)) μ :=
    Integrable.of_bound (hmeas τ) _ (ae_of_all _ fun x => hbound _)
  have hlow (τ : ℝ) : ρ 0 ≤ ∫ x, ρ (τ⁻¹ • x) ∂μ := by
    simpa using integral_mono (integrable_const (μ := μ) (ρ 0)) (hint τ) fun x => h0 _
  set G : ℝ → ℝ := fun τ => σ ^ 2 / τ ^ 2 + ∫ x, ρ (τ⁻¹ • x) ∂μ with hG
  have heq (τ : ℝ) (hτ : 0 < τ) :
      σ ^ 2 + τ ^ 2 * ∫ x, ρ (τ⁻¹ • x) ∂μ = τ ^ 2 ↔ G τ = 1 := by
    have h : G τ * τ ^ 2 = σ ^ 2 + τ ^ 2 * ∫ x, ρ (τ⁻¹ • x) ∂μ := by
      simp only [hG]
      field_simp
    rw [← h]
    exact mul_eq_right₀ (pow_pos hτ 2).ne'
  have hanti : StrictAntiOn G (Ioi 0) := strictAntiOn_sq_div_add_integral hρm hσ hint
  constructor
  · rintro ⟨τ, ⟨hτ, h⟩, -⟩
    have := mul_le_mul_of_nonneg_left (hlow τ) (sq_nonneg τ)
    have : τ ^ 2 * ρ 0 < τ ^ 2 * 1 := by nlinarith [pow_pos hσ 2]
    exact lt_of_mul_lt_mul_left this (sq_nonneg τ)
  intro hρ0
  have hcont : ContinuousOn G (Ioi 0) :=
    (continuousOn_const.div (continuousOn_pow 2) fun τ (hτ : 0 < τ) => (pow_pos hτ 2).ne').add
      (continuousOn_integral_comp_inv_smul hρc hbound)
  have hlim : Tendsto G atTop (𝓝 (ρ 0)) := by
    simpa [hG] using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero) :
      Tendsto (fun τ : ℝ => σ ^ 2 / τ ^ 2) atTop (𝓝 0)).add
        (tendsto_integral_comp_inv_smul (μ := μ) hρc hbound)
  -- at `σ / √(1 - ρ 0)` the value is at least `1`, and far out it is below `1`
  set a := σ / √(1 - ρ 0)
  have ha : 0 < a := div_pos hσ (Real.sqrt_pos.2 (sub_pos.2 hρ0))
  have hGa : 1 ≤ G a := by
    have h : σ ^ 2 / a ^ 2 = 1 - ρ 0 := by
      rw [div_pow, Real.sq_sqrt (sub_pos.2 hρ0).le, div_div_cancel₀ (pow_pos hσ 2).ne']
    simp only [hG, h]
    linarith [hlow a]
  obtain ⟨b, hGb, hab⟩ := ((hlim.eventually_lt_const hρ0).and (eventually_ge_atTop a)).exists
  obtain ⟨τ, hτ, hGτ⟩ := intermediate_value_Icc' hab
    (hcont.mono fun t ht => ha.trans_le ht.1) ⟨hGb.le, hGa⟩
  have hτ0 : 0 < τ := ha.trans_le hτ.1
  refine ⟨τ, ⟨hτ0, (heq τ hτ0).2 hGτ⟩, fun t ⟨ht, hte⟩ => ?_⟩
  exact hanti.injOn ht hτ0 (((heq t ht).1 hte).trans hGτ.symm)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ : ℝ}

/-- **The state evolution equation of the lasso** (Donoho, Maleki and Montanari; Bayati and
Montanari, Proposition 1.3).  For noise `σ > 0`, sampling ratio `δ > 0` and threshold `α ≥ 0`, the
equation `σ² + δ⁻¹ 𝔼 (η_{ατ} (X + τ Z) - X)² = τ²` has a positive solution `τ` if and only if the
risk of soft thresholding at the origin is below `δ`, and the solution is then unique. -/
theorem existsUnique_softThreshold_stateEvolution_iff {δ α : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hα : 0 ≤ α) :
    (∃! τ, 0 < τ ∧ σ ^ 2 + δ⁻¹ * ∫ x, ∫ z, (softThreshold (α * τ) (x + τ * z) - x) ^ 2
        ∂gaussianReal 0 1 ∂μ = τ ^ 2) ↔ softThresholdRisk α 0 < δ := by
  have hscale (τ : ℝ) (hτ : 0 < τ) :
      δ⁻¹ * ∫ x, ∫ z, (softThreshold (α * τ) (x + τ * z) - x) ^ 2 ∂gaussianReal 0 1 ∂μ =
        τ ^ 2 * ∫ x, δ⁻¹ * softThresholdRisk α (τ⁻¹ * x) ∂μ := by
    simp only [integral_sq_softThreshold_mul_add_mul_sub hτ, integral_const_mul]
    ring
  have key := existsUnique_sq_add_sq_mul_integral_comp_div_eq_iff (μ := μ) (σ := σ)
    (ρ := fun θ : ℝ => δ⁻¹ * softThresholdRisk α θ) (C := δ⁻¹ * (1 + α ^ 2))
    (continuous_const.mul (continuous_softThresholdRisk hα))
    (fun t ht x => mul_le_mul_of_nonneg_left (softThresholdRisk_le_of_abs_le hα (by
      rw [smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg x) ht.2)) (inv_nonneg.2 hδ.le))
    (fun θ => mul_le_mul_of_nonneg_left (softThresholdRisk_le_one_add_sq hα θ)
      (inv_nonneg.2 hδ.le)) hσ
  simp only [smul_eq_mul] at key
  rw [inv_mul_eq_div, div_lt_one hδ] at key
  refine Iff.trans (existsUnique_congr fun τ => and_congr_right fun hτ => ?_) key
  rw [hscale τ hτ]

end ProbabilityTheory
