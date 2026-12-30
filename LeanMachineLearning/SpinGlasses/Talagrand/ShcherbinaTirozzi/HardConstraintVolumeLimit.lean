/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.VolumeInBalls
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBallVolume
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintThresholdStability
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimumLimit

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialGrowthRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.GrowthConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The exponential rate of the volume of the solutions of hard constraints

Let `g k` be independent standard Gaussian vectors in `ℝ^n`, and let `τ k` be thresholds, `k < M`.
Let `n → ∞`, and let the measures `n⁻¹ ∑ k, δ_{τ k}` converge with quadratic growth to a measure `ν`
of mass less than one. Then the normalized logarithm of the volume of the set of the points `σ` with
`⟪g k, σ⟫ / √n ≥ τ k` for all `k` and `‖σ‖² ≤ ρ n` converges to
`thresholdLawHardInf ν ρ + log (2 π e) / 2`, with exponentially small error probability. The
thresholds need not be bounded, and the limit can be `-∞`.

The index of the family is arbitrary, with a filter `l`. So the result applies to one sequence of
thresholds, and also to random thresholds, if `l` is the filter of their likely values.

Bounded thresholds are the volume formula in balls. In general the thresholds are truncated. The
volume is stable under a small change of the thresholds in mean square, at a small cost in the
radius, and the limit is continuous in the law and in the radius.

## Main results

* `SpinGlasses.tendsto_log_volume_hardConstraint_ball`: the limit.
* `SpinGlasses.tendsto_log_volume_hardConstraint_ball_of_finrank_eq`: the limit for Gaussian vectors
  in general finite-dimensional spaces.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open TauCeti.Probability (measurePreserving_ofLp_stdGaussian)
open scoped ENNReal NNReal Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- The law of the Gaussian constraint matrix. -/
local notation "gaussianMatrix[" M ", " n "]" =>
  Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin n => gaussianReal 0 1

/-- The solutions of the constraints with thresholds `τ` in the ball of squared radius `ρ n`. -/
local macro "sol[" n:term ", " g:term ", " τ:term ", " ρ:term "]" : term =>
  `({σ : EuclideanSpace ℝ (Fin $n) |
    (∀ k, $τ k ≤ (√($n : ℝ))⁻¹ * ∑ i, $g k i * σ i) ∧ ‖σ‖ ^ 2 ≤ $ρ * ($n : ℝ)})

/-- The constant `log (2 π e) / 2`. -/
local notation "c₀" => Real.log (2 * Real.pi * Real.exp 1) / 2

variable {ι : Type*} {l : Filter ι} {n M : ι → ℕ} {τ : ∀ i, Fin (M i) → ℝ} {ν : Measure ℝ}
  [IsFiniteMeasure ν] {ρ : ℝ}

/-- The volume of the solutions in a ball is finite. -/
private theorem volume_sol_ne_top (n M : ℕ) (g : Fin M → Fin n → ℝ) (τ : Fin M → ℝ) (ρ : ℝ) :
    volume sol[n, g, τ, ρ] ≠ ∞ :=
  volume_inter_sq_norm_le_ne_top {σ : ℝ^n | ∀ k, τ k ≤ (√(n : ℝ))⁻¹ * ∑ i, g k i * σ i} _

omit [IsFiniteMeasure ν] in
/-- The number of constraints per dimension is eventually at most a number between `ν(ℝ)` and one.
-/
private theorem eventually_card_le (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) :
    ∀ᶠ i in l, 0 < n i ∧ (M i : ℝ) ≤ (1 + ν.real univ) / 2 * n i := by
  have h1 := h.tendsto_measureReal_univ fun t => sq_nonneg t
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    h1.eventually (gt_mem_nhds (by linarith only [hν1] : ν.real univ < (1 + ν.real univ) / 2))]
    with i hi hi'
  simp only [measureReal_univ_smul_sum_dirac, NNReal.coe_inv, NNReal.coe_natCast,
    Fintype.card_fin] at hi'
  rw [inv_mul_lt_iff₀ (Nat.cast_pos.2 hi)] at hi'
  exact ⟨hi, by linarith only [hi']⟩

/-- **Bounded thresholds and a finite limit**: the two-sided estimate. -/
private theorem eventually_exp_le_volume_le_exp {L : ℝ} (hL : ∀ i k, |τ i k| ≤ L)
    (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1) (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν)
    (hρ : thresholdLawHardInf ν ρ ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in exponentiallyLikely l n fun i => gaussianMatrix[M i, n i],
      Real.exp (n z.1 * ((thresholdLawHardInf ν ρ).toReal + c₀ - ε)) ≤
          volume.real sol[(n z.1), z.2, (τ z.1), ρ] ∧
        volume.real sol[(n z.1), z.2, (τ z.1), ρ] ≤
          Real.exp (n z.1 * ((thresholdLawHardInf ν ρ).toReal + c₀ + ε)) := by
  have hν' := hν.max_zero_sq
  have hρ0 : 0 < ρ := not_le.1 fun h0 => hρ (thresholdLawHardInf_of_nonpos ν h0)
  -- a slightly smaller radius with a finite value
  obtain ⟨ρ', ⟨hρ', hρ'0⟩, hρ'ρ⟩ := (((Filter.Eventually.and
    ((isOpen_setOf_thresholdLawHardInf_ne_bot hν').mem_nhds hρ)
    (lt_mem_nhds hρ0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio ρ))).exists
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 - (thresholdLawHardInf ν ρ').toReal := ⟨_, rfl⟩
  obtain ⟨K, hK, hD⟩ := exists_measureReal_volume_ball_not_le (ρ₀ := ρ) (ρ₁ := ρ) (L := L) B
    (sub_pos.2 hρ'ρ) (sub_lt_self ρ hρ'0)
    (by linarith only [hν1] : (1 + ν.real univ) / 2 < 1) (half_pos hε)
  have hcard := eventually_card_le hn hν1 h
  have hmass : ∀ᶠ i in l, ((n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)).real univ ≤ 1 :=
    ((h.tendsto_measureReal_univ fun t => sq_nonneg t).eventually (gt_mem_nhds hν1)).mono
      fun _ => le_of_lt
  have hlim {r : ℝ} := tendsto_thresholdLawHardInf hmass
    (.of_forall fun i => integrable_smul_sum_dirac _ _ _) hν1.le hν' h.max_sq
    (tendsto_const_nhds (x := r))
  have h1 : ((-B : ℝ) : EReal) < thresholdLawHardInf ν ρ' := by
    rw [← coe_toReal_thresholdLawHardInf hρ', EReal.coe_lt_coe_iff, hB]
    linarith only
  have h2 : (((thresholdLawHardInf ν ρ).toReal - ε / 2 : ℝ) : EReal) < thresholdLawHardInf ν ρ := by
    conv_rhs => rw [← coe_toReal_thresholdLawHardInf hρ]
    exact EReal.coe_lt_coe_iff.2 (sub_lt_self _ (half_pos hε))
  have h3 : thresholdLawHardInf ν ρ < (((thresholdLawHardInf ν ρ).toReal + ε / 2 : ℝ) : EReal) := by
    conv_lhs => rw [← coe_toReal_thresholdLawHardInf hρ]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ (half_pos hε))
  refine eventually_exponentiallyLikely_of_measureReal_le hK ?_
  filter_upwards [hcard, hlim.eventually (lt_mem_nhds h1), hlim.eventually (lt_mem_nhds h2),
    hlim.eventually (gt_mem_nhds h3)] with i ⟨hi, hMi⟩ hi1 hi2 hi3
  have e : (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k) =
      ((n i : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (τ i k) : Measure ℝ) := by
    rw [ENNReal.smul_def, ENNReal.coe_inv (Nat.cast_ne_zero.2 hi.ne'), ENNReal.coe_natCast]
  refine (measureReal_mono fun g hg => ?_).trans (hD (n i) (M i) (τ i) _ hMi (hL i) e)
  refine fun hgood => hg ?_
  obtain ⟨⟨q, hq, hqρ, hlow⟩, hup⟩ := hgood ρ ⟨le_rfl, le_rfl⟩ (by
    rw [sub_sub_cancel]
    exact fun q hq hqρ => EReal.coe_le_coe_iff.1 (hi1.le.trans (thresholdLawHardInf_le _ hq hqρ)))
  refine ⟨le_trans (Real.exp_le_exp.2 ?_) hlow, ?_⟩
  · have h4 := EReal.coe_lt_coe_iff.1 (hi2.trans_le (thresholdLawHardInf_le _ hq hqρ))
    exact mul_le_mul_of_nonneg_left (by linarith only [h4]) (Nat.cast_nonneg _)
  · obtain ⟨p, hp, hpρ, hlt⟩ := (thresholdLawHardInf_lt_iff hρ0).1 hi3
    refine (hup p hp hpρ).trans (Real.exp_le_exp.2 ?_)
    have h4 := EReal.coe_lt_coe_iff.1 hlt
    exact mul_le_mul_of_nonneg_left (by linarith only [h4]) (Nat.cast_nonneg _)

/-- **Truncation of the thresholds.** For every neighborhood of the limits below there are a level
`L > 0` and `s ∈ (0, 1)` such that the truncated law and a radius `r` close to `ρ` have a value
close to the one of `ν` and `ρ`, and the mean squared error of the truncation is less than `s²`. The
radius is a function of `s`. -/
private theorem exists_truncation (hν1 : ν.real univ < 1) (hν : Integrable (fun t => t ^ 2) ν)
    {r : ℝ → ℝ} (hr : ContinuousAt r 0) {p : ℝ → Prop} (hp : ∀ᶠ s in 𝓝 (0 : ℝ), p s) {b b' : EReal}
    (hb : b < thresholdLawHardInf ν (r 0)) (hb' : thresholdLawHardInf ν (r 0) < b') :
    ∃ L s : ℝ, 0 < L ∧ 0 < s ∧ s < 1 ∧ p s ∧
      ∫ t, (t - max (-L) (min L t)) ^ 2 ∂ν < s ^ 2 ∧
      b < thresholdLawHardInf (ν.map fun t => max (-L) (min L t)) (r s) ∧
      thresholdLawHardInf (ν.map fun t => max (-L) (min L t)) (r s) < b' := by
  set e : ℝ → ℝ := fun L => ∫ t, (t - max (-L) (min L t)) ^ 2 ∂ν
  have he0 (L : ℝ) : 0 ≤ e L := integral_nonneg fun t => sq_nonneg _
  have hs : Tendsto (fun L => √(e L + L⁻¹)) atTop (𝓝 0) := by
    simpa using ((tendsto_integral_sq_sub_truncation hν).add tendsto_inv_atTop_zero).sqrt
  have hφ (L : ℝ) : Measurable fun t : ℝ => max (-L) (min L t) := by fun_prop
  have hfin (L : ℝ) : IsFiniteMeasure (ν.map fun t => max (-L) (min L t)) := inferInstance
  have hlim := tendsto_thresholdLawHardInf (ρs := fun L => r √(e L + L⁻¹))
    (.of_forall fun L => (map_measureReal_apply (hφ L) MeasurableSet.univ).trans_le hν1.le) ?_
    hν1.le hν.max_zero_sq (tendstoWithGrowth_map_truncation hν).max_sq (hr.tendsto.comp hs)
  · obtain ⟨L, hL, h1, h2, h3, h4⟩ := ((eventually_gt_atTop 0).and
      ((hs.eventually (gt_mem_nhds one_pos)).and ((hs.eventually hp).and
        ((hlim.eventually (lt_mem_nhds hb)).and (hlim.eventually (gt_mem_nhds hb')))))).exists
    have hpos : 0 < e L + L⁻¹ := add_pos_of_nonneg_of_pos (he0 L) (inv_pos.2 hL)
    refine ⟨L, _, hL, Real.sqrt_pos.2 hpos, h1, h2, ?_, h3, h4⟩
    rw [Real.sq_sqrt hpos.le]
    exact lt_add_of_pos_right _ (inv_pos.2 hL)
  · filter_upwards [eventually_ge_atTop 0] with L hL
    rw [integrable_map_measure (by fun_prop) (hφ L).aemeasurable]
    refine hν.max_zero_sq.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (max_le ((neg_nonpos.2 hL).trans
      (le_max_right _ _)) ((min_le_right _ _).trans (le_max_left _ _))) (le_max_right _ _)) 2

omit [IsFiniteMeasure ν] in
/-- The bounds of the mean squares that the stability theorem needs, for the truncated thresholds.
-/
private theorem eventually_sum_sq_le (hn : Tendsto n l atTop)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) {L s : ℝ} (hL : 0 < L)
    (hs : ∫ t, (t - max (-L) (min L t)) ^ 2 ∂ν < s ^ 2) :
    ∀ᶠ i in l, ∑ k, τ i k ^ 2 ≤ (1 + ∫ t, t ^ 2 ∂ν) * n i ∧
      ∑ k, (τ i k - max (-L) (min L (τ i k))) ^ 2 ≤ s ^ 2 * n i := by
  have h1 := h.tendsto_integral (f := fun t => t ^ 2) (by fun_prop) (C := 1) fun t => by
    rw [abs_of_nonneg (sq_nonneg t)]
    linarith only
  have h2 := h.tendsto_integral (f := fun t => (t - max (-L) (min L t)) ^ 2) (by fun_prop) (C := 1)
    fun t => by
      rw [abs_of_nonneg (sq_nonneg _)]
      linarith only [sq_le_sq.2 (abs_sub_max_neg_min_left_le_abs hL.le t)]
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    h1.eventually (gt_mem_nhds (lt_one_add _)), h2.eventually (gt_mem_nhds hs)] with i hi hi1 hi2
  have hi' : (0 : ℝ) < n i := Nat.cast_pos.2 hi
  rw [integral_smul_sum_dirac, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_lt_iff₀ hi'] at hi1 hi2
  exact ⟨by linarith only [hi1], by linarith only [hi2]⟩

omit [IsFiniteMeasure ν] in
/-- The stability theorem for the thresholds as an exponentially likely event. -/
private theorem exists_eventually_rpow_mul_exp_le (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) {T : ℝ} (hT : 0 ≤ T) :
    ∃ R C : ℝ, ∀ (s : ℝ) (τ₁ τ₂ : ∀ i, Fin (M i) → ℝ), 0 < s → s ≤ 1 →
      (∀ᶠ i in l, ∑ k, τ₂ i k ^ 2 ≤ T * n i) →
      (∀ᶠ i in l, ∑ k, (τ₁ i k - τ₂ i k) ^ 2 ≤ s ^ 2 * n i) →
      ∀ᶠ z in exponentiallyLikely l n fun i => gaussianMatrix[M i, n i], ∀ r : ℝ,
        volume.real sol[(n z.1), z.2, (τ₂ z.1), r] ^ (1 - s) * Real.exp (-(s * C * n z.1)) ≤
          volume.real sol[(n z.1), z.2, (τ₁ z.1), ((1 - s) * r + s * R)] := by
  obtain ⟨R, C, K, -, -, hK, H⟩ := exists_measureReal_not_volume_ball_rpow_mul_exp_le
    (by linarith only [hν1] : (1 + ν.real univ) / 2 < 1) hT
  refine ⟨R, C, fun s τ₁ τ₂ hs hs1 h1 h2 => eventually_exponentiallyLikely_of_measureReal_le hK ?_⟩
  filter_upwards [eventually_card_le hn hν1 h, h1, h2] with i hi hi1 hi2
  exact H s (n i) (M i) (τ₁ i) (τ₂ i) hs hs1 hi.2
    ((Finset.sum_le_sum fun k _ => max_zero_sq_le _).trans hi1)
    ((Finset.sum_le_sum fun k _ => max_zero_sq_le _).trans hi2)

omit [IsFiniteMeasure ν] in
/-- The empirical measures of the truncated thresholds converge to the truncated law. -/
private theorem tendstoWithGrowth_truncation (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) {L : ℝ} (hL : 0 < L) :
    TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (max (-L) (min L (τ i k)))) l
      (ν.map fun t => max (-L) (min L t)) := by
  have h1 := h.map (w' := fun t => t ^ 2) (fun t => sq_nonneg t)
    (φ := fun t => max (-L) (min L t)) (by fun_prop) (K := 1)
    fun t => by linarith only [sq_le_sq.2 (TauCeti.abs_max_min_le_abs hL.le t)]
  refine h1.congr fun i => ?_
  exact map_smul_sum_dirac _ _ (by fun_prop)

omit [IsFiniteMeasure ν] in
/-- The truncated law has a mass less than one and a second moment. -/
private theorem truncation_mass_and_moment (hν1 : ν.real univ < 1)
    (hν : Integrable (fun t => t ^ 2) ν) {L : ℝ} (hL : 0 < L) :
    (ν.map fun t => max (-L) (min L t)).real univ < 1 ∧
      Integrable (fun t => t ^ 2) (ν.map fun t => max (-L) (min L t)) := by
  have hφ : Measurable fun t : ℝ => max (-L) (min L t) := by fun_prop
  refine ⟨(map_measureReal_apply hφ MeasurableSet.univ).trans_lt hν1, ?_⟩
  rw [integrable_map_measure (by fun_prop) hφ.aemeasurable]
  refine hν.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.2 (TauCeti.abs_max_min_le_abs hL.le t)

/-- **The lower bound of the volume.** -/
private theorem eventually_exp_le_volume (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1)
    (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) {c : ℝ}
    (hc : (c : EReal) < thresholdLawHardInf ν ρ) :
    ∀ᶠ z in exponentiallyLikely l n fun i => gaussianMatrix[M i, n i],
      Real.exp (n z.1 * (c + c₀)) ≤ volume.real sol[(n z.1), z.2, (τ z.1), ρ] := by
  obtain ⟨x, hcx, hx⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  rw [EReal.coe_lt_coe_iff] at hcx
  obtain ⟨R, C, H⟩ := exists_eventually_rpow_mul_exp_le hn hν1 h
    (by positivity : 0 ≤ 1 + ∫ t, t ^ 2 ∂ν)
  have hr : ContinuousAt (fun s : ℝ => (ρ - s * R) / (1 - s)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), c + c₀ < (1 - s) * (x + c₀) - s * C :=
    (Continuous.tendsto (by fun_prop) 0).eventually (lt_mem_nhds (by simpa using hcx))
  obtain ⟨L, s, hL, hs, hs1, hps, hint, hb, -⟩ := exists_truncation hν1 hν hr hp (b := x)
    (b' := ⊤) (by simpa using hx) (thresholdLawHardInf_lt_top _ _)
  have hne := (EReal.bot_lt_coe x |>.trans hb).ne'
  rw [← coe_toReal_thresholdLawHardInf hne, EReal.coe_lt_coe_iff] at hb
  have hsq := eventually_sum_sq_le hn h hL hint
  have hm := truncation_mass_and_moment hν1 hν hL
  filter_upwards [H s τ (fun i k => max (-L) (min L (τ i k))) hs hs1.le
      (hsq.mono fun i hi => (Finset.sum_le_sum fun k _ =>
        sq_le_sq.2 (TauCeti.abs_max_min_le_abs hL.le _)).trans hi.1)
      (hsq.mono fun i hi => hi.2),
    eventually_exp_le_volume_le_exp (fun i k => abs_max_neg_min_left_le hL.le (τ i k)) hn hm.1 hm.2
      (tendstoWithGrowth_truncation h hL) hne (sub_pos.2 hb)] with z hz1 hz2
  have h1 := hz1 ((ρ - s * R) / (1 - s))
  rw [mul_div_cancel₀ _ (sub_pos.2 hs1).ne', sub_add_cancel] at h1
  refine le_trans ?_ h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Real.exp_pos _).le hz2.1 (sub_pos.2 hs1).le) (Real.exp_pos _).le)
  rw [← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linear_combination (n z.1 : ℝ) * hps.le

/-- **The upper bound of the volume** if the limit is finite. -/
private theorem eventually_volume_le_exp_of_ne_bot (hn : Tendsto n l atTop)
    (hν1 : ν.real univ < 1) (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν)
    (hρ : thresholdLawHardInf ν ρ ≠ ⊥) {c : ℝ} (hc : thresholdLawHardInf ν ρ < c) :
    ∀ᶠ z in exponentiallyLikely l n fun i => gaussianMatrix[M i, n i],
      volume.real sol[(n z.1), z.2, (τ z.1), ρ] ≤ Real.exp (n z.1 * (c + c₀)) := by
  obtain ⟨x, hx, hxc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  rw [EReal.coe_lt_coe_iff] at hxc
  obtain ⟨R, C, H⟩ := exists_eventually_rpow_mul_exp_le hn hν1 h
    (by positivity : 0 ≤ 1 + ∫ t, t ^ 2 ∂ν)
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), x + c₀ + s * C - (1 - s) * (c + c₀) < 0 :=
    (Continuous.tendsto (by fun_prop) 0).eventually (gt_mem_nhds (by simpa using hxc))
  obtain ⟨L, s, hL, hs, hs1, hps, hint, hb', hb⟩ := exists_truncation hν1 hν
    (r := fun s => (1 - s) * ρ + s * R) (by fun_prop) hp (b := ⊥) (b' := x)
    (by simpa using bot_lt_iff_ne_bot.2 hρ) (by simpa using hx)
  rw [← coe_toReal_thresholdLawHardInf hb'.ne', EReal.coe_lt_coe_iff] at hb
  have hsq := eventually_sum_sq_le hn h hL hint
  have hm := truncation_mass_and_moment hν1 hν hL
  filter_upwards [H s (fun i k => max (-L) (min L (τ i k))) τ hs hs1.le
      (hsq.mono fun i hi => hi.1)
      (hsq.mono fun i hi => (Finset.sum_congr rfl fun k _ => sub_sq_comm _ _).trans_le hi.2),
    eventually_exp_le_volume_le_exp (fun i k => abs_max_neg_min_left_le hL.le (τ i k)) hn hm.1 hm.2
      (tendstoWithGrowth_truncation h hL) hb'.ne' (sub_pos.2 hb)] with z hz1 hz2
  have h1 := (hz1 ρ).trans hz2.2
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h1
  refine (Real.rpow_le_rpow_iff measureReal_nonneg (Real.exp_pos _).le (sub_pos.2 hs1)).1
    (h1.trans ?_)
  rw [← Real.exp_mul]
  refine Real.exp_le_exp.2 ?_
  linear_combination (n z.1 : ℝ) * hps.le

/-- **The upper bound of the volume.** If the limit is `-∞`, a larger radius has a finite value
below `c`. -/
private theorem eventually_volume_le_exp (hn : Tendsto n l atTop)
    (hν1 : ν.real univ < 1) (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν)
    {c : ℝ} (hc : thresholdLawHardInf ν ρ < c) :
    ∀ᶠ z in exponentiallyLikely l n fun i => gaussianMatrix[M i, n i],
      volume.real sol[(n z.1), z.2, (τ z.1), ρ] ≤ Real.exp (n z.1 * (c + c₀)) := by
  by_cases hρ : thresholdLawHardInf ν ρ = ⊥
  · have hν' := hν.max_zero_sq
    obtain ⟨b, hb⟩ := ((tendsto_thresholdLawHardInf_atTop (hν1.trans one_lt_two) hν').eventually
      (lt_mem_nhds (EReal.coe_lt_top (c - 1)))).exists
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge
      (continuous_thresholdLawHardInf hν1.le hν') (c := ((c - 1 : ℝ) : EReal))
      ⟨ρ, hρ ▸ bot_le⟩ ⟨b, hb.le⟩
    have hρr : ρ ≤ r := le_of_not_gt fun hlt => (EReal.coe_ne_bot (c - 1)) (le_bot_iff.1
      (hr ▸ hρ ▸ monotone_thresholdLawHardInf hν1.le hν' hlt.le))
    filter_upwards [eventually_volume_le_exp_of_ne_bot hn hν1 hν h (hr ▸ EReal.coe_ne_bot _)
      (hr ▸ EReal.coe_lt_coe_iff.2 (sub_one_lt c))] with z hz
    have hsub : sol[(n z.1), z.2, (τ z.1), ρ] ⊆ sol[(n z.1), z.2, (τ z.1), r] := fun σ hσ =>
      ⟨hσ.1, hσ.2.trans (mul_le_mul_of_nonneg_right hρr (Nat.cast_nonneg _))⟩
    exact (measureReal_mono hsub (volume_sol_ne_top _ _ _ _ _)).trans hz
  · exact eventually_volume_le_exp_of_ne_bot hn hν1 hν h hρ hc

/-- **The exponential rate of the volume of the solutions of hard constraints.** Let the sizes `n`
tend to infinity along `l`, and let the measures `n⁻¹ ∑ k, δ_{τ k}` converge with quadratic growth
to a measure `ν` of mass less than one with a second moment. Then the normalized logarithm of the
volume of the solutions in the ball of squared radius `ρ n` converges to
`thresholdLawHardInf ν ρ + log (2 π e) / 2`, outside events of exponentially small probability. The
limit can be `-∞`. -/
theorem tendsto_log_volume_hardConstraint_ball (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1)
    (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) (ρ : ℝ) :
    Tendsto (fun z : Σ i, Fin (M i) → Fin (n i) → ℝ =>
        ENNReal.log (volume {σ : EuclideanSpace ℝ (Fin (n z.1)) |
          (∀ k, τ z.1 k ≤ (√(n z.1 : ℝ))⁻¹ * ∑ i, z.2 k i * σ i) ∧ ‖σ‖ ^ 2 ≤ ρ * (n z.1 : ℝ)}) /
          (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) =>
        Measure.pi fun _ : Fin (n i) => gaussianReal 0 1)
      (𝓝 (thresholdLawHardInf ν ρ + (Real.log (2 * Real.pi * Real.exp 1) / 2 : ℝ))) := by
  refine (ENNReal.tendsto_log_div_natCast_iff (hn.comp tendsto_fst_exponentiallyLikely)).2
    ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [eventually_exp_le_volume hn hν1 hν h (EReal.coe_lt_add_coe_iff.1 hc)] with z hz
    rw [sub_add_cancel] at hz
    exact (ENNReal.ofReal_le_iff_le_toReal (volume_sol_ne_top _ _ _ _ _)).2 hz
  · filter_upwards [eventually_volume_le_exp hn hν1 hν h (EReal.add_coe_lt_coe_iff.1 hc)] with z hz
    rw [sub_add_cancel] at hz
    exact (ENNReal.le_ofReal_iff_toReal_le (volume_sol_ne_top _ _ _ _ _) (Real.exp_pos _).le).2 hz

/-! ### General finite-dimensional spaces -/

/-- The volume of the solutions in a space of dimension `n`, in the coordinates of an orthonormal
basis and after the scaling by `√n`. -/
private theorem ofReal_sqrt_pow_mul_volume_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {n M : ℕ}
    (hn : 0 < n) (b : OrthonormalBasis (Fin n) ℝ F) (G : Fin M → F) (τ : Fin M → ℝ) (ρ : ℝ) :
    ENNReal.ofReal (√(n : ℝ) ^ n) *
        volume {y : F | (∀ k, τ k ≤ inner ℝ (G k) y) ∧ ‖y‖ ^ 2 ≤ ρ} =
      volume sol[n, (fun k i => b.repr (G k) i), τ, ρ] := by
  have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have e : {y : F | (∀ k, τ k ≤ inner ℝ (G k) y) ∧ ‖y‖ ^ 2 ≤ ρ} =
      b.repr ⁻¹' ((fun σ => √(n : ℝ) • σ) ⁻¹' sol[n, (fun k i => b.repr (G k) i), τ, ρ]) := by
    ext y
    have h1 (k : Fin M) : (√(n : ℝ))⁻¹ * ∑ i, b.repr (G k) i * (√(n : ℝ) • b.repr y) i =
        inner ℝ (G k) y := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      field_simp
    simp only [mem_preimage, mem_ofPred_eq, h1, norm_smul, b.repr.norm_map, mul_pow,
      Real.norm_of_nonneg hn'.le, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm (n : ℝ),
      mul_le_mul_iff_left₀ (Nat.cast_pos.2 hn : (0 : ℝ) < n)]
  have h2 (x : ENNReal) :
      ENNReal.ofReal (√(n : ℝ) ^ n) * (ENNReal.ofReal |((√(n : ℝ)) ^ n)⁻¹| * x) = x := by
    have h3 : ENNReal.ofReal (√(n : ℝ) ^ n) * ENNReal.ofReal |((√(n : ℝ)) ^ n)⁻¹| = 1 := by
      rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
    rw [← mul_assoc, h3, one_mul]
  calc _ = ENNReal.ofReal (√(n : ℝ) ^ n) *
        volume ((fun σ => √(n : ℝ) • σ) ⁻¹' sol[n, (fun k i => b.repr (G k) i), τ, ρ]) := by
        rw [e]
        exact congrArg _ (b.measurePreserving_measurableEquiv.measure_preimage_equiv _)
    _ = _ := by
        rw [Measure.addHaar_preimage_smul _ hn'.ne', finrank_euclideanSpace_fin, h2]

/-- **The exponential rate of the volume of the solutions of hard constraints in general spaces.**
The space `F i` has the dimension `n i`, the vectors `G k` are independent standard Gaussian vectors
in `F i`, and the radius is not scaled. The factor `√n ^ n` corresponds to the scaling. -/
theorem tendsto_log_volume_hardConstraint_ball_of_finrank_eq {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (hF : ∀ i, Module.finrank ℝ (F i) = n i) (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1)
    (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) (ρ : ℝ) :
    Tendsto (fun z : Σ i, Fin (M i) → F i =>
        ENNReal.log (ENNReal.ofReal (√(n z.1 : ℝ) ^ n z.1) *
          volume {y : F z.1 | (∀ k, τ z.1 k ≤ inner ℝ (z.2 k) y) ∧ ‖y‖ ^ 2 ≤ ρ}) / (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i))
      (𝓝 (thresholdLawHardInf ν ρ + (Real.log (2 * Real.pi * Real.exp 1) / 2 : ℝ))) := by
  have b (i : ι) : OrthonormalBasis (Fin (n i)) ℝ (F i) :=
    (stdOrthonormalBasis ℝ (F i)).reindex (finCongr (hF i))
  have hrow (i : ι) : Measurable fun v : F i => ((b i).repr v).ofLp :=
    (WithLp.measurable_ofLp _ _).comp (b i).repr.continuous.measurable
  have hrows (i : ι) : Measurable fun (G : Fin (M i) → F i) k => ((b i).repr (G k)).ofLp :=
    measurable_pi_iff.2 fun k => (hrow i).comp (measurable_pi_apply k)
  have hlaw (i : ι) : (Measure.pi fun _ : Fin (M i) => stdGaussian (F i)).map
      (fun G k => ((b i).repr (G k)).ofLp) = gaussianMatrix[M i, n i] := by
    rw [Measure.pi_map_pi (f := fun _ v => ((b i).repr v).ofLp) fun _ => (hrow i).aemeasurable]
    refine congrArg Measure.pi (funext fun _ => ?_)
    rw [← measurePreserving_ofLp_stdGaussian.map_eq, ← stdGaussian_map (b i).repr,
      Measure.map_map (WithLp.measurable_ofLp _ _) (b i).repr.continuous.measurable]
    rfl
  have h1 := tendsto_map_exponentiallyLikely (l := l) (n := n)
    (P := fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i))
    (φ := fun i G k => ((b i).repr (G k)).ofLp) fun i => (hrows i).aemeasurable
  simp only [hlaw] at h1
  refine ((tendsto_log_volume_hardConstraint_ball hn hν1 hν h ρ).comp h1).congr' ?_
  filter_upwards [(hn.comp tendsto_fst_exponentiallyLikely).eventually (eventually_gt_atTop 0)]
    with z hz
  exact congrArg (fun v => ENNReal.log v / (n z.1 : EReal))
    (ofReal_sqrt_pow_mul_volume_eq hz (b z.1) z.2 (τ z.1) ρ).symm

end SpinGlasses
