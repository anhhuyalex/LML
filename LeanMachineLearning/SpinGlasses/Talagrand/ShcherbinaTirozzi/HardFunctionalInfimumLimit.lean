/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.PointwiseUniform
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.PositivePartSquare
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalConvexity
import Mathlib.Analysis.Real.Pi.Bounds

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.GrowthConvergence
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Continuity of the infimum of the functional of hard constraints in the law of the thresholds

The infimum `thresholdLawHardInf ν ρ` over the overlap is continuous in the law `ν` of the
thresholds and in the radius `ρ`, for loads less than two. The values are extended real numbers, and
the limit can be `-∞`. The laws converge in the sense of `TendstoWithGrowth` with the weight `t₊²`:
the integrals of all continuous functions `f` with `|f t| ≤ C (1 + t₊²)` converge. This follows from
convergence in the Wasserstein distance of order two, but the masses may be different here.

For a finite limit the proof uses that the functional is convex in `1 / (ρ - q)`. Pointwise
convergence of convex functions is uniform on compact intervals, and overlaps `q` near `ρ` are
excluded by a lower bound for the functional.

## Main results

* `SpinGlasses.tendsto_thresholdLawHardInf`: continuity in the law and in the radius.
* `SpinGlasses.continuous_thresholdLawHardInf`: continuity in the radius.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

open scoped ConstraintOverlaps

local notation "γ" => gaussianReal 0 1

local notation "excess[" ν ", " ρ "]" => ∫ t, ∫ z, max (t + √ρ * z) 0 ^ 2 ∂gaussianReal 0 1 ∂ν

/-- The mean logarithm of the Gaussian tail has at most quadratic growth in the threshold,
uniformly for bounded `q` and for `v` bounded away from zero. -/
theorem exists_forall_abs_integral_log_gaussianTail_le (Q : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ C : ℝ, ∀ t q v : ℝ, 0 ≤ q → q ≤ Q → v₀ ≤ v →
      |rowHard[t, q, v]| ≤ C * (1 + max t 0 ^ 2) := by
  obtain ⟨B, hB'⟩ : ∃ B, B = (1 + (1 : ℝ)⁻¹) / 2 + Real.log (2 * Real.pi) / 2 := ⟨_, rfl⟩
  have hB : 0 ≤ B := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
    rw [hB']
    positivity
  refine ⟨|Q| / v₀ + 2 / v₀ + B, fun t q v hq hqQ hv => ?_⟩
  have hv' := hv₀.trans_le hv
  have h1 := neg_le_integral_log_gaussianTail one_pos t hq hv'
  rw [← hB'] at h1
  rw [abs_of_nonpos (integral_log_gaussianTail_nonpos t q v)]
  have h2 : (1 + 1) ^ 2 * q / (4 * v) ≤ |Q| / v₀ := by
    rw [show (1 + 1) ^ 2 * q / (4 * v) = q / v by field_simp; ring]
    exact div_le_div₀ (abs_nonneg Q) (hqQ.trans (le_abs_self Q)) hv₀ hv
  have h3 : (1 + 1) ^ 2 / (2 * 1 * v) * max t 0 ^ 2 ≤ 2 / v₀ * max t 0 ^ 2 := by
    rw [show (1 + 1) ^ 2 / (2 * 1 * v) = 2 / v by field_simp; ring]
    gcongr
  have h4 : 0 ≤ (|Q| / v₀ + B) * max t 0 ^ 2 := by positivity
  have h5 : 0 ≤ 2 / v₀ := by positivity
  linarith only [h1, h2, h3, h4, h5]

/-- For a fixed law of thresholds the functional is continuous on a line of constant radius, away
from the end `q = ρ`. The variable is `w = 1 / (ρ - q)`. -/
theorem continuousOn_thresholdLawHardFunctional_line {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : Integrable (fun t => max t 0 ^ 2) ν) {ρ v₀ : ℝ} (hρ : 0 < ρ) (hv₀ : 0 < v₀) :
    ContinuousOn (fun w => thresholdLawHardFunctional ν 0 0 (ρ - w⁻¹) ρ) (Icc ρ⁻¹ v₀⁻¹) := by
  have hpos {w : ℝ} (hw : w ∈ Icc ρ⁻¹ v₀⁻¹) : 0 < w := (inv_pos.2 hρ).trans_le hw.1
  have hinv : ContinuousOn (fun w : ℝ => w⁻¹) (Icc ρ⁻¹ v₀⁻¹) :=
    continuousOn_inv₀.mono fun w hw => (hpos hw).ne'
  have hq : ContinuousOn (fun w : ℝ => ρ - w⁻¹) (Icc ρ⁻¹ v₀⁻¹) := continuousOn_const.sub hinv
  have hlt {w : ℝ} (hw : w ∈ Icc ρ⁻¹ v₀⁻¹) : ρ - w⁻¹ < ρ := sub_lt_self _ (inv_pos.2 (hpos hw))
  have hq0 {w : ℝ} (hw : w ∈ Icc ρ⁻¹ v₀⁻¹) : 0 ≤ ρ - w⁻¹ :=
    sub_nonneg.2 (inv_le_of_inv_le₀ hρ hw.1)
  obtain ⟨C, hC⟩ := exists_forall_abs_integral_log_gaussianTail_le ρ hv₀
  have h1 : ContinuousOn (fun w => ∫ t, rowHard[t, (ρ - w⁻¹), (ρ - (ρ - w⁻¹))] ∂ν)
      (Icc ρ⁻¹ v₀⁻¹) := by
    refine continuousOn_of_dominated (bound := fun t => C * (1 + max t 0 ^ 2))
      (fun w hw => (integrable_integral_log_gaussianTail hν (hq0 hw)
        (sub_pos.2 (hlt hw))).aestronglyMeasurable)
      (fun w hw => ae_of_all _ fun t => ?_) (((integrable_const 1).add hν).const_mul C)
      (ae_of_all _ fun t => ContinuousOn.integral_log_gaussianTail_overlap continuousOn_const hq
        continuousOn_const fun w hw => hlt hw)
    rw [Real.norm_eq_abs]
    refine hC t _ _ (hq0 hw) (hlt hw).le ?_
    rw [sub_sub_cancel]
    exact le_inv_of_le_inv₀ (hpos hw) hw.2
  have hne : ∀ w ∈ Icc ρ⁻¹ v₀⁻¹, ρ - (ρ - w⁻¹) ≠ 0 := fun w hw => (sub_pos.2 (hlt hw)).ne'
  have hs : ContinuousOn (fun w : ℝ => ρ - (ρ - w⁻¹)) (Icc ρ⁻¹ v₀⁻¹) := continuousOn_const.sub hq
  simp only [thresholdLawHardFunctional_def]
  exact (((h1.add (hq.div (hs.const_mul 2) fun w hw => mul_ne_zero two_ne_zero (hne w hw))).add
    ((hs.log hne).div_const 2)).sub continuousOn_const).add ((hs.const_mul _).div_const 2)

/-! ### Convergence of the laws of the thresholds -/

variable {ι : Type*} {l : Filter ι} {νs : ι → Measure ℝ} [∀ i, IsFiniteMeasure (νs i)]
  {ν : Measure ℝ} {ρs : ι → ℝ} {ρ : ℝ}

/-- The mean squared excess is continuous in the law of the thresholds and in the radius. -/
theorem tendsto_integral_integral_max_sq (h1 : ∀ᶠ i in l, (νs i).real univ < 2)
    (h2 : ∀ᶠ i in l, Integrable (fun t => max t 0 ^ 2) (νs i))
    (h : TendstoWithGrowth (fun t => max t 0 ^ 2) νs l ν)
    (hρ : Tendsto ρs l (𝓝 ρ)) :
    Tendsto (fun i => excess[νs i, ρs i]) l (𝓝 excess[ν, ρ]) := by
  have hfix : Tendsto (fun i => excess[νs i, ρ]) l (𝓝 excess[ν, ρ]) := by
    refine h.tendsto_integral (f := fun t => ∫ z, max (t + √ρ * z) 0 ^ 2 ∂γ)
      (continuous_integral_max_add_mul_sq.comp (Continuous.prodMk_left √ρ))
      (C := 1 + max ρ 0) fun t => ?_
    rw [abs_of_nonneg (integral_nonneg fun z => sq_nonneg _)]
    have h3 := integral_max_add_sqrt_mul_sq_le t ρ
    have h4 : 0 ≤ max ρ 0 * max t 0 ^ 2 := by positivity
    linarith only [h3, h4]
  refine hfix.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hρ).const_mul 2))
  filter_upwards [h1, h2] with i hi hi'
  rw [dist_comm]
  refine ((lipschitzWith_integral_integral_max_sq hi').dist_le_mul _ _).trans ?_
  rw [Real.coe_toNNReal _ measureReal_nonneg]
  exact mul_le_mul_of_nonneg_right hi.le dist_nonneg

omit [∀ i, IsFiniteMeasure (νs i)] in
/-- At a fixed overlap and a fixed radius the functional is continuous in the law. -/
theorem tendsto_thresholdLawHardFunctional
    (h : TendstoWithGrowth (fun t => max t 0 ^ 2) νs l ν)
    (κ b : ℝ) {q : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    Tendsto (fun i => thresholdLawHardFunctional (νs i) κ b q ρ) l
      (𝓝 (thresholdLawHardFunctional ν κ b q ρ)) := by
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  obtain ⟨C, hC⟩ := exists_forall_abs_integral_log_gaussianTail_le q hv
  have h1 := h.tendsto_integral (continuous_integral_log_gaussianTail q hv)
    fun t => hC t q _ hq le_rfl le_rfl
  simp only [thresholdLawHardFunctional_def]
  exact (((h1.add_const _).add_const _).sub_const _).add_const _

/-- For overlaps near the radius the functional is large, uniformly in the law. -/
theorem exists_forall_le_thresholdLawHardFunctional_of_sub_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℝ) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (q ρ : ℝ), ν.real univ < 2 →
      Integrable (fun t => max t 0 ^ 2) ν → r ≤ ρ - (1 + s) * excess[ν, ρ] → 0 ≤ q → q < ρ →
      ρ - q ≤ v₀ → b ≤ thresholdLawHardFunctional ν 0 0 q ρ := by
  obtain ⟨C, hC'⟩ : ∃ C, C = (1 + s⁻¹) / 2 + Real.log (2 * Real.pi) / 2 := ⟨_, rfl⟩
  have hC : 0 ≤ C := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
    rw [hC']
    positivity
  set B := max 1 (b + 2 * C - Real.log (r / 2) / 2)
  have hB : 0 < B := one_pos.trans_le (le_max_left _ _)
  refine ⟨r / (4 * B), by positivity, fun ν _ q ρ hν1 hν hrs hq hqρ hle => ?_⟩
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  refine le_trans ?_ (le_thresholdLawHardFunctional hν hs hq hqρ)
  rw [← hC']
  have h1 := half_add_log_le_div_add_log (A := r / 4) (by positivity) hv
  have h2 : B ≤ r / 4 / (ρ - q) := by
    rw [le_div_iff₀ hv]
    rw [le_div_iff₀ (by positivity)] at hle
    linarith only [hle]
  have h3 : r / 4 / (ρ - q) + r / 4 / (ρ - q) ≤
      (ρ - (1 + s) * excess[ν, ρ]) / (2 * (ρ - q)) := by
    rw [show r / 4 / (ρ - q) + r / 4 / (ρ - q) = r / (2 * (ρ - q)) by field_simp; ring]
    gcongr
  have h4 := mul_le_mul_of_nonneg_right hν1.le hC
  have h5 := le_max_right 1 (b + 2 * C - Real.log (r / 2) / 2)
  rw [show 2 * (r / 4) = r / 2 by ring] at h1
  linarith only [h1, h2, h3, h4, h5]

/-- **Lower semicontinuity at a fixed radius**, if the limit is finite. -/
theorem eventually_lt_thresholdLawHardInf [IsFiniteMeasure ν]
    (h1 : ∀ᶠ i in l, (νs i).real univ < 2)
    (h2 : ∀ᶠ i in l, Integrable (fun t => max t 0 ^ 2) (νs i))
    (hν : Integrable (fun t => max t 0 ^ 2) ν)
    (h : TendstoWithGrowth (fun t => max t 0 ^ 2) νs l ν)
    {b : EReal} (hb : b < thresholdLawHardInf ν ρ) :
    ∀ᶠ i in l, b < thresholdLawHardInf (νs i) ρ := by
  obtain ⟨b₁, hb₁, hb₁'⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  obtain ⟨b₂, hb₂, hb₂'⟩ := EReal.lt_iff_exists_real_btwn.1 hb₁'
  have hne : thresholdLawHardInf ν ρ ≠ ⊥ := (bot_le.trans_lt hb).ne'
  have hρ : 0 < ρ := not_le.1 fun h0 => hne (thresholdLawHardInf_of_nonpos ν h0)
  have hb₁₂ : b₁ < b₂ := EReal.coe_lt_coe_iff.1 hb₂
  obtain ⟨s, hs, hrs⟩ := exists_pos_sub_mul_pos_of_ne_bot hν hne
  obtain ⟨v₀, hv₀, H⟩ := exists_forall_le_thresholdLawHardFunctional_of_sub_le hs (half_pos hrs) b₁
  have hr := (tendsto_const_nhds (x := ρ)).sub
    ((tendsto_integral_integral_max_sq h1 h2 h (tendsto_const_nhds (x := ρ))).const_mul (1 + s))
  -- away from the radius the convergence is uniform
  have hU : TendstoUniformlyOn
      (fun i w => thresholdLawHardFunctional (νs i) 0 0 (ρ - w⁻¹) ρ + (1 - 2) / 2 * Real.log w)
      (fun w => thresholdLawHardFunctional ν 0 0 (ρ - w⁻¹) ρ + (1 - 2) / 2 * Real.log w) l
      (Icc ρ⁻¹ v₀⁻¹) := by
    refine ConvexOn.tendstoUniformlyOn_Icc ?_
      ((continuousOn_thresholdLawHardFunctional_line hν hρ hv₀).add (continuousOn_const.mul
        (Real.continuousOn_log.mono fun w hw => ((inv_pos.2 hρ).trans_le hw.1).ne')))
      fun w hw => ?_
    · filter_upwards [h1, h2] with i hi hi'
      exact (convexOn_thresholdLawHardFunctional_line hi.le hi' 0 0 hρ).subset
        Icc_subset_Ici_self (convex_Icc _ _)
    · have hw0 : 0 < w := (inv_pos.2 hρ).trans_le hw.1
      exact (tendsto_thresholdLawHardFunctional h 0 0 (sub_nonneg.2 (inv_le_of_inv_le₀ hρ hw.1))
        (sub_lt_self _ (inv_pos.2 hw0))).add_const _
  filter_upwards [h1, h2, hr.eventually (lt_mem_nhds (half_lt_self hrs)),
    Metric.tendstoUniformlyOn_iff.1 hU _ (sub_pos.2 hb₁₂)] with i hi hi' hri hUi
  refine hb₁.trans_le ((le_thresholdLawHardInf_iff hρ).2 fun q hq hqρ => EReal.coe_le_coe_iff.2 ?_)
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  rcases le_total (ρ - q) v₀ with hle | hle
  · exact H (νs i) q ρ hi hi' hri.le hq hqρ hle
  · have h3 := hUi (ρ - q)⁻¹ ⟨inv_anti₀ hv (sub_le_self _ hq), inv_anti₀ hv₀ hle⟩
    rw [inv_inv, sub_sub_cancel, Real.dist_eq, abs_lt] at h3
    have h4 := EReal.coe_lt_coe_iff.1 (hb₂'.trans_le (thresholdLawHardInf_le ν hq hqρ))
    linarith only [h3.2, h4]

/-- **The infimum over the overlap is continuous in the law of the thresholds and in the radius**,
with values in the extended real numbers, for loads less than two. -/
theorem tendsto_thresholdLawHardInf [IsFiniteMeasure ν]
    (h1 : ∀ᶠ i in l, (νs i).real univ < 2)
    (h2 : ∀ᶠ i in l, Integrable (fun t => max t 0 ^ 2) (νs i)) (hν2 : ν.real univ < 2)
    (hν : Integrable (fun t => max t 0 ^ 2) ν)
    (h : TendstoWithGrowth (fun t => max t 0 ^ 2) νs l ν)
    (hρ : Tendsto ρs l (𝓝 ρ)) :
    Tendsto (fun i => thresholdLawHardInf (νs i) (ρs i)) l (𝓝 (thresholdLawHardInf ν ρ)) := by
  by_cases hbot : thresholdLawHardInf ν ρ = ⊥
  · have hle : ρ - excess[ν, ρ] ≤ 0 := by
      have := mt (thresholdLawHardInf_ne_bot_iff hν).2 (not_not.2 hbot)
      exact sub_nonpos.2 (not_lt.1 this)
    rw [hbot]
    refine EReal.tendsto_nhds_bot_iff_real.2 fun b => ?_
    have hr := hρ.sub (tendsto_integral_integral_max_sq h1 h2 h hρ)
    filter_upwards [h1, h2, hr.eventually
      (gt_mem_nhds (hle.trans_lt (Real.exp_pos (2 * (b - 1) - 2))))] with i hi hi' hri
    refine (thresholdLawHardInf_le_log_add hi' (Real.exp_pos _) hri.le).trans_lt
      (EReal.coe_lt_coe_iff.2 ?_)
    rw [Real.log_exp]
    linarith only [hi]
  have hcont := continuousAt_thresholdLawHardInf_of_ne_bot hν2 hν hbot
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨ρ', hb', hρ'⟩ := ((hcont.eventually (lt_mem_nhds hb)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Iio ρ))).exists
    filter_upwards [h1, h2, eventually_lt_thresholdLawHardInf h1 h2 hν h hb',
      hρ.eventually (lt_mem_nhds hρ')] with i hi hi' hbi hρi
    exact hbi.trans_le (monotone_thresholdLawHardInf hi hi' hρi.le)
  · obtain ⟨ρ', hb', hρ'⟩ := ((hcont.eventually (gt_mem_nhds hb)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi ρ))).exists
    have hρ0 : 0 < ρ' := (not_le.1 fun h0 =>
      hbot (thresholdLawHardInf_of_nonpos ν h0)).trans hρ'
    obtain ⟨q, hq, hqρ, hqb⟩ := (thresholdLawHardInf_lt_iff hρ0).1 hb'
    have h3 := (continuous_coe_real_ereal.tendsto _).comp
      (tendsto_thresholdLawHardFunctional h 0 0 hq hqρ)
    filter_upwards [h1, h2, h3.eventually (gt_mem_nhds hqb),
      hρ.eventually (gt_mem_nhds hρ')] with i hi hi' hbi hρi
    exact ((monotone_thresholdLawHardInf hi hi' hρi.le).trans
      (thresholdLawHardInf_le _ hq hqρ)).trans_lt hbi

/-- The infimum over the overlap is a continuous function of the radius on the whole line. -/
theorem continuous_thresholdLawHardInf [IsFiniteMeasure ν] (hν2 : ν.real univ < 2)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) : Continuous (thresholdLawHardInf ν) :=
  continuous_iff_continuousAt.2 fun _ => tendsto_thresholdLawHardInf (νs := fun _ => ν)
    (Eventually.of_forall fun _ => hν2) (Eventually.of_forall fun _ => hν) hν2 hν
    (tendstoWithGrowth_const _ _ _) tendsto_id

end SpinGlasses
