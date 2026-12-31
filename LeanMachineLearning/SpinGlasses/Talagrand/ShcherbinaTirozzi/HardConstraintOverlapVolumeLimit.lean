/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogConcaveIntegralRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.HalfspaceVolumeLogConcave
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.VolumeInBalls
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimumLimit
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Instances.EReal.Affine

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintVolumeLimit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.LogConcave
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.GrowthConvergence
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialGrowthRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth

/-!
# The volume of the solutions of hard constraints with an overlap in an interval

The constraints for a point `(x, y)` of `ℝ × F` are `x S_k + ⟪G_k, y⟫ ≥ κ` for all `k`, where `S_k`
are real numbers and `G_k` are independent standard Gaussian vectors in `F`. The points with
`x ∈ J` and `x² + ‖y‖² ≤ t²` have the volume `∫_J W(x) dx`, where `W(x)` is the volume of the set of
the `y ∈ F` with `⟪G_k, y⟫ ≥ κ - x S_k` for all `k` and `‖y‖² ≤ t² - x²`.

Let the dimension `n` of `F` tend to infinity, and let `n⁻¹ ∑ k, δ_{S_k}` converge with quadratic
growth to a measure `μ` of mass less than one. Then the exponential rate of this volume is the
supremum over `x ∈ J` of the rate at the overlap `x`, which is `thresholdLawHardInf` for the law of
`κ - x S` under `μ` and the squared radius `t² - x²`.

`W` is log-concave, so convergence at every fixed `x` is sufficient. If the rate is `-∞` at every
overlap, the radius is increased until the supremum is a real number, which can be as small as one
likes.

## Main results

* `SpinGlasses.continuous_thresholdLawHardInf_overlap`: the rate is continuous in the threshold, the
  overlap and the radius.
* `SpinGlasses.tendsto_log_lintegral_volume_hardConstraint`: the limit.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SpinGlasses

/-- The rate at the overlap `x`, for the threshold `κ` and the radius `t`. -/
local notation "rate[" μ ", " κ ", " x ", " t "]" =>
  thresholdLawHardInf (Measure.map (fun s : ℝ => κ - x * s) μ) (t ^ 2 - x ^ 2)

/-- The constant `log (2 π e) / 2`. -/
local notation "c₀" => (Real.log (2 * Real.pi * Real.exp 1) / 2 : ℝ)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-! ### The rate as a function of the threshold, the overlap and the radius -/

/-- The growth of an affine map. -/
private theorem one_add_sub_mul_sq_le {κ x A B : ℝ} (hκ : |κ| ≤ A) (hx : |x| ≤ B) (s : ℝ) :
    1 + (κ - x * s) ^ 2 ≤ (1 + 2 * A ^ 2 + 2 * B ^ 2) * (1 + s ^ 2) := by
  have h1 : κ ^ 2 ≤ A ^ 2 := sq_le_sq' (neg_le_of_abs_le hκ) (le_of_abs_le hκ)
  have h2 : x ^ 2 ≤ B ^ 2 := sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
  have h4 : 0 ≤ A ^ 2 * s ^ 2 := by positivity
  nlinarith only [sq_nonneg (κ + x * s), h1, h3, h4, sq_nonneg B, sq_nonneg s]

/-- The law of the thresholds `κ - x s` has a second moment. -/
theorem integrable_sq_map_sub_mul (hμ : Integrable (fun s => s ^ 2) μ) (κ x : ℝ) :
    Integrable (fun t => t ^ 2) (μ.map fun s => κ - x * s) := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (((integrable_const (1 : ℝ)).add hμ).const_mul (1 + 2 * |κ| ^ 2 + 2 * |x| ^ 2)).mono'
    (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_left zero_le_one).trans (one_add_sub_mul_sq_le le_rfl le_rfl s)

omit [IsFiniteMeasure μ] in
/-- The law of the thresholds `κ - x s` has the mass of `μ`. -/
theorem measureReal_univ_map_sub_mul (κ x : ℝ) :
    (μ.map fun s => κ - x * s).real univ = μ.real univ :=
  map_measureReal_apply (by fun_prop) MeasurableSet.univ

/-- **The rate is continuous in the threshold, the overlap and the radius together**, with values in
`[-∞, ∞)`. -/
theorem continuous_thresholdLawHardInf_overlap (hμ1 : μ.real univ ≤ 1)
    (hμ : Integrable (fun s => s ^ 2) μ) :
    Continuous fun p : ℝ × ℝ × ℝ =>
      thresholdLawHardInf (μ.map fun s => p.1 - p.2.1 * s) (p.2.2 ^ 2 - p.2.1 ^ 2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine tendsto_thresholdLawHardInf
    (.of_forall fun q => (measureReal_univ_map_sub_mul _ _).trans_le hμ1)
    (.of_forall fun q => (integrable_sq_map_sub_mul hμ _ _).max_zero_sq)
    ((measureReal_univ_map_sub_mul _ _).trans_le hμ1)
    (integrable_sq_map_sub_mul hμ _ _).max_zero_sq (TendstoWithGrowth.max_sq ?_)
    (Continuous.tendsto (by fun_prop) p)
  refine tendstoWithGrowth_map (K := 1 + 2 * (|p.1| + 1) ^ 2 + 2 * (|p.2.1| + 1) ^ 2) hμ
    (fun t => sq_nonneg t) (fun q => by fun_prop) (by fun_prop) ?_
    (.of_forall fun s =>
      Continuous.tendsto (f := fun q : ℝ × ℝ × ℝ => q.1 - q.2.1 * s) (by fun_prop) p)
  have h1 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, |q.1| < |p.1| + 1 :=
    (Continuous.tendsto (f := fun q : ℝ × ℝ × ℝ => |q.1|) (by fun_prop) p).eventually
      (gt_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, |q.2.1| < |p.2.1| + 1 :=
    (Continuous.tendsto (f := fun q : ℝ × ℝ × ℝ => |q.2.1|) (by fun_prop) p).eventually
      (gt_mem_nhds (lt_add_one _))
  filter_upwards [h1, h2] with q hq1 hq2
  refine .of_forall fun s => ?_
  exact one_add_sub_mul_sq_le hq1.le hq2.le s

/-- The rate is `-∞` if the overlap is not smaller than the radius. -/
theorem thresholdLawHardInf_overlap_of_abs_le (μ : Measure ℝ) (κ : ℝ) {x t : ℝ} (h : |t| ≤ |x|) :
    thresholdLawHardInf (μ.map fun s => κ - x * s) (t ^ 2 - x ^ 2) = ⊥ :=
  thresholdLawHardInf_of_nonpos _ (sub_nonpos.2 (sq_le_sq.2 h))

/-! ### The volume -/

variable {ι : Type*} {l : Filter ι} {n M : ι → ℕ} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)]
  [∀ i, BorelSpace (F i)] {S : ∀ i, Fin (M i) → ℝ}

/-- The scaled volume of the solutions with the overlap `x`. -/
local macro "slice[" n:term ", " F:term ", " G:term ", " S:term ", " κ:term ", " x:term ", " t:term
    "]" : term =>
  `(ENNReal.ofReal (√($n : ℝ) ^ $n) *
    volume {y : $F | (∀ k, $κ - $x * $S k ≤ inner ℝ ($G k) y) ∧ ‖y‖ ^ 2 ≤ $t ^ 2 - $x ^ 2})

/-- **The volume of the solutions is log-concave in the overlap.** -/
theorem logConcave_volume_hardConstraint_overlap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {κ' : Type*}
    [Finite κ'] (G : κ' → E) (S : κ' → ℝ) (κ t : ℝ) :
    TauCeti.LogConcave fun x : ℝ =>
      volume {y : E | (∀ k, κ - x * S k ≤ inner ℝ (G k) y) ∧ ‖y‖ ^ 2 ≤ t ^ 2 - x ^ 2} := by
  refine TauCeti.logConcave_def.2 fun x x' a b ha hb hab => ?_
  refine ((logConcave_volume_halfspaces_ball fun k =>
    (innerSL ℝ (G k)).toLinearMap).rpow_mul_rpow_le (x := (fun k => κ - x * S k, t ^ 2 - x ^ 2))
    (y := (fun k => κ - x' * S k, t ^ 2 - x' ^ 2)) ha hb hab).trans
    (measure_mono fun y hy => ⟨fun k => ?_, hy.2.trans ?_⟩)
  · refine le_trans (le_of_eq ?_) (hy.1 k)
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -κ * hab
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have h1 : 0 ≤ a * b * (x - x') ^ 2 := by positivity
    obtain rfl : b = 1 - a := by linarith only [hab]
    linarith only [h1]

/-- The scaled volume of the solutions is log-concave in the overlap. -/
private theorem logConcave_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n M : ℕ) (G : Fin M → E)
    (S : Fin M → ℝ) (κ t : ℝ) : TauCeti.LogConcave fun x : ℝ => slice[n, E, G, S, κ, x, t] :=
  (TauCeti.logConcave_const _).mul (logConcave_volume_hardConstraint_overlap G S κ t)

/-- The volume of the solutions is finite. -/
private theorem slice_ne_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n M : ℕ) (G : Fin M → E)
    (S : Fin M → ℝ) (κ x t : ℝ) : slice[n, E, G, S, κ, x, t] ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_inter_sq_norm_le_ne_top
    {y : E | ∀ k, κ - x * S k ≤ inner ℝ (G k) y} _)

/-- The rate of the volume at one overlap. -/
private theorem tendsto_log_slice (hF : ∀ i, Module.finrank ℝ (F i) = n i) (hn : Tendsto n l atTop)
    (hμ1 : μ.real univ < 1) (hμ : Integrable (fun s => s ^ 2) μ)
    (h : TendstoWithGrowth (fun s => s ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (S i k)) l μ) (κ x t : ℝ) :
    Tendsto (fun z : Σ i, Fin (M i) → F i =>
        ENNReal.log slice[(n z.1), (F z.1), z.2, (S z.1), κ, x, t] / (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i))
      (𝓝 (rate[μ, κ, x, t] + c₀)) := by
  have h1 : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (κ - x * S i k)) l
      (μ.map fun s => κ - x * s) := (h.map (w' := fun t => t ^ 2) (fun t => sq_nonneg t)
    (φ := fun s => κ - x * s) (by fun_prop) (one_add_sub_mul_sq_le le_rfl le_rfl)).congr
      fun i => map_smul_sum_dirac _ _ (by fun_prop)
  exact tendsto_log_volume_hardConstraint_ball_of_finrank_eq (τ := fun i k => κ - x * S i k) hF hn
    ((measureReal_univ_map_sub_mul κ x).trans_lt hμ1) (integrable_sq_map_sub_mul hμ κ x) h1
    (t ^ 2 - x ^ 2)

/-- If the rate is `-∞` at every overlap, there is a larger radius for which the supremum of the
rate over a compact interval is a given real number, and is attained. -/
private theorem exists_radius_forall_rate_le (hμ1 : μ.real univ < 1)
    (hμ : Integrable (fun s => s ^ 2) μ) {κ t : ℝ} (hbot : ∀ x, rate[μ, κ, x, t] = ⊥) (B c : ℝ) :
    ∃ t' x₀ : ℝ, t ^ 2 ≤ t' ^ 2 ∧ rate[μ, κ, x₀, t'] = c ∧
      ∀ x ∈ Icc (-|B|) |B|, rate[μ, κ, x, t'] ≤ c := by
  have hc : Continuous fun p : ℝ × ℝ => rate[μ, κ, p.2, p.1] :=
    (continuous_thresholdLawHardInf_overlap hμ1.le hμ).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => (κ, p.2, p.1))
  have hK : IsCompact (Icc (-|B|) |B|) := isCompact_Icc
  have hK0 : (0 : ℝ) ∈ Icc (-|B|) |B| := ⟨neg_nonpos.2 (abs_nonneg B), abs_nonneg B⟩
  have hg := hK.continuous_sSup (f := fun r x => rate[μ, κ, x, r]) hc
  have hν1 := (measureReal_univ_map_sub_mul (μ := μ) κ 0).trans_lt hμ1
  have hν := (integrable_sq_map_sub_mul hμ κ 0).max_zero_sq
  obtain ⟨r, hr0, hr⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_thresholdLawHardInf_atTop (hν1.trans one_lt_two) hν).eventually
      (lt_mem_nhds (EReal.coe_lt_top c)))).exists
  obtain ⟨t', ht'⟩ := mem_range_of_exists_le_of_exists_ge hg (c := (c : EReal))
    ⟨t, sSup_le (forall_mem_image.2 fun x _ => (hbot x).trans_le bot_le)⟩
    ⟨√r, le_trans (by simpa [Real.sq_sqrt hr0] using hr.le) (le_sSup (mem_image_of_mem _ hK0))⟩
  obtain ⟨x₀, -, hx₀⟩ := hK.exists_sSup_image_eq ⟨0, hK0⟩
    (hc.comp (Continuous.prodMk_right t')).continuousOn
  refine ⟨t', x₀, le_of_not_ge fun hle => ?_, hx₀.symm.trans ht', fun x hx =>
    (le_sSup (mem_image_of_mem _ hx)).trans_eq ht'⟩
  have h1 := monotone_thresholdLawHardInf ((measureReal_univ_map_sub_mul κ x₀).trans_le hμ1.le)
    (integrable_sq_map_sub_mul hμ κ x₀).max_zero_sq (sub_le_sub_right hle (x₀ ^ 2))
  rw [hbot x₀] at h1
  exact EReal.coe_ne_bot c (le_bot_iff.1 ((hx₀.symm.trans ht').symm.trans_le h1))

/-- **The exponential rate of the volume of the solutions with an overlap in an interval.** The
dimension `n` of the space `F` tends to infinity, the vectors `G k` are independent standard
Gaussian vectors in `F`, and the measures `n⁻¹ ∑ k, δ_{S k}` converge with quadratic growth to a
measure `μ` of mass less than one with a second moment. Then for every bounded interval `J` with
more than one point, the rate of the volume is the supremum over `x ∈ J` of the rates at the overlap
`x`. -/
theorem tendsto_log_lintegral_volume_hardConstraint (hF : ∀ i, Module.finrank ℝ (F i) = n i)
    (hn : Tendsto n l atTop) (hμ1 : μ.real univ < 1) (hμ : Integrable (fun s => s ^ 2) μ)
    (h : TendstoWithGrowth (fun s => s ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (S i k)) l μ) (κ t : ℝ) {J : Set ℝ}
    (hJ : J.OrdConnected) (hJ' : J.Nontrivial) (hJb : Bornology.IsBounded J) :
    Tendsto (fun z : Σ i, Fin (M i) → F i =>
        ENNReal.log (∫⁻ x in J, ENNReal.ofReal (√(n z.1 : ℝ) ^ n z.1) *
          volume {y : F z.1 | (∀ k, κ - x * S z.1 k ≤ inner ℝ (z.2 k) y) ∧
            ‖y‖ ^ 2 ≤ t ^ 2 - x ^ 2}) / (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i))
      (𝓝 ((⨆ x ∈ J, thresholdLawHardInf (μ.map fun s => κ - x * s) (t ^ 2 - x ^ 2)) +
        (Real.log (2 * Real.pi * Real.exp 1) / 2 : ℝ))) := by
  rw [← EReal.biSup_add_coe]
  have hn' : Tendsto (fun z : Σ i, Fin (M i) → F i => n z.1) (exponentiallyLikely l n
    fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i)) atTop :=
    hn.comp tendsto_fst_exponentiallyLikely
  have hcont (r : ℝ) : Continuous fun x => rate[μ, κ, x, r] + (c₀ : EReal) :=
    (EReal.continuous_add_coe _).comp ((continuous_thresholdLawHardInf_overlap hμ1.le hμ).comp
      (by fun_prop : Continuous fun x : ℝ => (κ, x, r)))
  have htop (r x : ℝ) : rate[μ, κ, x, r] + (c₀ : EReal) ≠ ⊤ :=
    (EReal.add_lt_top (thresholdLawHardInf_lt_top _ _).ne (EReal.coe_ne_top _)).ne
  have hbound (r : ℝ) {x : ℝ} (hx : |r| ≤ |x|) : rate[μ, κ, x, r] + (c₀ : EReal) = ⊥ := by
    rw [thresholdLawHardInf_overlap_of_abs_le μ κ hx, EReal.bot_add]
  have hin {r x₀ : ℝ} (h0 : rate[μ, κ, x₀, r] ≠ ⊥) : -|r| ≤ x₀ ∧ x₀ ≤ |r| :=
    abs_le.1 (le_of_not_ge fun hle => h0 (thresholdLawHardInf_overlap_of_abs_le μ κ hle))
  have hne {r x₀ : ℝ} (h0 : rate[μ, κ, x₀, r] ≠ ⊥) : rate[μ, κ, x₀, r] + (c₀ : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨h0, EReal.coe_ne_bot _⟩
  by_cases hbot : ∃ x₀, rate[μ, κ, x₀, t] ≠ ⊥
  · obtain ⟨x₀, h0⟩ := hbot
    exact TauCeti.LogConcave.tendsto_log_lintegral_div_natCast hn'
      (fun z => logConcave_slice _ _ _ _ κ t) (fun z x => slice_ne_top _ _ _ _ _ _ _) (hcont t)
      (htop t) (fun x => tendsto_log_slice hF hn hμ1 hμ h κ x t) (hin h0).1 (hin h0).2
      (hbound t (by simp)) (hbound t (by simp)) (hne h0) hJ hJ' hJb.measure_lt_top.ne
  · push Not at hbot
    simp only [hbot, EReal.bot_add, iSup_bot]
    refine (ENNReal.tendsto_log_div_natCast_iff hn').2
      ⟨fun c hc => absurd hc not_lt_bot, fun c _ => ?_⟩
    obtain ⟨B, hB⟩ := hJb.subset_closedBall 0
    obtain ⟨t', x₀, htt, hx₀, hle⟩ := exists_radius_forall_rate_le hμ1 hμ hbot B (c - 1 - c₀)
    have h0 : rate[μ, κ, x₀, t'] ≠ ⊥ := hx₀ ▸ EReal.coe_ne_bot _
    have h1 := TauCeti.LogConcave.eventually_lintegral_le_exp hn'
      (fun z => logConcave_slice (n z.1) (M z.1) z.2 (S z.1) κ t')
      (fun z x => slice_ne_top _ _ _ _ _ _ _) (hcont t')
      (htop t') (fun x => tendsto_log_slice hF hn hμ1 hμ h κ x t') (hin h0).1 (hin h0).2
      (hbound t' (by simp)) (hbound t' (by simp)) (hne h0) hJ.measurableSet hJb.measure_lt_top.ne
      (c := c - 1) (c' := c) (fun x hx => ?_) (sub_one_lt c)
    · refine h1.mono fun z hz => le_trans (lintegral_mono fun x => ?_) hz
      gcongr
    · have h2 := abs_le.1 ((Real.norm_eq_abs x ▸ mem_closedBall_zero_iff.1 (hB hx)).trans
        (le_abs_self B))
      refine (add_le_add_left (hle x h2) _).trans_eq ?_
      rw [← EReal.coe_add, sub_add_cancel]

end SpinGlasses
