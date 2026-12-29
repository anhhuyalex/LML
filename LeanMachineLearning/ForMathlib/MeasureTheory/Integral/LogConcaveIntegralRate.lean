/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.PointwiseUniform
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogConcaveSublevel

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialGrowthRate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.LogConcave
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# The exponential rate of the integral of log-concave functions

Let `W z` be log-concave functions on the real line, and let `n z → ∞` along a filter `F`. Assume
that `log (W z x) / n z` converges to `φ x` for every `x`, where `φ` is continuous with values in
`[-∞, ∞)`. Then the normalized logarithm of the integral of `W z` over a bounded interval `J` with
more than one point converges to the supremum of `φ` on `J`, if `φ` is finite somewhere and equal to
`-∞` on both sides. The point where `φ` is finite can be outside of `J`.

Pointwise convergence is sufficient because of the log-concavity: it is uniform on compact intervals
where `φ` is finite, and outside of such an interval the functions `W z` are monotone.

If `φ = -∞` everywhere, the statement is false in general, because `W z` can have a high and narrow
peak that moves. In that case one compares `W z` with larger functions.

## Main results

* `TauCeti.LogConcave.eventually_forall_le_exp`: a uniform upper bound.
* `TauCeti.LogConcave.eventually_exp_le_lintegral`: a lower bound for the integral.
* `TauCeti.LogConcave.tendsto_log_lintegral_div_natCast`: the limit.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.LogConcave

variable {Z : Type*} {F : Filter Z} {n : Z → ℕ} {W : Z → ℝ → ℝ≥0∞} {φ : ℝ → EReal}

/-- A pointwise limit of normalized logarithms of log-concave functions is quasi-concave. -/
theorem min_le_of_tendsto_log_div [F.NeBot] (hW : ∀ z, LogConcave (W z))
    (h : ∀ x, Tendsto (fun z => ENNReal.log (W z x) / n z) F (𝓝 (φ x))) {a b x : ℝ}
    (hx : x ∈ Icc a b) : min (φ a) (φ b) ≤ φ x := by
  refine le_of_tendsto_of_tendsto' ((h a).min (h b)) (h x) fun z => ?_
  have h1 : min (W z a) (W z b) ≤ W z x := by
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := (segment_eq_Icc (hx.1.trans hx.2)).symm ▸ hx
    exact (hW z).ge_on_segment' hs ht hst
  have hn : (0 : EReal) ≤ n z := by exact_mod_cast Nat.zero_le _
  rcases min_le_iff.1 h1 with h2 | h2
  · exact (min_le_left _ _).trans (EReal.div_le_div_right_of_nonneg hn (ENNReal.log_monotone h2))
  · exact (min_le_right _ _).trans (EReal.div_le_div_right_of_nonneg hn (ENNReal.log_monotone h2))

/-- On an interval where the limit is finite, the upper bound is uniform. -/
private theorem eventually_forall_Icc_le_exp (hn : Tendsto n F atTop) (hW : ∀ z, LogConcave (W z))
    (hW' : ∀ z x, W z x ≠ ∞) (hφ : Continuous φ) (hφ' : ∀ x, φ x ≠ ⊤)
    (h : ∀ x, Tendsto (fun z => ENNReal.log (W z x) / n z) F (𝓝 (φ x))) {a b c c' : ℝ}
    (hne : ∀ x ∈ Icc a b, φ x ≠ ⊥) (hcc : c < c') :
    ∀ᶠ z in F, ∀ x ∈ Icc a b, φ x ≤ c → W z x ≤ ENNReal.ofReal (Real.exp (n z * c')) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty hab.not_ge]
  have hpos {x : ℝ} (hx : x ∈ Icc a b) : ∀ᶠ z in F, W z x ≠ 0 := by
    filter_upwards [(h x).eventually (lt_mem_nhds (bot_lt_iff_ne_bot.2 (hne x hx))),
      hn.eventually (eventually_gt_atTop 0)] with z hz hz0 h0
    rw [h0, ENNReal.log_zero, EReal.bot_div_of_pos_ne_top (by exact_mod_cast hz0)
      (EReal.natCast_ne_top _)] at hz
    exact lt_irrefl _ hz
  have e (z : Z) (x : ℝ) (h0 : W z x ≠ 0) :
      (ENNReal.log (W z x) / n z).toReal = (n z : ℝ)⁻¹ * Real.log (W z x).toReal := by
    rw [ENNReal.log_pos_real h0 (hW' z x), ← EReal.coe_natCast, ← EReal.coe_div, EReal.toReal_coe,
      div_eq_inv_mul]
  have hunif := ConcaveOn.tendstoUniformlyOn_Icc (l := F) (u := a) (v := b)
    (F := fun z x => (n z : ℝ)⁻¹ * Real.log (W z x).toReal) (f := fun x => (φ x).toReal) ?_ ?_ ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (c' - c) (sub_pos.2 hcc),
      hn.eventually (eventually_gt_atTop 0)] with z hz hz0 x hx hxc
    rcases eq_or_ne (W z x) 0 with h0 | h0
    · rw [h0]
      exact zero_le
    have h1 := (abs_lt.1 ((Real.dist_eq _ _).symm.trans_lt (hz x hx))).1
    have h2 : (φ x).toReal ≤ c := EReal.toReal_le_toReal hxc (hne x hx) (EReal.coe_ne_top c)
    refine (ENNReal.le_ofReal_iff_toReal_le (hW' z x) (Real.exp_pos _).le).2 ?_
    rw [← Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 (hW' z x)),
      ← inv_mul_le_iff₀ (Nat.cast_pos.2 hz0)]
    linarith only [h1, h2]
  · filter_upwards [hpos (left_mem_Icc.2 hab), hpos (right_mem_Icc.2 hab)] with z hza hzb
    have hsub : Icc a b ⊆ {x | W z x ≠ 0} := by
      rw [← segment_eq_Icc hab]
      exact (hW z).convex_support.segment_subset hza hzb
    exact ((hW z).concaveOn_log_toReal (convex_Icc a b) hsub fun x _ => hW' z x).smul
      (inv_nonneg.2 (Nat.cast_nonneg _))
  · exact (EReal.continuousOn_toReal.comp hφ.continuousOn fun x hx => by
      simp [hne x hx, hφ' x])
  · intro x hx
    refine ((EReal.tendsto_toReal (hφ' x) (hne x hx)).comp (h x)).congr' ?_
    filter_upwards [hpos hx] with z hz
    exact e z x hz

/-- **A uniform upper bound for log-concave functions** from pointwise convergence of the normalized
logarithms. The limit `φ` is continuous, it is finite at `x₀`, and it is `-∞` at a point on each
side of `x₀`. Then at all points with `φ x ≤ c` the functions are at most `exp (n c')`, for every
`c' > c`. -/
theorem eventually_forall_le_exp (hn : Tendsto n F atTop) (hW : ∀ z, LogConcave (W z))
    (hW' : ∀ z x, W z x ≠ ∞) (hφ : Continuous φ) (hφ' : ∀ x, φ x ≠ ⊤)
    (h : ∀ x, Tendsto (fun z => ENNReal.log (W z x) / n z) F (𝓝 (φ x))) {p x₀ q : ℝ}
    (hp : p ≤ x₀) (hq : x₀ ≤ q) (hpb : φ p = ⊥) (hqb : φ q = ⊥) (h₀ : φ x₀ ≠ ⊥) {c c' : ℝ}
    (hcc : c < c') :
    ∀ᶠ z in F, ∀ x, φ x ≤ c → W z x ≤ ENNReal.ofReal (Real.exp (n z * c')) := by
  rcases F.eq_or_neBot with rfl | hF
  · exact eventually_bot
  obtain ⟨m, -, hm⟩ := EReal.lt_iff_exists_real_btwn.1
    (lt_min (bot_lt_iff_ne_bot.2 h₀) (EReal.bot_lt_coe c'))
  obtain ⟨hm0, hmc⟩ := lt_min_iff.1 hm
  obtain ⟨a, ⟨-, ha⟩, ham⟩ := intermediate_value_Icc hp hφ.continuousOn
    (show (m : EReal) ∈ Icc (φ p) (φ x₀) from ⟨hpb ▸ bot_le, hm0.le⟩)
  obtain ⟨b, ⟨hb, -⟩, hbm⟩ := intermediate_value_Icc' hq hφ.continuousOn
    (show (m : EReal) ∈ Icc (φ q) (φ x₀) from ⟨hqb ▸ bot_le, hm0.le⟩)
  have hne : ∀ x ∈ Icc a b, φ x ≠ ⊥ := fun x hx hbot => by
    have h1 := min_le_of_tendsto_log_div hW h hx
    rw [ham, hbm, min_self, hbot] at h1
    exact EReal.coe_ne_bot m (le_bot_iff.1 h1)
  have hlt {y : ℝ} (hy : φ y = m) : ∀ᶠ z in F, W z y < W z x₀ ∧
      W z y ≤ ENNReal.ofReal (Real.exp (n z * c')) := by
    have h1 := (ENNReal.tendsto_log_div_natCast_iff hn).1 (h y)
    filter_upwards [(h y).eventually_lt (h x₀) (hy ▸ hm0), h1.2 c' (hy ▸ hmc)] with z hz1 hz2
    exact ⟨lt_of_not_ge fun hge => hz1.not_ge (EReal.div_le_div_right_of_nonneg
      (by exact_mod_cast Nat.zero_le _) (ENNReal.log_monotone hge)), hz2⟩
  -- outside of `[a, b]` the value is at most the one at the nearer endpoint
  have hout (z : Z) {x y : ℝ} (hy : y ∈ segment ℝ x x₀) (h1 : W z y < W z x₀) :
      W z x ≤ W z y := by
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
    exact (min_le_iff.1 ((hW z).ge_on_segment' hs ht hst)).resolve_right h1.not_ge
  filter_upwards [eventually_forall_Icc_le_exp hn hW hW' hφ hφ' h hne hcc, hlt ham, hlt hbm]
    with z hz hza hzb x hx
  rcases lt_or_ge x a with hxa | hxa
  · exact (hout z (segment_eq_Icc (hxa.le.trans ha) ▸ ⟨hxa.le, ha⟩) hza.1).trans hza.2
  rcases lt_or_ge b x with hbx | hbx
  · exact (hout z (segment_symm ℝ x₀ x ▸ segment_eq_Icc (hb.trans hbx.le) ▸ ⟨hb, hbx.le⟩)
      hzb.1).trans hzb.2
  · exact hz x ⟨hxa, hbx⟩ hx

/-- **A lower bound for the integral of log-concave functions** over an interval `J` with more than
one point, from the lower bounds at the points of `J`. -/
theorem eventually_exp_le_lintegral (hn : Tendsto n F atTop) (hW : ∀ z, LogConcave (W z))
    (hφ : Continuous φ) (h : ∀ x, Tendsto (fun z => ENNReal.log (W z x) / n z) F (𝓝 (φ x)))
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial) {c : ℝ} {x : ℝ} (hx : x ∈ J)
    (hc : c < φ x) :
    ∀ᶠ z in F, ENNReal.ofReal (Real.exp (n z * c)) ≤ ∫⁻ y in J, W z y := by
  obtain ⟨c₁, hc₁, hx₁⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨y₀, hy₀, hne⟩ := hJ'.exists_ne x
  -- a second point of `J` with a large value
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (c₁ : EReal) < φ (AffineMap.lineMap x y₀ t) := by
    have h1 : Continuous fun t : ℝ => φ (AffineMap.lineMap x y₀ t) :=
      hφ.comp AffineMap.lineMap_continuous
    exact ((h1.tendsto 0).eventually (lt_mem_nhds (by simpa using hx₁))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0, ht1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  set y := AffineMap.lineMap x y₀ t with hy
  have hyJ : y ∈ J := hJ.convex.segment_subset hx hy₀ (lineMap_mem_segment ℝ x y₀ ⟨ht0.le, ht1.le⟩)
  have hyx : y - x ≠ 0 := by
    rw [hy, AffineMap.lineMap_apply_ring', add_sub_cancel_right]
    exact mul_ne_zero ht0.ne' (sub_ne_zero.2 hne)
  have hv : ENNReal.ofReal |y - x| ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 hyx)).ne'
  filter_upwards [((ENNReal.tendsto_log_div_natCast_iff hn).1 (h x)).1 c₁ hx₁,
    ((ENNReal.tendsto_log_div_natCast_iff hn).1 (h y)).1 c₁ ht,
    ENNReal.eventually_mul_exp_le hn (EReal.coe_lt_coe_iff.1 hc₁) (ENNReal.inv_ne_top.2 hv)]
    with z hz1 hz2 hz3
  calc ENNReal.ofReal (Real.exp (n z * c))
      ≤ ENNReal.ofReal |y - x| * ENNReal.ofReal (Real.exp (n z * c₁)) :=
        (ENNReal.inv_mul_le_iff hv ENNReal.ofReal_ne_top).1 hz3
    _ = ∫⁻ _ in uIcc x y, ENNReal.ofReal (Real.exp (n z * c₁)) := by
        rw [setLIntegral_const, Real.volume_interval, mul_comm]
    _ ≤ ∫⁻ r in uIcc x y, W z r := by
        refine setLIntegral_mono' measurableSet_uIcc fun r hr => ?_
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := (segment_eq_uIcc x y).symm ▸ hr
        exact (le_min hz1 hz2).trans ((hW z).ge_on_segment' ha hb hab)
    _ ≤ ∫⁻ r in J, W z r := lintegral_mono_set (hJ.uIcc_subset hx hyJ)

/-- **An upper bound for the integral of log-concave functions** over a set `J` of finite measure,
from the bound `φ ≤ c` on `J`. -/
theorem eventually_lintegral_le_exp (hn : Tendsto n F atTop) (hW : ∀ z, LogConcave (W z))
    (hW' : ∀ z x, W z x ≠ ∞) (hφ : Continuous φ) (hφ' : ∀ x, φ x ≠ ⊤)
    (h : ∀ x, Tendsto (fun z => ENNReal.log (W z x) / n z) F (𝓝 (φ x))) {p x₀ q : ℝ}
    (hp : p ≤ x₀) (hq : x₀ ≤ q) (hpb : φ p = ⊥) (hqb : φ q = ⊥) (h₀ : φ x₀ ≠ ⊥) {J : Set ℝ}
    (hJm : MeasurableSet J) (hJ : volume J ≠ ∞) {c c' : ℝ} (hc : ∀ x ∈ J, φ x ≤ c) (hcc : c < c') :
    ∀ᶠ z in F, ∫⁻ x in J, W z x ≤ ENNReal.ofReal (Real.exp (n z * c')) := by
  obtain ⟨c₁, h1, h2⟩ := exists_between hcc
  filter_upwards [eventually_forall_le_exp hn hW hW' hφ hφ' h hp hq hpb hqb h₀ h1,
    ENNReal.eventually_mul_exp_le hn h2 hJ] with z hz1 hz2
  refine le_trans ((setLIntegral_mono' hJm fun x hx => hz1 x (hc x hx)).trans_eq ?_) hz2
  rw [setLIntegral_const, mul_comm]

/-- **The exponential rate of the integral of log-concave functions.** Let `log (W z x) / n z`
converge to `φ x` for every `x`, where `φ` is continuous, finite at `x₀`, and `-∞` at a point on
each side of `x₀`. Then for every bounded interval `J` with more than one point the normalized
logarithm of the integral over `J` converges to the supremum of `φ` on `J`. -/
theorem tendsto_log_lintegral_div_natCast (hn : Tendsto n F atTop) (hW : ∀ z, LogConcave (W z))
    (hW' : ∀ z x, W z x ≠ ∞) (hφ : Continuous φ) (hφ' : ∀ x, φ x ≠ ⊤)
    (h : ∀ x, Tendsto (fun z => ENNReal.log (W z x) / n z) F (𝓝 (φ x))) {p x₀ q : ℝ}
    (hp : p ≤ x₀) (hq : x₀ ≤ q) (hpb : φ p = ⊥) (hqb : φ q = ⊥) (h₀ : φ x₀ ≠ ⊥) {J : Set ℝ}
    (hJ : J.OrdConnected) (hJ' : J.Nontrivial) (hJb : volume J ≠ ∞) :
    Tendsto (fun z => ENNReal.log (∫⁻ x in J, W z x) / n z) F (𝓝 (⨆ x ∈ J, φ x)) := by
  refine (ENNReal.tendsto_log_div_natCast_iff hn).2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨x, hx, hcx⟩ := by simpa only [lt_iSup_iff, exists_prop] using hc
    exact eventually_exp_le_lintegral hn hW hφ h hJ hJ' hx hcx
  · obtain ⟨c₁, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    exact eventually_lintegral_le_exp hn hW hW' hφ hφ' h hp hq hpb hqb h₀ hJ.measurableSet hJb
      (fun x hx => (le_iSup₂ (f := fun x _ => φ x) x hx).trans h1.le) (EReal.coe_lt_coe_iff.1 h2)

end TauCeti.LogConcave
