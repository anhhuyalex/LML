/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.PositivePartSquare
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.RandomHalfspaces
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalRadiusConcavity

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalThresholdLaw
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Convex.Continuous

/-!
# The infimum over the overlap of the functional of hard constraints

Let `Φ q ρ = thresholdLawHardFunctional ν 0 0 q ρ` be the replica-symmetric functional of hard
constraints whose thresholds have the law `ν`, without confinement and field. Its infimum over
`q ∈ [0, ρ)` is, up to a constant, the exponential rate of the volume of the solutions in the ball
`‖σ‖² ≤ ρ N`. The infimum can be `-∞`, so it is defined here with values in the extended real
numbers.

The infimum is finite if and only if `𝔼 (t - √ρ Z)₊²`, integrated over `ν`, is less than `ρ`, where
`Z` is a standard Gaussian variable. If the difference is `r > 0`, then the infimum is at most
`(log r + ν(ℝ)) / 2`.

## Main definitions

* `SpinGlasses.thresholdLawHardInf ν ρ`: the infimum for `ρ > 0`, and `-∞` for `ρ ≤ 0`.

## Main results

* `SpinGlasses.thresholdLawHardInf_le_log_add`: the upper bound.
* `SpinGlasses.log_sub_le_thresholdLawHardInf`: a lower bound of the same form.
* `SpinGlasses.thresholdLawHardInf_ne_bot_iff`: when the infimum is finite.
* `SpinGlasses.monotone_thresholdLawHardInf`, `SpinGlasses.concaveOn_toReal_thresholdLawHardInf`,
  `SpinGlasses.tendsto_thresholdLawHardInf_atTop`, `SpinGlasses.thresholdLawHardInf_lt_of_lt`: for a
  load less than two, the infimum is nondecreasing and concave in `ρ`, it tends to `∞`, and it is
  strictly increasing where it is finite.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

open scoped ConstraintOverlaps

local notation "γ" => gaussianReal 0 1

/-- The mean over the law `ν` of `t` of `𝔼 (t + √ρ Z)₊²`, for a standard Gaussian variable `Z`. -/
local notation "excess[" ν ", " ρ "]" => ∫ t, ∫ z, max (t + √ρ * z) 0 ^ 2 ∂gaussianReal 0 1 ∂ν

/-- **The infimum over the overlap `q ∈ [0, ρ)` of the functional of hard constraints** with the law
`ν` of thresholds, without confinement and field, as an extended real number.

For `ρ ≤ 0` there is no overlap, and the infimum of the empty set is `∞`. The definition gives the
value `-∞` instead. A ball of squared radius `ρ N ≤ 0` has volume zero, so `-∞` is the right rate.
With this value the function is nondecreasing and continuous on the whole line, and suprema over
sets of radii need no condition `ρ > 0`. -/
noncomputable def thresholdLawHardInf (ν : Measure ℝ) (ρ : ℝ) : EReal :=
  if 0 < ρ then ⨅ q ∈ Ico 0 ρ, (thresholdLawHardFunctional ν 0 0 q ρ : EReal) else ⊥

/-! ### The infimum as a definition -/

/-- The defining formula for a positive radius. -/
theorem thresholdLawHardInf_of_pos (ν : Measure ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    thresholdLawHardInf ν ρ = ⨅ q ∈ Ico 0 ρ, (thresholdLawHardFunctional ν 0 0 q ρ : EReal) := by
  rw [thresholdLawHardInf, ite_eq_left hρ]

/-- The value for a radius that is not positive. -/
theorem thresholdLawHardInf_of_nonpos (ν : Measure ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    thresholdLawHardInf ν ρ = ⊥ := by
  rw [thresholdLawHardInf, ite_eq_right hρ.not_gt]

/-- The infimum is at most the value at every overlap. -/
theorem thresholdLawHardInf_le (ν : Measure ℝ) {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    thresholdLawHardInf ν ρ ≤ thresholdLawHardFunctional ν 0 0 q ρ := by
  rw [thresholdLawHardInf_of_pos ν (hq.trans_lt hqρ)]
  exact iInf₂_le q ⟨hq, hqρ⟩

/-- A lower bound for the infimum is a lower bound at every overlap. -/
theorem le_thresholdLawHardInf_iff {ν : Measure ℝ} {ρ : ℝ} (hρ : 0 < ρ) {b : EReal} :
    b ≤ thresholdLawHardInf ν ρ ↔
      ∀ q, 0 ≤ q → q < ρ → b ≤ thresholdLawHardFunctional ν 0 0 q ρ := by
  simp only [thresholdLawHardInf_of_pos ν hρ, le_iInf_iff, mem_Ico, and_imp]

/-- The infimum is less than `b` if the functional is less than `b` at some overlap. -/
theorem thresholdLawHardInf_lt_iff {ν : Measure ℝ} {ρ : ℝ} (hρ : 0 < ρ) {b : EReal} :
    thresholdLawHardInf ν ρ < b ↔
      ∃ q, 0 ≤ q ∧ q < ρ ∧ thresholdLawHardFunctional ν 0 0 q ρ < b := by
  simp only [thresholdLawHardInf_of_pos ν hρ, iInf_lt_iff, mem_Ico, exists_prop, and_assoc]

/-- The infimum is not `∞`. -/
theorem thresholdLawHardInf_lt_top (ν : Measure ℝ) (ρ : ℝ) : thresholdLawHardInf ν ρ < ⊤ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [thresholdLawHardInf_of_nonpos ν hρ]
    exact bot_lt_top
  · exact (thresholdLawHardInf_le ν le_rfl hρ).trans_lt (EReal.coe_lt_top _)

/-- A finite value of the infimum is a real number. -/
theorem coe_toReal_thresholdLawHardInf {ν : Measure ℝ} {ρ : ℝ} (h : thresholdLawHardInf ν ρ ≠ ⊥) :
    ((thresholdLawHardInf ν ρ).toReal : EReal) = thresholdLawHardInf ν ρ :=
  EReal.coe_toReal (thresholdLawHardInf_lt_top ν ρ).ne h

/-! ### The mean squared excess -/

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- The mean of `(t + √ρ Z)₊²` is integrable in the threshold `t`. -/
theorem integrable_integral_max_add_sqrt_mul_sq (hν : Integrable (fun t => max t 0 ^ 2) ν) (ρ : ℝ) :
    Integrable (fun t => ∫ z, max (t + √ρ * z) 0 ^ 2 ∂γ) ν := by
  have hc : Continuous fun t : ℝ => ∫ z, max (t + √ρ * z) 0 ^ 2 ∂γ :=
    continuous_integral_max_add_mul_sq.comp (Continuous.prodMk_left √ρ)
  refine (hν.add (integrable_const (max ρ 0))).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun z => sq_nonneg _)]
  exact integral_max_add_sqrt_mul_sq_le t ρ

/-- **The mean squared excess is nondecreasing in the radius, and its slope is at most the load.**
-/
theorem integral_integral_max_sq_le_and_le_add (hν : Integrable (fun t => max t 0 ^ 2) ν) {q ρ : ℝ}
    (h : q ≤ ρ) :
    excess[ν, q] ≤ excess[ν, ρ] ∧ excess[ν, ρ] ≤ excess[ν, q] + ν.real univ * (ρ - q) := by
  have hq := integrable_integral_max_add_sqrt_mul_sq hν q
  have hρ := integrable_integral_max_add_sqrt_mul_sq hν ρ
  refine ⟨integral_mono hq hρ fun t => integral_max_add_sqrt_mul_sq_le_of_le t h, ?_⟩
  refine (integral_mono hρ (hq.add (integrable_const (ρ - q))) fun t =>
    integral_max_add_sqrt_mul_sq_le_add t h).trans_eq ?_
  rw [integral_add' hq (integrable_const _), integral_const, smul_eq_mul]

/-- The mean squared excess is Lipschitz continuous in the radius, with the load as constant. -/
theorem lipschitzWith_integral_integral_max_sq (hν : Integrable (fun t => max t 0 ^ 2) ν) :
    LipschitzWith (Real.toNNReal (ν.real univ)) fun ρ : ℝ => excess[ν, ρ] := by
  refine LipschitzWith.of_le_add_mul _ fun ρ q => ?_
  rw [Real.coe_toNNReal _ measureReal_nonneg, Real.dist_eq]
  rcases le_total q ρ with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (integral_integral_max_sq_le_and_le_add hν h).2
  · exact (integral_integral_max_sq_le_and_le_add hν h).1.trans
      (le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (abs_nonneg _)))

/-! ### Bounds for the functional and for the infimum -/

/-- An upper bound for the functional, by the mean squared excess at the radius. -/
theorem thresholdLawHardFunctional_le (hν : Integrable (fun t => max t 0 ^ 2) ν) {q ρ : ℝ}
    (hq0 : 0 ≤ q) (hqρ : q < ρ) :
    thresholdLawHardFunctional ν 0 0 q ρ ≤
      (ρ - excess[ν, ρ]) / (2 * (ρ - q)) - (1 - ν.real univ) / 2 + Real.log (ρ - q) / 2 := by
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  have hq := integrable_integral_max_add_sqrt_mul_sq hν q
  have h1 : ∫ t, rowHard[t, q, (ρ - q)] ∂ν ≤ -(1 / (2 * (ρ - q))) * excess[ν, q] := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_integral_log_gaussianTail hν hq0 hv) (hq.const_mul _)
      fun t => integral_log_gaussianTail_le t q hv
  have h2 := (integral_integral_max_sq_le_and_le_add hν hqρ.le).2
  have h3 := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 2 * (ρ - q))
  have e : (excess[ν, q] + ν.real univ * (ρ - q)) / (2 * (ρ - q)) =
      1 / (2 * (ρ - q)) * excess[ν, q] + ν.real univ / 2 := by
    field_simp
  have e' : (ρ - excess[ν, ρ]) / (2 * (ρ - q)) =
      q / (2 * (ρ - q)) + 1 / 2 - excess[ν, ρ] / (2 * (ρ - q)) := by
    field_simp
    ring
  rw [e] at h3
  rw [thresholdLawHardFunctional_def, e']
  linarith only [h1, h3]

/-- **An upper bound for the infimum**: it is at most `(log r + ν(ℝ)) / 2` for every `r > 0` which
is at least the difference of `ρ` and of the mean squared excess. -/
theorem thresholdLawHardInf_le_log_add (hν : Integrable (fun t => max t 0 ^ 2) ν) {ρ r : ℝ}
    (hr : 0 < r) (h : ρ - excess[ν, ρ] ≤ r) :
    thresholdLawHardInf ν ρ ≤ ((Real.log r + ν.real univ) / 2 : ℝ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [thresholdLawHardInf_of_nonpos ν hρ]
    exact bot_le
  rcases le_or_gt r ρ with hrρ | hrρ
  · refine (thresholdLawHardInf_le ν (sub_nonneg.2 hrρ) (sub_lt_self ρ hr)).trans
      (EReal.coe_le_coe_iff.2 ?_)
    have h1 := thresholdLawHardFunctional_le hν (sub_nonneg.2 hrρ) (sub_lt_self ρ hr)
    rw [sub_sub_cancel] at h1
    have h2 : (ρ - excess[ν, ρ]) / (2 * r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith only [h]
    linarith only [h1, h2]
  · refine (thresholdLawHardInf_le ν le_rfl hρ).trans (EReal.coe_le_coe_iff.2 ?_)
    have h1 : ∫ t, rowHard[t, 0, (ρ - 0)] ∂ν ≤ 0 :=
      integral_nonpos fun t => integral_log_gaussianTail_nonpos t 0 _
    rw [thresholdLawHardFunctional_def]
    have h2 := Real.log_le_log hρ hrρ.le
    rw [sub_zero] at h1 ⊢
    simp only [zero_div, zero_mul, zero_pow two_ne_zero]
    have h3 : 0 ≤ ν.real univ := measureReal_nonneg
    linarith only [h1, h2, h3]

/-- **A lower bound for the functional at every overlap**, for `s > 0`. -/
theorem le_thresholdLawHardFunctional (hν : Integrable (fun t => max t 0 ^ 2) ν) {s : ℝ}
    (hs : 0 < s) {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    (ρ - (1 + s) * excess[ν, ρ]) / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - 1 / 2 -
        ν.real univ * ((1 + s⁻¹) / 2 + Real.log (2 * Real.pi) / 2) ≤
      thresholdLawHardFunctional ν 0 0 q ρ := by
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  have hi := integrable_integral_max_add_sqrt_mul_sq hν q
  set C := (1 + s⁻¹) / 2 + Real.log (2 * Real.pi) / 2
  have h1 := integral_mono ((hi.const_mul (-((1 + s) / (2 * (ρ - q))))).sub (integrable_const C))
    (integrable_integral_log_gaussianTail hν hq hv) fun t =>
      neg_mul_integral_max_sq_sub_le_integral_log_gaussianTail hs t q hv
  rw [integral_sub' (hi.const_mul _) (integrable_const C), integral_const_mul, integral_const,
    smul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (integral_integral_max_sq_le_and_le_add hν hqρ.le).1
    (by positivity : 0 ≤ (1 + s) / (2 * (ρ - q)))
  have e : (ρ - (1 + s) * excess[ν, ρ]) / (2 * (ρ - q)) =
      q / (2 * (ρ - q)) + 1 / 2 - (1 + s) / (2 * (ρ - q)) * excess[ν, ρ] := by
    field_simp
    ring
  rw [thresholdLawHardFunctional_def, e]
  linarith only [h1, h2]

/-- **A lower bound for the infimum** of the same form as the upper bound, for every `s > 0` for
which `r = ρ - (1 + s) 𝔼 (t + √ρ Z)₊²` is positive. -/
theorem log_sub_le_thresholdLawHardInf (hν : Integrable (fun t => max t 0 ^ 2) ν) {s ρ : ℝ}
    (hs : 0 < s) (h : 0 < ρ - (1 + s) * excess[ν, ρ]) :
    ((Real.log (ρ - (1 + s) * excess[ν, ρ]) / 2 -
      ν.real univ * ((1 + s⁻¹) / 2 + Real.log (2 * Real.pi) / 2) : ℝ) : EReal) ≤
        thresholdLawHardInf ν ρ := by
  have hρ : 0 < ρ := h.trans_le (sub_le_self _ (mul_nonneg (by positivity)
    (integral_nonneg fun t => integral_nonneg fun z => sq_nonneg _)))
  refine (le_thresholdLawHardInf_iff hρ).2 fun q hq hqρ => EReal.coe_le_coe_iff.2 ?_
  refine le_trans ?_ (le_thresholdLawHardFunctional hν hs hq hqρ)
  have h1 := half_add_log_le_div_add_log (half_pos h) (sub_pos.2 hqρ)
  rw [mul_div_cancel₀ _ two_ne_zero, div_div] at h1
  linarith only [h1]

/-- If the mean squared excess is less than `ρ`, then a slightly larger multiple still is. -/
private theorem exists_pos_sub_mul_pos {e ρ : ℝ} (h : e < ρ) :
    ∃ s : ℝ, 0 < s ∧ 0 < ρ - (1 + s) * e := by
  have hs : 0 < (ρ - e) / (|e| + 1) := div_pos (sub_pos.2 h) (by positivity)
  refine ⟨_, hs, ?_⟩
  have h1 : (ρ - e) / (|e| + 1) * e < ρ - e :=
    calc (ρ - e) / (|e| + 1) * e < (ρ - e) / (|e| + 1) * (|e| + 1) :=
          mul_lt_mul_of_pos_left ((le_abs_self e).trans_lt (lt_add_one _)) hs
      _ = ρ - e := div_mul_cancel₀ _ (by positivity)
  linarith only [h1]

/-- **The infimum is finite if and only if the mean squared excess is less than the radius.** -/
theorem thresholdLawHardInf_ne_bot_iff (hν : Integrable (fun t => max t 0 ^ 2) ν) {ρ : ℝ} :
    thresholdLawHardInf ν ρ ≠ ⊥ ↔ excess[ν, ρ] < ρ := by
  constructor
  · intro h
    by_contra! hle
    refine h ((EReal.eq_bot_iff_forall_lt _).2 fun b => ?_)
    have h1 := thresholdLawHardInf_le_log_add hν (Real.exp_pos (2 * (b - 1) - ν.real univ))
      ((sub_nonpos.2 hle).trans (Real.exp_pos _).le)
    refine h1.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
    rw [Real.log_exp]
    linarith only
  · intro h
    obtain ⟨s, hs, hrs⟩ := exists_pos_sub_mul_pos h
    have h1 := log_sub_le_thresholdLawHardInf hν hs hrs
    exact ((EReal.bot_lt_coe _).trans_le h1).ne'

/-- If the infimum is finite, then the lower bound applies for some `s > 0`. -/
theorem exists_pos_sub_mul_pos_of_ne_bot (hν : Integrable (fun t => max t 0 ^ 2) ν) {ρ : ℝ}
    (h : thresholdLawHardInf ν ρ ≠ ⊥) : ∃ s : ℝ, 0 < s ∧ 0 < ρ - (1 + s) * excess[ν, ρ] :=
  exists_pos_sub_mul_pos ((thresholdLawHardInf_ne_bot_iff hν).1 h)

/-- Without constraints the infimum is half of the logarithm of the squared radius. -/
theorem thresholdLawHardInf_zero {ρ : ℝ} (hρ : 0 < ρ) :
    thresholdLawHardInf 0 ρ = (Real.log ρ / 2 : ℝ) := by
  refine le_antisymm ?_ ?_
  · simpa using thresholdLawHardInf_le_log_add (ν := 0) (integrable_zero_measure) hρ
      (sub_le_self ρ (by simp))
  · simpa using log_sub_le_thresholdLawHardInf (ν := 0) (integrable_zero_measure) (ρ := ρ) one_pos
      (by simpa using hρ)

/-! ### The infimum as a function of the radius -/

/-- A radius with a finite infimum is positive. -/
theorem pos_of_thresholdLawHardInf_ne_bot {ν : Measure ℝ} {ρ : ℝ}
    (h : thresholdLawHardInf ν ρ ≠ ⊥) : 0 < ρ :=
  not_le.1 fun h0 => h (thresholdLawHardInf_of_nonpos ν h0)

omit [IsFiniteMeasure ν] in
/-- A finite infimum is a real lower bound of the functional at every overlap. -/
theorem toReal_thresholdLawHardInf_le {ρ : ℝ} (h : thresholdLawHardInf ν ρ ≠ ⊥) {q : ℝ}
    (hq : 0 ≤ q) (hqρ : q < ρ) :
    (thresholdLawHardInf ν ρ).toReal ≤ thresholdLawHardFunctional ν 0 0 q ρ := by
  rw [← EReal.coe_le_coe_iff, coe_toReal_thresholdLawHardInf h]
  exact thresholdLawHardInf_le ν hq hqρ

/-- **For a load less than two, the infimum is nondecreasing in the radius.** It is concave and
tends to `∞`. -/
theorem monotone_thresholdLawHardInf (hν2 : ν.real univ < 2)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) : Monotone (thresholdLawHardInf ν) := by
  intro ρ ρ' h
  by_cases hb : thresholdLawHardInf ν ρ = ⊥
  · rw [hb]
    exact bot_le
  have hρ := pos_of_thresholdLawHardInf_ne_bot hb
  refine (le_thresholdLawHardInf_iff (hρ.trans_le h)).2 fun q hq hqρ => ?_
  rw [← coe_toReal_thresholdLawHardInf hb, EReal.coe_le_coe_iff]
  -- a large radius with a larger value
  obtain ⟨R, hR, H⟩ := exists_forall_ge_thresholdLawHardFunctional_zero hν2
    (integral_nonneg fun t => sq_nonneg (max t 0) : 0 ≤ ∫ t, max t 0 ^ 2 ∂ν)
    (thresholdLawHardInf ν ρ).toReal
  obtain ⟨a, b, ha, hb', hab, e⟩ : ρ' ∈ segment ℝ ρ (max R ρ') := by
    rw [segment_eq_Icc (h.trans (le_max_right _ _))]
    exact ⟨h, le_max_right _ _⟩
  have h1 := (convex_setOf_forall_le_thresholdLawHardFunctional hν2 hν 0 0
    (x := (ρ, _)) ⟨hρ, fun q hq hqρ => toReal_thresholdLawHardInf_le hb hq hqρ⟩
    (y := (max R ρ', _)) ⟨hR.trans_le (le_max_left _ _),
      fun q => H ν le_rfl hν le_rfl 0 q _ (le_max_left _ _)⟩
    ha hb' hab).2
  simp only [Prod.smul_mk, Prod.mk_add_mk, e, ← add_smul, hab, one_smul] at h1
  exact h1 q hq hqρ

/-- The set of the radii where the infimum is finite is open. -/
theorem isOpen_setOf_thresholdLawHardInf_ne_bot (hν : Integrable (fun t => max t 0 ^ 2) ν) :
    IsOpen {ρ | thresholdLawHardInf ν ρ ≠ ⊥} := by
  simp only [thresholdLawHardInf_ne_bot_iff hν]
  exact isOpen_lt (lipschitzWith_integral_integral_max_sq hν).continuous continuous_id

/-- **For a load less than two, the infimum is concave in the radius** where it is finite. -/
theorem concaveOn_toReal_thresholdLawHardInf (hν2 : ν.real univ < 2)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) :
    ConcaveOn ℝ {ρ | thresholdLawHardInf ν ρ ≠ ⊥} fun ρ => (thresholdLawHardInf ν ρ).toReal := by
  have hup : IsUpperSet {ρ | thresholdLawHardInf ν ρ ≠ ⊥} := fun ρ ρ' h hρ hb =>
    hρ (le_bot_iff.1 (hb ▸ monotone_thresholdLawHardInf hν2 hν h))
  refine ⟨hup.ordConnected.convex, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := hup.ordConnected.convex hx hy ha hb hab
  have hmem {ρ : ℝ} (h : thresholdLawHardInf ν ρ ≠ ⊥) : (ρ, (thresholdLawHardInf ν ρ).toReal) ∈
      {p : ℝ × ℝ | 0 < p.1 ∧ ∀ q, 0 ≤ q → q < p.1 → p.2 ≤ thresholdLawHardFunctional ν 0 0 q p.1} :=
    ⟨pos_of_thresholdLawHardInf_ne_bot h, fun q => toReal_thresholdLawHardInf_le h⟩
  rw [← EReal.coe_le_coe_iff, coe_toReal_thresholdLawHardInf hz]
  exact (le_thresholdLawHardInf_iff (pos_of_thresholdLawHardInf_ne_bot hz)).2 fun q hq hqz =>
    EReal.coe_le_coe_iff.2 ((convex_setOf_forall_le_thresholdLawHardFunctional hν2 hν 0 0
      (hmem hx) (hmem hy) ha hb hab).2 q hq hqz)

/-- The infimum is continuous in the radius where it is finite. -/
theorem continuousAt_thresholdLawHardInf_of_ne_bot (hν2 : ν.real univ < 2)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) {ρ : ℝ} (h : thresholdLawHardInf ν ρ ≠ ⊥) :
    ContinuousAt (thresholdLawHardInf ν) ρ := by
  have ho := isOpen_setOf_thresholdLawHardInf_ne_bot hν
  have h1 := ((concaveOn_toReal_thresholdLawHardInf hν2 hν).continuousOn ho).continuousAt
    (ho.mem_nhds h)
  refine (continuous_coe_real_ereal.continuousAt.comp h1).congr ?_
  filter_upwards [ho.mem_nhds h] with ρ' h'
  exact coe_toReal_thresholdLawHardInf h'

/-- **The infimum tends to `∞` with the radius**, for a load less than two. -/
theorem tendsto_thresholdLawHardInf_atTop (hν2 : ν.real univ < 2)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) :
    Tendsto (thresholdLawHardInf ν) atTop (𝓝 ⊤) := by
  refine EReal.tendsto_nhds_top_iff_real.2 fun b => ?_
  obtain ⟨R, hR, H⟩ := exists_forall_ge_thresholdLawHardFunctional_zero hν2
    (integral_nonneg fun t => sq_nonneg (max t 0) : 0 ≤ ∫ t, max t 0 ^ 2 ∂ν) (b + 1)
  filter_upwards [eventually_ge_atTop R] with ρ hρ
  refine (EReal.coe_lt_coe_iff.2 (lt_add_one b)).trans_le
    ((le_thresholdLawHardInf_iff (hR.trans_le hρ)).2 fun q hq hqρ => EReal.coe_le_coe_iff.2 ?_)
  exact H ν le_rfl hν le_rfl 0 q ρ hρ hq hqρ

/-- **For a load less than two, the infimum is strictly increasing in the radius** where it is
finite. -/
theorem thresholdLawHardInf_lt_of_lt (hν2 : ν.real univ < 2)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) {ρ ρ' : ℝ} (h : ρ < ρ')
    (hρ : thresholdLawHardInf ν ρ ≠ ⊥) : thresholdLawHardInf ν ρ < thresholdLawHardInf ν ρ' := by
  have hmono := monotone_thresholdLawHardInf hν2 hν
  refine (hmono h.le).lt_of_not_ge fun hge => ?_
  have hup {x : ℝ} (hx : ρ ≤ x) : thresholdLawHardInf ν x ≠ ⊥ := fun hb =>
    hρ (le_bot_iff.1 (hb ▸ hmono hx))
  -- a radius `R` with a larger value
  obtain ⟨R, hR, hρR⟩ := (((tendsto_thresholdLawHardInf_atTop hν2
    hν).eventually (lt_mem_nhds (thresholdLawHardInf_lt_top ν ρ'))).and
      (eventually_gt_atTop ρ')).exists
  obtain ⟨a, b, ha, hb, hab, e⟩ : ρ' ∈ openSegment ℝ ρ R := by
    rw [openSegment_eq_Ioo (h.trans hρR)]
    exact ⟨h, hρR⟩
  have h1 := (concaveOn_toReal_thresholdLawHardInf hν2 hν).2 (hup le_rfl)
    (hup (h.trans hρR).le) ha.le hb.le hab
  simp only [e] at h1
  rw [← coe_toReal_thresholdLawHardInf (hup h.le)] at hge hR
  rw [← coe_toReal_thresholdLawHardInf (hup le_rfl), EReal.coe_le_coe_iff] at hge
  rw [← coe_toReal_thresholdLawHardInf (hup (h.trans hρR).le), EReal.coe_lt_coe_iff] at hR
  have h2 := mul_le_mul_of_nonneg_left hge ha.le
  have h3 := mul_lt_mul_of_pos_left hR hb
  simp only [smul_eq_mul] at h1
  have h4 : (a + b) * (thresholdLawHardInf ν ρ').toReal = (thresholdLawHardInf ν ρ').toReal := by
    rw [hab, one_mul]
  linarith only [h1, h2, h3, h4]

end SpinGlasses
