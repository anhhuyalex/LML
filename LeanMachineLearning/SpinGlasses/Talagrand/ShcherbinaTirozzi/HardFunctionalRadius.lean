/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.HalfLine
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogConcaveSublevel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogConcaveCoordinateMoment
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalConvexity
import TauCeti.Probability.Distributions.Gaussian.PrekopaLeindler

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalThresholdLaw

/-!
# A larger radius for the functional of hard constraints

Let `Φ q ρ` be the replica-symmetric functional of hard constraints with the law `ν` of thresholds,
and let `v = ρ - q`. For steep penalties the functional is known to be close to `Φ` only if `v` is
bounded away from zero. This file shows that, for a load less than two, a lower bound for `Φ q ρ` at
all overlaps with `ρ - q ≥ v₀` gives almost the same lower bound at all overlaps, at a radius which
is slightly larger than `ρ`.

For a load less than one the radius can be kept, by convexity in `1 / v`. From load one on, the
functional is convex in `1 / v` only after a multiple of `log v` is added, and this argument fails.
We do not know whether the change of the radius is necessary. The functional is compared with the
one for thresholds zero:

`Φ_ν(q, ρ) / r + (1 - 1 / r) Φ_0(q, ρ) ≤ Φ_ν(r² q, r² ρ) + κ (r² - 1) ρ` for `r ≥ 1`.

It follows from the concavity of the logarithm of the Gaussian tail in the threshold. For a load
less than two, `Φ_0` grows linearly in `1 / v`. By convexity in `1 / v`, `Φ_ν` decreases at most
with a small slope below its lower bound. We found no source for this argument.

## Main results

* `SpinGlasses.concaveOn_rowHard_threshold`: the term of one constraint is concave in the threshold.
* `SpinGlasses.inv_mul_thresholdLawHardFunctional_add_le`: the comparison with thresholds zero.
* `SpinGlasses.exists_forall_sub_le_thresholdLawHardFunctional_of_gap`: the lower bound at a larger
  radius.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- The mean logarithm of the Gaussian tail is concave in the threshold. -/
theorem concaveOn_rowHard_threshold (q v : ℝ) : ConcaveOn ℝ univ fun t => rowHard[t, q, v] := by
  have h := concaveOn_log_measureReal_Ici fun _ h0 h1 =>
    TauCeti.Probability.hasPrekopaLeindler_gaussianReal 0 1 h0 h1
  simp only [measureReal_gaussianReal_Ici_pos, ofPred_true] at h
  refine integral_concaveOn_of_integrand_ae convex_univ (ae_of_all _ fun z => ?_)
    fun t _ => integrable_log_gaussianTail t q v
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine (h.2 (mem_univ _) (mem_univ _) ha hb hab).trans_eq ?_
  congr 3
  simp only [smul_eq_mul]
  linear_combination (-(√q * z) / √v) * hab

/-- Scaling of the two variances is a scaling of the threshold. -/
theorem rowHard_sq_mul (t q v : ℝ) {r : ℝ} (hr : 0 < r) :
    rowHard[t, (r ^ 2 * q), (r ^ 2 * v)] = rowHard[(r⁻¹ * t), q, v] := by
  simp only [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  congr 3
  rw [show t - r * √q * z = r * (r⁻¹ * t - √q * z) by field_simp, mul_div_mul_left _ _ hr.ne']

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- **Comparison with the thresholds zero at a larger radius.** For `r ≥ 1` the average of the
functional at `(q, ρ)` and of the functional of thresholds zero, with weights `1 / r` and
`1 - 1 / r`, is at most the functional at `(r² q, r² ρ)`, up to the change of the confinement. -/
theorem inv_mul_thresholdLawHardFunctional_add_le (hν : Integrable (fun t => max t 0 ^ 2) ν)
    (κ h : ℝ) {q ρ r : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) (hr : 1 ≤ r) :
    r⁻¹ * thresholdLawHardFunctional ν κ h q ρ +
        (1 - r⁻¹) * thresholdLawHardFunctional (ν univ • Measure.dirac 0) κ h q ρ ≤
      thresholdLawHardFunctional ν κ h (r ^ 2 * q) (r ^ 2 * ρ) + κ * (r ^ 2 - 1) * ρ := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have h1 : r⁻¹ * ∫ t, rowHard[t, q, (ρ - q)] ∂ν +
      (1 - r⁻¹) * (ν.real univ * rowHard[0, q, (ρ - q)]) ≤
        ∫ t, rowHard[t, (r ^ 2 * q), (r ^ 2 * (ρ - q))] ∂ν := by
    have hi := integrable_integral_log_gaussianTail hν hq hv
    rw [← integral_const_mul, mul_left_comm, ← smul_eq_mul (ν.real univ), ← integral_const,
      ← integral_add (hi.const_mul _) (integrable_const _)]
    refine integral_mono ((hi.const_mul _).add (integrable_const _))
      (integrable_integral_log_gaussianTail hν (by positivity) (by positivity)) fun t => ?_
    have h := (concaveOn_rowHard_threshold q (ρ - q)).2 (mem_univ t) (mem_univ 0)
      (inv_nonneg.2 hr0.le) (sub_nonneg.2 (inv_le_one_of_one_le₀ hr)) (add_sub_cancel _ _)
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    dsimp only
    rwa [rowHard_sq_mul t q _ hr0]
  have h2 : Real.log (ρ - q) ≤ Real.log (r ^ 2 * (ρ - q)) :=
    Real.log_le_log hv (le_mul_of_one_le_left hv.le hr2)
  have h3 : h ^ 2 * (ρ - q) ≤ h ^ 2 * (r ^ 2 * (ρ - q)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv.le hr2) (sq_nonneg h)
  have e : r ^ 2 * q / (2 * (r ^ 2 * (ρ - q))) = q / (2 * (ρ - q)) := by field_simp
  simp only [thresholdLawHardFunctional_def, ← mul_sub, e, integral_smul_measure, integral_dirac,
    smul_eq_mul]
  rw [← measureReal_def]
  linarith only [h1, h2, h3]

/-- **The functional of thresholds zero grows linearly in `1 / (ρ - q)`**, for a load less than
two. -/
private theorem exists_forall_div_sub_le_zero {a c₁ : ℝ} (ha : a < 2) (hc₁ : 0 < c₁) (κ₁ Q₁ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν.real univ ≤ a →
      ∀ κ h q ρ : ℝ, 0 ≤ κ → κ ≤ κ₁ → ρ ∈ Icc c₁ Q₁ → 0 ≤ q → q < ρ →
        c / (ρ - q) - C ≤ thresholdLawHardFunctional (ν univ • Measure.dirac 0) κ h q ρ := by
  obtain ⟨c, b, C, hc, -, hC, H⟩ := exists_forall_le_thresholdLawHardFunctional ha
  refine ⟨c * c₁ / 2, |κ₁ * Q₁| + C + |Real.log (c * c₁)|, by positivity, by positivity,
    fun ν _ hν κ h q ρ hκ hκ' hρ hq hqρ => ?_⟩
  have hfin : IsFiniteMeasure (ν univ • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ (measure_ne_top ν _)
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  have h1 := H 0 (ν univ • Measure.dirac 0) (by simpa [measureReal_def] using hν)
    ((integrable_dirac (by simp)).smul_measure (measure_ne_top ν _)) (by simp) κ κ₁ h q ρ hκ' hq hqρ
  have h2 := half_add_log_le_div_add_log (by positivity : 0 < c * c₁ / 2) hv
  rw [mul_div_cancel₀ _ two_ne_zero] at h2
  have h3 : 2 * (c * c₁ / 2 / (ρ - q)) ≤ (c * ρ - b * 0) / (ρ - q) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hρ.1 hc.le]) hv.le
  have h4 : κ₁ * ρ ≤ κ₁ * Q₁ := mul_le_mul_of_nonneg_left hρ.2 (hκ.trans hκ')
  linarith only [h1, h2, h3, h4, le_abs_self (κ₁ * Q₁), neg_abs_le (Real.log (c * c₁)),
    abs_nonneg (Real.log (c * c₁))]

omit [IsFiniteMeasure ν] in
/-- At the overlap zero the functional is bounded above. -/
private theorem thresholdLawHardFunctional_zero_overlap_le {κ h h₀ ρ Q₁ : ℝ} (hκ : 0 ≤ κ)
    (hh : |h| ≤ h₀) (hρ : 0 < ρ) (hρQ : ρ ≤ Q₁) :
    thresholdLawHardFunctional ν κ h 0 ρ ≤ |Real.log Q₁| / 2 + h₀ ^ 2 * |Q₁| / 2 := by
  have h1 : ∫ t, rowHard[t, 0, ρ] ∂ν ≤ 0 :=
    integral_nonpos fun t => integral_log_gaussianTail_nonpos t 0 ρ
  have h2 := Real.log_le_log hρ hρQ
  have h3 : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (by linarith [neg_abs_le h]) ((le_abs_self h).trans hh)
  have h4 := mul_le_mul h3 (hρQ.trans (le_abs_self Q₁)) hρ.le (sq_nonneg h₀)
  simp only [thresholdLawHardFunctional_def, sub_zero, zero_div]
  linarith only [h1, h2, h4, le_abs_self (Real.log Q₁), mul_nonneg hκ hρ.le]

/-- **The functional falls slowly below a lower bound.** For every `δ > 0` there is `v₀ > 0` such
that a lower bound `m ≥ -C` at the overlaps with `ρ - q ≥ v₀` gives the lower bound
`m - δ / (ρ - q)` at all overlaps. This holds for every load. -/
private theorem exists_forall_sub_div_le {a c₁ Q₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ) (C h₀ : ℝ) :
    ∃ v₀, 0 < v₀ ∧ v₀ ≤ c₁ ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν.real univ ≤ a →
      Integrable (fun t => max t 0 ^ 2) ν → ∀ κ h ρ m : ℝ, 0 ≤ κ → |h| ≤ h₀ → ρ ∈ Icc c₁ Q₁ →
      -C ≤ m → (∀ q, 0 ≤ q → v₀ ≤ ρ - q → m ≤ thresholdLawHardFunctional ν κ h q ρ) →
      ∀ q, 0 ≤ q → q < ρ → m - δ / (ρ - q) ≤ thresholdLawHardFunctional ν κ h q ρ := by
  set b := (max a 1 - 1) / 2 with hb'
  have hb : 0 ≤ b := by rw [hb']; linarith only [le_max_right a 1]
  set A := |Real.log Q₁| / 2 + h₀ ^ 2 * |Q₁| / 2
  obtain ⟨S, hS, hS₁⟩ : ∃ S : ℝ, A + C + δ / c₁ + b * Real.log Q₁ + b * Real.log S ≤ δ * S ∧
      1 / c₁ < S := by
    have h1 : ∀ᶠ S : ℝ in atTop, b * Real.log S ≤ δ / 2 * S := by
      have := (Real.isLittleO_log_id_atTop.const_mul_left b).bound (half_pos hδ)
      filter_upwards [this, eventually_ge_atTop 0] with S h h0
      rw [id, Real.norm_of_nonneg h0] at h
      exact (le_abs_self _).trans h
    obtain ⟨S, h1, h2, h3⟩ := (h1.and ((eventually_ge_atTop
      ((A + C + δ / c₁ + b * Real.log Q₁) / (δ / 2))).and (eventually_gt_atTop (1 / c₁)))).exists
    rw [div_le_iff₀ (half_pos hδ)] at h2
    exact ⟨S, by linarith only [h1, h2], h3⟩
  have hS0 : 0 < S := (one_div_pos.2 hc₁).trans hS₁
  refine ⟨S⁻¹, inv_pos.2 hS0, inv_le_of_inv_le₀ hc₁ (by simpa using hS₁.le),
    fun ν _ hνa hν κ h ρ m hκ hh hρ hm H q hq hqρ => ?_⟩
  have hρ0 : 0 < ρ := hc₁.trans_le hρ.1
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  rcases le_or_gt S⁻¹ (ρ - q) with hgap | hgap
  · exact (sub_le_self _ (by positivity)).trans (H q hq hgap)
  have hρS : ρ⁻¹ < S := ((inv_le_inv₀ hρ0 hc₁).2 hρ.1).trans_lt (by simpa using hS₁)
  have hconv : ConvexOn ℝ (Ici ρ⁻¹) fun s =>
      thresholdLawHardFunctional ν κ h (ρ - s⁻¹) ρ - b * Real.log s :=
    (convexOn_thresholdLawHardFunctional_line (hνa.trans (le_max_left a 1)) hν κ h hρ0).congr
      fun s _ => by rw [hb']; ring
  have h1 := hconv.sub_mul_le_of_sub_mul_log (s := (ρ - q)⁻¹) (m := m) (δ := δ) hb
    (inv_pos.2 hρ0) hρS (by
      have h2 : thresholdLawHardFunctional ν κ h 0 ρ ≤ A :=
        thresholdLawHardFunctional_zero_overlap_le hκ hh hρ0 hρ.2
      have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log hρ0 hρ.2) hb
      have h4 : δ * ρ⁻¹ ≤ δ / c₁ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hδ.le hc₁ hρ.1
      rw [inv_inv, sub_self, div_inv_eq_mul, Real.log_mul hS0.ne' hρ0.ne']
      linarith only [h2, h3, h4, hS, hm])
    (H _ (sub_nonneg.2 (inv_le_of_inv_le₀ hρ0 hρS.le)) (sub_sub_cancel _ _).ge)
    ((le_inv_comm₀ hS0 hv).2 hgap.le)
  rw [inv_inv, sub_sub_cancel] at h1
  refine le_trans ?_ h1
  rw [div_eq_mul_inv]
  linarith only [mul_pos hδ hS0]

/-- **A lower bound at a slightly larger radius.** Let the load be at most `a < 2`, and let the
radius lie in `[c₁, Q₁]`, `c₁ > 0`. There are `r ≥ 1` and `v₀ > 0`, which depend only on the
parameters, on `C` and on `ε`, such that a lower bound `m ≥ -C` for the functional at the overlaps
with `ρ - q ≥ v₀` gives the lower bound `m - ε` at all overlaps for the radius `r² ρ`. -/
theorem exists_forall_sub_le_thresholdLawHardFunctional_of_gap {a c₁ Q₁ C ε : ℝ} (ha : a < 2)
    (hc₁ : 0 < c₁) (hε : 0 < ε) (κ₁ h₀ : ℝ) :
    ∃ r v₀ : ℝ, 1 ≤ r ∧ 0 < v₀ ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν.real univ ≤ a →
      Integrable (fun t => max t 0 ^ 2) ν → ∀ κ h ρ m : ℝ, 0 ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      ρ ∈ Icc c₁ Q₁ → -C ≤ m →
      (∀ q, 0 ≤ q → v₀ ≤ ρ - q → m ≤ thresholdLawHardFunctional ν κ h q ρ) →
      ∀ q, 0 ≤ q → q < r ^ 2 * ρ → m - ε ≤ thresholdLawHardFunctional ν κ h q (r ^ 2 * ρ) := by
  obtain ⟨c, C₂, hc, hC₂, hzero⟩ := exists_forall_div_sub_le_zero ha hc₁ κ₁ Q₁
  set A := |Real.log Q₁| / 2 + h₀ ^ 2 * |Q₁| / 2
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℝ, (1 - r⁻¹) * (A + C₂) + |κ₁| * (r ^ 2 - 1) * |Q₁| < ε ∧ 1 < r := by
    have hcont : ContinuousAt
        (fun r : ℝ => (1 - r⁻¹) * (A + C₂) + |κ₁| * (r ^ 2 - 1) * |Q₁|) 1 := by
      fun_prop (disch := norm_num)
    exact (((hcont.eventually_lt_const (by simpa using hε)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := one_pos.trans hr1
  have hw : 0 < 1 - r⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hr1)
  obtain ⟨v₀, hv₀, hv₀c, hgap⟩ := exists_forall_sub_div_le (a := a) (Q₁ := Q₁) hc₁
    (mul_pos hw hc) C h₀
  refine ⟨r, v₀, hr1.le, hv₀, fun ν _ hνa hν κ h ρ m hκ hκ' hh hρ hm H q' hq' hqρ' => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, q' = r ^ 2 * q := ⟨q' / r ^ 2, by field_simp⟩
  have hq : 0 ≤ q := nonneg_of_mul_nonneg_right hq' (by positivity)
  have hqρ : q < ρ := lt_of_mul_lt_mul_left hqρ' (by positivity)
  have hρ0 : 0 < ρ := hc₁.trans_le hρ.1
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  have h1 := inv_mul_thresholdLawHardFunctional_add_le hν κ h hq hqρ hr1.le
  have h2 := mul_le_mul_of_nonneg_left (hgap ν hνa hν κ h ρ m hκ hh hρ hm H q hq hqρ)
    (inv_nonneg.2 hr0.le)
  have h3 := mul_le_mul_of_nonneg_left (hzero ν hνa κ h q ρ hκ hκ' hρ hq hqρ) hw.le
  have hmA : m ≤ A := (H 0 le_rfl (by simpa using hv₀c.trans hρ.1)).trans
    (thresholdLawHardFunctional_zero_overlap_le hκ hh hρ0 hρ.2)
  have h4 := mul_le_mul_of_nonneg_left hmA hw.le
  have h5 : r⁻¹ * ((1 - r⁻¹) * c / (ρ - q)) ≤ (1 - r⁻¹) * (c / (ρ - q)) := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hr1.le)
  have h6 : κ * (r ^ 2 - 1) * ρ ≤ |κ₁| * (r ^ 2 - 1) * |Q₁| := by
    have : 0 ≤ r ^ 2 - 1 := sub_nonneg.2 (one_le_pow₀ hr1.le)
    gcongr
    · exact hκ'.trans (le_abs_self _)
    · exact hρ.2.trans (le_abs_self _)
  linarith only [h1, h2, h3, h4, h5, h6, hr]

end SpinGlasses
