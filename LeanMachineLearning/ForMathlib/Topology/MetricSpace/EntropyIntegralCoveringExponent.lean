/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# The entropy integral of a set with polynomial covering numbers

If the covering numbers of a set satisfy `N(ε) ≤ C ε ^ (-p)` for `ε ≤ δ`, then
`∫₀^δ √(log N(ε)) dε ≤ δ (√(log (C δ ^ (-p))) + √p)`. The logarithm is nonnegative if the set is not
empty.

## Main results

* `lintegral_sqrt_log_div_le`: `∫₀^δ √(log (δ / ε)) dε ≤ δ`.
* `Metric.setLIntegral_sqrt_log_externalCoveringNumber_le_of_le_rpow`: the entropy integral.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Example 5.37.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

/-- `∫₀^δ √(log (δ / ε)) dε ≤ δ`. -/
theorem lintegral_sqrt_log_div_le (δ : ℝ≥0) :
    ∫⁻ ε in Ioc (0 : ℝ) δ, ENNReal.ofReal √(Real.log (δ / ε)) ≤ δ := by
  rcases eq_zero_or_pos δ with rfl | hδ
  · simp
  have hδ' : (0 : ℝ) < δ := hδ
  have hint : IntervalIntegrable (fun ε : ℝ ↦ (1 + (Real.log δ - Real.log ε)) / 2) volume 0 δ :=
    ((intervalIntegrable_const (c := (1 : ℝ))).add
      (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')).div_const 2
  calc _ ≤ ∫⁻ ε in Ioc (0 : ℝ) δ, ENNReal.ofReal ((1 + (Real.log δ - Real.log ε)) / 2) := by
        refine setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ ENNReal.ofReal_le_ofReal ?_
        rw [Real.log_div hδ'.ne' hε.1.ne']
        have h0 : 0 ≤ Real.log δ - Real.log ε := sub_nonneg.2 (Real.log_le_log hε.1 hε.2)
        refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
        linarith [sq_nonneg (Real.log δ - Real.log ε - 1),
          show ((1 + (Real.log δ - Real.log ε)) / 2) ^ 2 =
            (Real.log δ - Real.log ε - 1) ^ 2 / 4 + (Real.log δ - Real.log ε) by ring]
    _ = ENNReal.ofReal (∫ ε in Ioc (0 : ℝ) δ, (1 + (Real.log δ - Real.log ε)) / 2) := by
        refine (ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ'.le).1 hint) ?_).symm
        refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun ε hε ↦ ?_)
        have h0 : 0 ≤ Real.log δ - Real.log ε := sub_nonneg.2 (Real.log_le_log hε.1 hε.2)
        positivity
    _ = δ := by
        rw [← intervalIntegral.integral_of_le hδ'.le, intervalIntegral.integral_div,
          intervalIntegral.integral_add intervalIntegrable_const
            (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'),
          intervalIntegral.integral_sub intervalIntegrable_const
            intervalIntegral.intervalIntegrable_log']
        simp

namespace Metric

variable {T : Type*} [PseudoEMetricSpace T] {A : Set T}

/-- **The entropy integral of a set with polynomial covering numbers**: if `A` is not empty and
`N(ε) ≤ C ε ^ (-p)` for `0 < ε ≤ δ`, then
`∫₀^δ √(log N(ε)) dε ≤ δ (√(log (C δ ^ (-p))) + √p)`. -/
theorem setLIntegral_sqrt_log_externalCoveringNumber_le_of_le_rpow (hA : A.Nonempty) {C p : ℝ}
    (hp : 0 ≤ p) {δ : ℝ≥0} (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ δ →
      (externalCoveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal (C * (ε : ℝ) ^ (-p))) :
    ∫⁻ ε in Ioc (0 : ℝ) δ,
        (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (δ * (√(Real.log (C * (δ : ℝ) ^ (-p))) + √p)) := by
  rcases eq_zero_or_pos δ with rfl | hδ
  · simp
  have hδ' : (0 : ℝ) < δ := hδ
  have h1 {ε : ℝ≥0} (hε : 0 < ε) (hεδ : ε ≤ δ) : 1 ≤ C * (ε : ℝ) ^ (-p) := by
    refine ENNReal.one_le_ofReal.1 (le_trans ?_ (h ε hε hεδ))
    exact_mod_cast Order.one_le_iff_pos.2 (externalCoveringNumber_pos_iff.2 hA)
  have hC : 0 < C := by
    have := h1 hδ le_rfl
    by_contra hC
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.rpow_nonneg hδ'.le (-p))]
  set L := Real.log (C * (δ : ℝ) ^ (-p)) with hL
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hδ' _).ne', Real.log_rpow hδ'] at hL
  calc _ ≤ ∫⁻ ε in Ioc (0 : ℝ) δ,
        (ENNReal.ofReal √L + ENNReal.ofReal √p * ENNReal.ofReal √(Real.log (δ / ε))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ ?_
        lift ε to ℝ≥0 using hε.1.le
        have hε0 : (0 : ℝ) < ε := hε.1
        have hle := h1 (ε := ε) hε.1 hε.2
        have hlog : Real.log (C * (ε : ℝ) ^ (-p)) = L + p * Real.log (δ / ε) := by
          rw [hL, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hε0 _).ne', Real.log_rpow hε0,
            Real.log_div hδ'.ne' hε0.ne']
          ring
        have hN : (ENNReal.log (externalCoveringNumber ε A : ℝ≥0∞)).toENNReal ≤
            ENNReal.ofReal (Real.log (C * (ε : ℝ) ^ (-p))) := by
          rw [← EReal.real_coe_toENNReal, ← ENNReal.log_ofReal_of_pos (by linarith)]
          exact EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (h ε hε.1 hε.2))
        rw [Real.toNNReal_coe, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity), ← Real.sqrt_mul hp]
        refine (ENNReal.rpow_le_rpow hN (by norm_num)).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.log_nonneg hle) (by norm_num), ← one_div,
          ← Real.sqrt_eq_rpow, hlog]
        exact ENNReal.ofReal_le_ofReal (Real.sqrt_add_le_add_sqrt _ _)
    _ = ENNReal.ofReal √L * δ +
        ENNReal.ofReal √p * ∫⁻ ε in Ioc (0 : ℝ) δ, ENNReal.ofReal √(Real.log (δ / ε)) := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp
    _ ≤ ENNReal.ofReal √L * δ + ENNReal.ofReal √p * δ := by
        gcongr
        exact lintegral_sqrt_log_div_le δ
    _ = _ := by
        rw [ENNReal.ofReal_mul hδ'.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
        ring

end Metric
