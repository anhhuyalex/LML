/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.Variance

/-!
# The entropy integral of a set with polynomial or exponential covering numbers

If the covering numbers of a set satisfy `N(ε) ≤ C ε ^ (-p)` for `ε ≤ δ`, then
`∫₀^δ √(log N(ε)) dε ≤ δ √(log (C δ ^ (-p)) + p)`. The logarithm is nonnegative if the set is not
empty.

If `log N(ε) ≤ C ε ^ (-p)` with `p < 2`, then the integral is at most
`√C δ ^ (1 - p / 2) / (1 - p / 2)`.

## Main results

* `lintegral_sqrt_add_mul_log_div_le`:
  `∫₀^δ √(a + b log (c / ε)) dε ≤ δ √(a + b (log (c / δ) + 1))`.
* `intervalIntegrable_and_integral_sqrt_add_mul_log_div_le`: the same for the Bochner integral.
* `Metric.setLIntegral_sqrt_log_externalCoveringNumber_le_of_le_rpow`: the entropy integral.
* `Metric.setLIntegral_sqrt_log_externalCoveringNumber_le_of_log_le_rpow`: the case of exponential
  covering numbers.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Example 5.37.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

/-- **The integral of the square root of a logarithm** (Cauchy–Schwarz): for `a, b ≥ 0` and
`0 < δ ≤ c`, `∫₀^δ √(a + b log (c / ε)) dε ≤ δ √(a + b (log (c / δ) + 1))`. -/
theorem lintegral_sqrt_add_mul_log_div_le {a b c δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hc : δ ≤ c) :
    ∫⁻ ε in Ioc (0 : ℝ) δ, ENNReal.ofReal √(a + b * Real.log (c / ε)) ≤
      ENNReal.ofReal (δ * √(a + b * (Real.log (c / δ) + 1))) := by
  have hlog : IntegrableOn Real.log (Ioc (0 : ℝ) δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1 intervalIntegral.intervalIntegrable_log'
  have hlogint : ∫ ε in Ioc (0 : ℝ) δ, Real.log ε = δ * Real.log δ - δ := by
    rw [← intervalIntegral.integral_of_le hδ.le, integral_log]
    simp
  have hconst (r : ℝ) : IntegrableOn (fun _ ↦ r) (Ioc (0 : ℝ) δ) := integrableOn_const (by simp)
  set g : ℝ → ℝ := fun ε ↦ a + b * (Real.log c - Real.log ε) with hg
  have hi : IntegrableOn (fun ε ↦ b * (Real.log c - Real.log ε)) (Ioc (0 : ℝ) δ) :=
    ((hconst (Real.log c)).sub hlog).const_mul b
  have hgi : IntegrableOn g (Ioc (0 : ℝ) δ) := (hconst a).add hi
  have hmem : ∀ᵐ ε ∂volume.restrict (Ioc (0 : ℝ) δ), ε ∈ Ioc (0 : ℝ) δ :=
    ae_restrict_mem measurableSet_Ioc
  have hg0 : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) δ)] g := hmem.mono fun ε hε ↦
    add_nonneg ha (mul_nonneg hb (sub_nonneg.2 (Real.log_le_log hε.1 (hε.2.trans hc))))
  have hval : ∫ ε in Ioc (0 : ℝ) δ, g ε = δ * (a + b * (Real.log (c / δ) + 1)) := by
    rw [hg, integral_add (hconst a) hi, integral_const_mul]
    rw [integral_sub (hconst (Real.log c)) hlog, hlogint, Real.log_div (hδ.trans_le hc).ne' hδ.ne']
    simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hδ.le,
      sub_zero, smul_eq_mul]
    ring
  have hCS := integral_sqrt_mul_sqrt_le_of_integrable hgi (hconst 1) hg0
    (ae_of_all _ fun _ ↦ zero_le_one)
  simp only [Real.sqrt_one, mul_one, hval, integral_const, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le hδ.le, sub_zero, smul_eq_mul] at hCS
  calc _ = ∫⁻ ε in Ioc (0 : ℝ) δ, ENNReal.ofReal √(g ε) := lintegral_congr_ae (hmem.mono fun ε hε ↦
        by simp only [hg, Real.log_div (hδ.trans_le hc).ne' hε.1.ne'])
    _ = ENNReal.ofReal (∫ ε in Ioc (0 : ℝ) δ, √(g ε)) :=
        (ofReal_integral_eq_lintegral_ofReal
          (((memLp_two_sqrt_of_integrable hgi hg0)).integrable one_le_two)
          (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (hCS.trans_eq ?_)
        rw [Real.sqrt_mul hδ.le, mul_right_comm, Real.mul_self_sqrt hδ.le]

/-- The function `√(a + b log (c / ε))` is integrable on `(0, δ)`, and its integral is at most
`δ √(a + b (log (c / δ) + 1))`. -/
theorem intervalIntegrable_and_integral_sqrt_add_mul_log_div_le {a b c δ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hδ : 0 < δ) (hc : δ ≤ c) :
    IntervalIntegrable (fun ε ↦ √(a + b * Real.log (c / ε))) volume 0 δ ∧
      ∫ ε in (0 : ℝ)..δ, √(a + b * Real.log (c / ε)) ≤
        δ * √(a + b * (Real.log (c / δ) + 1)) := by
  have h := lintegral_sqrt_add_mul_log_div_le ha hb hδ hc
  have hm : AEStronglyMeasurable (fun ε ↦ √(a + b * Real.log (c / ε)))
      (volume.restrict (Ioc 0 δ)) := by
    have : Measurable fun ε ↦ Real.log (c / ε) := Real.measurable_log.comp (by fun_prop)
    exact (measurable_const.add (this.const_mul b)).sqrt.aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume.restrict (Ioc 0 δ)] fun ε ↦ √(a + b * Real.log (c / ε)) :=
    .of_forall fun _ ↦ Real.sqrt_nonneg _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).2
    ((lintegral_ofReal_ne_top_iff_integrable hm h0).1 (h.trans_lt ENNReal.ofReal_lt_top).ne), ?_⟩
  rw [intervalIntegral.integral_of_le hδ.le, integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

namespace Metric

variable {T : Type*} [PseudoEMetricSpace T] {A : Set T}

/-- **The entropy integral of a set with polynomial covering numbers**: if `A` is not empty and
`N(ε) ≤ C ε ^ (-p)` for `0 < ε ≤ δ`, then
`∫₀^δ √(log N(ε)) dε ≤ δ √(log (C δ ^ (-p)) + p)`. -/
theorem setLIntegral_sqrt_log_externalCoveringNumber_le_of_le_rpow (hA : A.Nonempty) {C p : ℝ}
    (hp : 0 ≤ p) {δ : ℝ≥0} (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ δ →
      (externalCoveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal (C * (ε : ℝ) ^ (-p))) :
    ∫⁻ ε in Ioc (0 : ℝ) δ,
        (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (δ * √(Real.log (C * (δ : ℝ) ^ (-p)) + p)) := by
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
  have hL0 : 0 ≤ L := by
    rw [hL, ← Real.log_rpow hδ', ← Real.log_mul hC.ne' (Real.rpow_pos_of_pos hδ' _).ne']
    exact Real.log_nonneg (h1 hδ le_rfl)
  refine (setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ ?_).trans
    ((lintegral_sqrt_add_mul_log_div_le hL0 hp hδ' le_rfl).trans_eq (by simp [hδ'.ne']))
  lift ε to ℝ≥0 using hε.1.le
  have hε0 : (0 : ℝ) < ε := hε.1
  have hlog : Real.log (C * (ε : ℝ) ^ (-p)) = L + p * Real.log (δ / ε) := by
    rw [hL, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hε0 _).ne', Real.log_rpow hε0,
      Real.log_div hδ'.ne' hε0.ne']
    ring
  rw [Real.toNNReal_coe, ← hlog, ← ENNReal.sqrt_log_ofReal (h1 hε.1 hε.2)]
  exact ENNReal.monotone_sqrt_log (h ε hε.1 hε.2)

/-- **The entropy integral of a set with exponential covering numbers:** if `log N(ε) ≤ C ε ^ (-p)`
for `0 < ε ≤ δ`, where `p < 2`, then `∫₀^δ √(log N(ε)) dε ≤ √C δ ^ (1 - p / 2) / (1 - p / 2)`. The
covering number is bounded by a natural number `m`. -/
theorem setLIntegral_sqrt_log_externalCoveringNumber_le_of_log_le_rpow {C p : ℝ} (hp : p < 2)
    (hC : 0 ≤ C) {δ : ℝ≥0} (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ δ → ∃ m : ℕ, 0 < m ∧
      externalCoveringNumber ε A ≤ (m : ℕ∞) ∧ Real.log m ≤ C * (ε : ℝ) ^ (-p)) :
    ∫⁻ ε in Ioc (0 : ℝ) δ,
        (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (√C * (δ : ℝ) ^ (1 - p / 2) / (1 - p / 2)) := by
  have hp1 : -1 < -(p / 2) := by linarith
  have hint : IntegrableOn (fun ε : ℝ => √C * ε ^ (-(p / 2))) (Ioc 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le δ.coe_nonneg).1
      (intervalIntegral.intervalIntegrable_rpow' hp1)).const_mul _
  have hval : ∫ ε in Ioc (0 : ℝ) δ, √C * ε ^ (-(p / 2)) =
      √C * (δ : ℝ) ^ (1 - p / 2) / (1 - p / 2) := by
    have h1 : -(p / 2) + 1 = 1 - p / 2 := by ring
    have h2 : (0 : ℝ) ^ (1 - p / 2) = 0 := Real.zero_rpow (by linarith)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le δ.coe_nonneg,
      integral_rpow (.inl hp1)]
    rw [h1, h2]
    ring
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
    fun ε hε => mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _))]
  refine setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_
  lift ε to ℝ≥0 using hε.1.le
  obtain ⟨m, hm0, hm, hlog⟩ := h ε hε.1 hε.2
  have hsqrt : √C * (ε : ℝ) ^ (-(p / 2)) = √(C * (ε : ℝ) ^ (-p)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow ((ε : ℝ) ^ (-p)), ← Real.rpow_mul ε.coe_nonneg]
    congr 2
    ring
  rw [Real.toNNReal_coe, hsqrt]
  exact log_rpow_le_ofReal_sqrt hm hm0 hlog

end Metric
