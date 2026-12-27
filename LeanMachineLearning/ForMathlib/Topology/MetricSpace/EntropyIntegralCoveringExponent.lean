/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.Variance

/-!
# The entropy integral of a set with polynomial covering numbers

If the covering numbers of a set satisfy `N(ε) ≤ C ε ^ (-p)` for `ε ≤ δ`, then
`∫₀^δ √(log N(ε)) dε ≤ δ √(log (C δ ^ (-p)) + p)`. The logarithm is nonnegative if the set is not
empty.

## Main results

* `lintegral_sqrt_add_mul_log_div_le`:
  `∫₀^δ √(a + b log (c / ε)) dε ≤ δ √(a + b (log (c / δ) + 1))`.
* `Metric.setLIntegral_sqrt_log_externalCoveringNumber_le_of_le_rpow`: the entropy integral.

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

end Metric
