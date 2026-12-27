/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# An exponential tail bound gives exponential moments

If the measure of `{t ≤ Y}` is at most `C exp (-η t)` for all `t > 0`, then the integral of
`exp (c Y)` is at most `μ univ + C c / (η - c)` for `0 ≤ c < η`. If the tail bound is known for
large `t` only, then `exp (c Y)` is still integrable. The contrapositive gives lower bounds for the
tail at arbitrarily large `t` if `Y` has no exponential moment. For `Y = X ^ 2` a Gaussian tail of
`X` gives quadratic exponential moments.

## Main results

* `MeasureTheory.integral_exp_mul_le_of_measureReal_le`: the bound for the exponential moment.
* `MeasureTheory.integrable_exp_mul_of_eventually_measureReal_le`: its finiteness.
* `MeasureTheory.integral_exp_mul_sq_le_of_measureReal_abs_ge_le`: quadratic exponential moments.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.1 (b) and (d).
-/

public section

open Filter Set Real
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
  {b c η C : ℝ}

/-- The layer cake formula for `exp (c Y⁺) - 1`, combined with the tail bound. -/
private theorem lintegral_exp_mul_max_sub_one_le (hY : AEMeasurable Y μ) (hc : 0 ≤ c)
    (hcη : c < η) (h : ∀ t, 0 < t → μ.real {ω | t ≤ Y ω} ≤ C * exp (-(η * t))) :
    ∫⁻ ω, ENNReal.ofReal (exp (c * max (Y ω) 0) - 1) ∂μ ≤ ENNReal.ofReal (C * c / (η - c)) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (h 1 one_pos)) (exp_pos _)
  have hderiv (x : ℝ) : ∫ t in 0..x, c * exp (c * t) = exp (c * x) - 1 := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ exp (c * t)) (c * exp (c * t)) t := by
      simpa only [mul_one, mul_comm, id_eq] using ((hasDerivAt_id t).const_mul c).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, exp_zero]
  have hexp : IntegrableOn (fun t ↦ C * c * exp (-(η - c) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  simp only [← hderiv]
  rw [lintegral_comp_eq_lintegral_meas_le_mul μ (f := fun ω ↦ max (Y ω) 0)
    (ae_of_all _ fun ω ↦ le_max_right _ _)
    (hY.max aemeasurable_const) (fun t _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)
    (ae_of_all _ fun t ↦ by positivity)]
  calc ∫⁻ t in Ioi 0, μ {ω | t ≤ max (Y ω) 0} * ENNReal.ofReal (c * exp (c * t))
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (C * c * exp (-(η - c) * t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        simp only [le_max_iff, ht.not_ge, or_false]
        rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
        refine ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_right (h t ht) (by positivity)).trans_eq ?_)
        rw [show -(η - c) * t = -(η * t) + c * t by ring, exp_add]
        ring
    _ = ENNReal.ofReal (C * c / (η - c)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun t ↦ by positivity),
          integral_const_mul, integral_exp_mul_Ioi (by linarith)]
        rw [mul_zero, exp_zero]
        congr 1
        field

/-- **An exponential tail bound gives a bound for the exponential moments.** If the measure of
`{t ≤ Y}` is at most `C exp (-η t)` for all `t > 0`, then `exp (c Y)` is integrable for
`0 ≤ c < η` and its integral is at most `μ univ + C c / (η - c)`. -/
theorem integral_exp_mul_le_of_measureReal_le (hY : AEMeasurable Y μ) (hc : 0 ≤ c) (hcη : c < η)
    (h : ∀ t, 0 < t → μ.real {ω | t ≤ Y ω} ≤ C * exp (-(η * t))) :
    Integrable (fun ω ↦ exp (c * Y ω)) μ ∧
      ∫ ω, exp (c * Y ω) ∂μ ≤ μ.real univ + C * c / (η - c) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (h 1 one_pos)) (exp_pos _)
  have hle := lintegral_exp_mul_max_sub_one_le hY hc hcη h
  have h0 : 0 ≤ᵐ[μ] fun ω ↦ exp (c * max (Y ω) 0) - 1 :=
    ae_of_all _ fun ω ↦ sub_nonneg.2 (one_le_exp (mul_nonneg hc (le_max_right _ _)))
  have hm : AEStronglyMeasurable (fun ω ↦ exp (c * max (Y ω) 0) - 1) μ :=
    AEMeasurable.aestronglyMeasurable (by fun_prop)
  have hi : Integrable (fun ω ↦ exp (c * max (Y ω) 0) - 1) μ :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hi1 := (integrable_const (μ := μ) (1 : ℝ)).add hi
  have hY1 (ω : Ω) : exp (c * Y ω) ≤ 1 + (exp (c * max (Y ω) 0) - 1) := by
    rw [add_sub_cancel]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
  have hYi : Integrable (fun ω ↦ exp (c * Y ω)) μ :=
    hi1.mono' (AEMeasurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ω ↦ by
      rw [norm_of_nonneg (exp_pos _).le]
      exact hY1 ω)
  refine ⟨hYi, (integral_mono hYi hi1 hY1).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi, integral_const, smul_eq_mul, mul_one]
  gcongr
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg hC hc) (sub_pos.2 hcη).le) hle

/-- **An exponential tail bound gives exponential moments.** The tail bound is needed for large `t`
only. -/
theorem integrable_exp_mul_of_eventually_measureReal_le (hY : AEMeasurable Y μ)
    (hc : 0 ≤ c) (hcη : c < η) (h : ∀ᶠ t in atTop, μ.real {ω | t ≤ Y ω} ≤ C * exp (-(η * t))) :
    Integrable (fun ω ↦ exp (c * Y ω)) μ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  refine (integral_exp_mul_le_of_measureReal_le (C := max C (μ.real univ * exp (η * T))) hY hc hcη
    fun t _ ↦ ?_).1
  rcases le_total T t with ht | ht
  · exact (hT t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · calc μ.real {ω | t ≤ Y ω} ≤ μ.real univ * exp (η * T + -(η * t)) :=
          (measureReal_mono (subset_univ _)).trans (le_mul_of_one_le_right measureReal_nonneg
            (one_le_exp (by nlinarith)))
      _ ≤ _ := by
          rw [exp_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

/-- **A Gaussian tail bound gives quadratic exponential moments.** If the measure of `{t ≤ |X|}` is
at most `C exp (-b t²)` for all `t > 0`, then `exp (c X²)` is integrable for `0 ≤ c < b` and its
integral is at most `μ univ + C c / (b - c)`. -/
theorem integral_exp_mul_sq_le_of_measureReal_abs_ge_le (hX : AEMeasurable X μ) (hc : 0 ≤ c)
    (hcb : c < b) (h : ∀ t, 0 < t → μ.real {ω | t ≤ |X ω|} ≤ C * exp (-(b * t ^ 2))) :
    Integrable (fun ω ↦ exp (c * X ω ^ 2)) μ ∧
      ∫ ω, exp (c * X ω ^ 2) ∂μ ≤ μ.real univ + C * c / (b - c) := by
  refine integral_exp_mul_le_of_measureReal_le (hX.pow_const 2) hc hcb fun t ht ↦ ?_
  simpa only [sq_sqrt ht.le, sqrt_le_left (abs_nonneg _), sq_abs] using h _ (sqrt_pos.2 ht)

end MeasureTheory
