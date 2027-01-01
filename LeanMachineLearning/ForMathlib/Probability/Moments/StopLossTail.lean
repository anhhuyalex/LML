/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Comparison of tails by stop-loss transforms

The function `a ↦ E (X - a)⁺` is the stop-loss transform of `X`. If the transform of `X` is at most
that of `Y`, then an exponential tail bound for `Y` passes to `X`, with an additional factor `e`.
The proof uses Markov's inequality for `(X - a)⁺` with `a = t - 1 / b`, and the layer cake formula
for `(Y - a)⁺`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.24.
* D. Panchenko, *Symmetrization approach to concentration inequalities for empirical processes*,
  Annals of Probability 31 (2003), 2068-2081.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

/-- **Panchenko's comparison of tails.** If `E (X - a)⁺ ≤ E (Y - a)⁺` for all `a`, and
`P (Y ≥ t) ≤ K exp (-b t)` for all `t ≥ 0`, where `K ≥ 1` and `b > 0`, then
`P (X ≥ t) ≤ K exp (1 - b t)` for all real `t`. The means of the positive parts may be infinite. -/
theorem measure_ge_le_mul_exp_of_lintegral_sub_le {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'} [IsZeroOrProbabilityMeasure μ]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν) {K b : ℝ}
    (hK : 1 ≤ K) (hb : 0 < b)
    (h : ∀ a, ∫⁻ ω, ENNReal.ofReal (X ω - a) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (Y ω - a) ∂ν)
    (htail : ∀ t, 0 ≤ t → ν {ω | t ≤ Y ω} ≤ ENNReal.ofReal (K * exp (-(b * t)))) (t : ℝ) :
    μ {ω | t ≤ X ω} ≤ ENNReal.ofReal (K * exp (1 - b * t)) := by
  rcases le_or_gt (b * t) 1 with ht | ht
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hK
      (one_le_exp (sub_nonneg.2 ht)))
  set a := t - b⁻¹ with ha
  have ha0 : 0 < a := by rwa [ha, sub_pos, inv_lt_iff_one_lt_mul₀' hb]
  have h1 : ENNReal.ofReal b⁻¹ * μ {ω | t ≤ X ω} ≤ ∫⁻ ω, ENNReal.ofReal (X ω - a) ∂μ := by
    have hsub : {ω | t ≤ X ω} ⊆ {ω | ENNReal.ofReal b⁻¹ ≤ ENNReal.ofReal (X ω - a)} :=
      fun ω (hω : t ≤ X ω) ↦ ENNReal.ofReal_le_ofReal (by rw [ha]; linarith)
    grw [hsub]
    exact mul_meas_ge_le_lintegral₀ (hX.sub_const a).ennreal_ofReal _
  have h2 : ∫⁻ ω, ENNReal.ofReal (Y ω - a) ∂ν ≤ ENNReal.ofReal (K * exp (-(b * a)) * b⁻¹) := by
    have hi : IntegrableOn (fun u ↦ K * exp (-(b * a)) * exp (-b * u)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) 0).const_mul _
    have h3 : ∫ u in Ioi (0 : ℝ), K * exp (-(b * a)) * exp (-b * u) =
        K * exp (-(b * a)) * b⁻¹ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hb)]
      simp [neg_div_neg_eq]
    rw [← h3, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u ↦ by positivity)]
    calc ∫⁻ ω, ENNReal.ofReal (Y ω - a) ∂ν = ∫⁻ ω, ENNReal.ofReal (max (Y ω - a) 0) ∂ν := by
          simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, sup_of_le_left]
      _ = ∫⁻ u in Ioi 0, ν {ω | u ≤ max (Y ω - a) 0} :=
          lintegral_eq_lintegral_meas_le ν (ae_of_all _ fun ω ↦ le_max_right _ _)
            ((hY.sub_const a).max aemeasurable_const)
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
    refine le_trans (measure_mono fun ω hω ↦ ?_) ((htail (a + u) (add_pos ha0 hu).le).trans_eq ?_)
    · have := (le_max_iff.1 (hω : u ≤ max (Y ω - a) 0)).resolve_right (not_le.2 (mem_Ioi.1 hu))
      exact (le_sub_iff_add_le'.1 this)
    · rw [mul_assoc, ← exp_add]
      ring_nf
  have h4 := (h1.trans (h a)).trans h2
  rw [mul_comm (K * _), ENNReal.ofReal_mul (inv_pos.2 hb).le] at h4
  refine ((ENNReal.mul_le_mul_iff_right (by simpa using hb) ENNReal.ofReal_ne_top).1 h4).trans_eq ?_
  rw [ha, mul_sub, mul_inv_cancel₀ hb.ne', neg_sub]

end ProbabilityTheory
