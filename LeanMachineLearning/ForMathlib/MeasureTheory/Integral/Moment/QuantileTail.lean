/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Integrals from tail bounds in quantile form

Many tail bounds have the form `μ (h t < W) ≤ A exp (-t)` for all `t > 0`, with an explicit function
`h` such as `√(2 v t) + c t`. Such a bound gives `∫ W ∂μ ≤ A ∫ h t exp (-t) dt`, the integral over
`(0, ∞)`. Neither monotonicity nor continuity of `h` is needed, and `h` need not be inverted.

The proof compares the tails of `W` with those of `h` under the exponential law: if
`μ (s < W) = A exp (-r)` then `s < h t` for all `t > r`.

## Main results

* `MeasureTheory.lintegral_le_mul_lintegral_mul_exp_neg`: the bound in `[0, ∞]`.
* `MeasureTheory.integrable_and_integral_le_mul_integral_mul_exp_neg`: integrability and the bound
  for a finite measure.
-/

public section

open Real Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℝ} {h : ℝ → ℝ}

/-- The layer cake formula for the positive part of a function. -/
private theorem lintegral_ofReal_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {f : α → ℝ} (hf : AEMeasurable f ν) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν = ∫⁻ s in Ioi 0, ν {x | s < f x} := by
  have := lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun x ↦ le_max_right (f x) 0)
    (hf.max aemeasurable_const)
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero] at this
  rw [this]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  simp only [lt_max_iff, hs.not_gt, or_false]

/-- The mass that the exponential law gives to `(r, ∞)`. -/
private theorem withDensity_exp_neg_Ioi {r : ℝ} (hr : 0 ≤ r) :
    ((volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (exp (-t))) (Ioi r) =
      ENNReal.ofReal (exp (-r)) := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi r)
    (ae_of_all _ fun t ↦ (exp_pos _).le)
  rw [integral_exp_neg_Ioi] at h1
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi hr), ← h1]

/-- **Integrals from tail bounds in quantile form.** If `μ (h t < W) ≤ A exp (-t)` for all `t > 0`
and `μ (s < W) ≤ A` for all `s > 0`, then the integral of the positive part of `W` is at most `A`
times the integral of the positive part of `h` for the exponential law. -/
theorem lintegral_le_mul_lintegral_mul_exp_neg (hW : AEMeasurable W μ)
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) {A : ℝ≥0}
    (h0 : ∀ s, 0 < s → μ {x | s < W x} ≤ A)
    (htail : ∀ t, 0 < t → μ {x | h t < W x} ≤ A * ENNReal.ofReal (exp (-t))) :
    ∫⁻ x, ENNReal.ofReal (W x) ∂μ ≤
      A * ∫⁻ t in Ioi 0, ENNReal.ofReal (h t) * ENNReal.ofReal (exp (-t)) := by
  set ρ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (exp (-t))
  have hac : ρ ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have hρ : ∫⁻ t in Ioi 0, ENNReal.ofReal (h t) * ENNReal.ofReal (exp (-t)) =
      ∫⁻ t, ENNReal.ofReal (h t) ∂ρ :=
    (lintegral_congr fun t ↦ mul_comm _ _).trans
      (lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hh.ennreal_ofReal).symm
  rw [hρ, lintegral_ofReal_eq_lintegral_meas_lt μ hW,
    lintegral_ofReal_eq_lintegral_meas_lt ρ (hh.mono_ac hac),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hfin : μ {x | s < W x} ≠ ∞ := ((h0 s hs).trans_lt ENNReal.coe_lt_top).ne
  -- Write `μ (s < W) = A exp (-r)` with `r ≥ 0`, unless this number is zero.
  set m := (μ {x | s < W x}).toNNReal
  have hm : μ {x | s < W x} = m := (ENNReal.coe_toNNReal hfin).symm
  rcases eq_or_ne m 0 with hm0 | hm0
  · simp [hm, hm0]
  have hmA : m ≤ A := ENNReal.coe_le_coe.1 (hm ▸ h0 s hs)
  have hm' : (0 : ℝ) < m := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hm0)
  have hA : (0 : ℝ) < A := hm'.trans_le hmA
  have hAe (x : ℝ) : (A : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (A * x) := by
    rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_coe_nnreal]
  have hr : 0 ≤ -log (m / A) := by
    rw [Left.nonneg_neg_iff]
    exact log_nonpos (by positivity) ((div_le_one hA).2 hmA)
  have hsub : Ioi (-log (m / A)) ⊆ {t | s < h t} := by
    intro t (ht : -log (m / A) < t)
    by_contra hcon
    have h1 := (measure_mono (Set.ofPred_subset_ofPred.2 fun x (hx : s < W x) ↦
      (not_lt.1 hcon).trans_lt hx)).trans (htail t (hr.trans_lt ht))
    rw [hm, ← ENNReal.ofReal_coe_nnreal, hAe, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 := (log_le_iff_le_exp (by positivity)).2 ((div_le_iff₀' hA).2 h1)
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (measure_mono hsub))
  have hmr : (A : ℝ) * exp (- -log (m / A)) = m := by
    rw [neg_neg, exp_log (by positivity), mul_div_cancel₀ _ hA.ne']
  rw [withDensity_exp_neg_Ioi hr, hAe, hmr, ENNReal.ofReal_coe_nnreal]
  exact hm

/-- **Integrability and integrals from tail bounds in quantile form.** Let `W ≥ 0` almost everywhere
for a finite measure `μ`, with `μ (h t < W) ≤ A exp (-t)` for all `t > 0`, where `h ≥ 0` takes
arbitrarily small values. If `h t exp (-t)` is integrable on `(0, ∞)`, then `W` is integrable and
`∫ W ∂μ ≤ A ∫ h t exp (-t) dt`. -/
theorem integrable_and_integral_le_mul_integral_mul_exp_neg [IsFiniteMeasure μ]
    (hW : AEMeasurable W μ) (hW0 : 0 ≤ᵐ[μ] W) (hh0 : ∀ t, 0 < t → 0 ≤ h t)
    (hsmall : ∀ s, 0 < s → ∃ t, 0 < t ∧ h t ≤ s)
    (hint : IntegrableOn (fun t ↦ h t * exp (-t)) (Ioi 0)) {A : ℝ}
    (htail : ∀ t, 0 < t → μ.real {x | h t < W x} ≤ A * exp (-t)) :
    Integrable W μ ∧ ∫ x, W x ∂μ ≤ A * ∫ t in Ioi 0, h t * exp (-t) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (htail 1 one_pos))
    (exp_pos _)
  have hhm : AEMeasurable h (volume.restrict (Ioi 0)) := by
    refine (hint.aemeasurable.mul measurable_exp.aemeasurable).congr (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← exp_add, neg_add_cancel]
    simp only [exp_zero, mul_one]
  have htail' (t : ℝ) (ht : 0 < t) :
      μ {x | h t < W x} ≤ A.toNNReal * ENNReal.ofReal (exp (-t)) := by
    rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul hA, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail t ht)
  have key := lintegral_le_mul_lintegral_mul_exp_neg hW hhm (fun s hs ↦ by
    obtain ⟨t, ht, hts⟩ := hsmall s hs
    refine (measure_mono (Set.ofPred_subset_ofPred.2 fun x (hx : s < W x) ↦
      hts.trans_lt hx)).trans ((htail' t ht).trans ?_)
    refine mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 ?_))
    linarith) htail'
  have hrhs : ∫⁻ t in Ioi 0, ENNReal.ofReal (h t) * ENNReal.ofReal (exp (-t)) =
      ENNReal.ofReal (∫ t in Ioi 0, h t * exp (-t)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t ht ↦ mul_nonneg (hh0 t ht) (exp_pos _).le))]
    exact lintegral_congr fun t ↦ (ENNReal.ofReal_mul' (exp_pos _).le).symm
  rw [hrhs, ← ENNReal.ofReal, ← ENNReal.ofReal_mul hA] at key
  have hi : Integrable W μ :=
    ⟨hW.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hW0).2
      (key.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hW0 hW.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA (setIntegral_nonneg measurableSet_Ioi
    fun t ht ↦ mul_nonneg (hh0 t ht) (exp_pos _).le)) key

end MeasureTheory
