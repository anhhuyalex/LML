/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A real integral as a function of two lower integrals

The Bochner integral of a measurable `g : β → ℝ` is `∫⁻ ofReal g - ∫⁻ ofReal (-g)` (read in `ℝ`)
when both are finite, and `0` otherwise. This expresses it as a *measurable function* of the two
`ℝ≥0∞`-valued integrals, which is what is needed to transport equalities in law.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Real

/-- The extended norm of a real number is the sum of its positive and negative parts. -/
theorem enorm_eq_ofReal_add_ofReal_neg (x : ℝ) :
    ‖x‖ₑ = ENNReal.ofReal x + ENNReal.ofReal (-x) := by
  rw [Real.enorm_eq_ofReal_abs]
  rcases le_total 0 x with h | h
  · simp [abs_of_nonneg h, ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 h)]
  · simp [abs_of_nonpos h, ENNReal.ofReal_eq_zero.2 h]

/-- The positive and negative parts of a real number recover it. -/
theorem toReal_ofReal_sub_toReal_ofReal_neg (x : ℝ) :
    (ENNReal.ofReal x).toReal - (ENNReal.ofReal (-x)).toReal = x := by
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring

end Real

namespace MeasureTheory

/-- The real-valued difference of two `ℝ≥0∞` numbers, `0` unless both are finite. -/
noncomputable def signedToReal (a b : ℝ≥0∞) : ℝ :=
  if a ≠ ∞ ∧ b ≠ ∞ then a.toReal - b.toReal else 0

/-- The defining formula of `signedToReal`, for rewriting. -/
theorem signedToReal_def (a b : ℝ≥0∞) :
    signedToReal a b = if a ≠ ∞ ∧ b ≠ ∞ then a.toReal - b.toReal else 0 := rfl

/-- An a.e. measurable real function is integrable iff its positive and negative parts have
finite lower integrals. -/
theorem integrable_iff_lintegral_ofReal_lt_top_of_aemeasurable {β : Type*} [MeasurableSpace β]
    {μ : Measure β} {g : β → ℝ} (hg : AEMeasurable g μ) :
    Integrable g μ ↔
      ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ∞ ∧ ∫⁻ x, ENNReal.ofReal (-g x) ∂μ < ∞ := by
  refine ⟨fun hi => ⟨(lintegral_mono fun a => Real.ofReal_le_enorm (g a)).trans_lt hi.2,
    (lintegral_mono fun a => (Real.ofReal_le_enorm (-g a)).trans_eq (enorm_neg _)).trans_lt hi.2⟩,
    fun ⟨hp, hn⟩ => ⟨hg.aestronglyMeasurable, ?_⟩⟩
  simp_rw [HasFiniteIntegral, Real.enorm_eq_ofReal_add_ofReal_neg]
  rw [lintegral_add_left' hg.ennreal_ofReal]
  exact ENNReal.add_lt_top.2 ⟨hp, hn⟩

/-- A measurable real function is integrable iff its positive and negative parts have finite
lower integrals. -/
theorem integrable_iff_lintegral_ofReal_lt_top {β : Type*} [MeasurableSpace β] {μ : Measure β}
    {g : β → ℝ} (hg : Measurable g) :
    Integrable g μ ↔
      ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ∞ ∧ ∫⁻ x, ENNReal.ofReal (-g x) ∂μ < ∞ :=
  integrable_iff_lintegral_ofReal_lt_top_of_aemeasurable hg.aemeasurable

/-- The Bochner integral of an a.e. measurable real function through its positive and negative
parts. -/
theorem integral_eq_signedToReal_lintegral_of_aemeasurable {β : Type*} [MeasurableSpace β]
    {μ : Measure β} {g : β → ℝ} (hg : AEMeasurable g μ) :
    ∫ x, g x ∂μ =
      signedToReal (∫⁻ x, ENNReal.ofReal (g x) ∂μ) (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) := by
  by_cases hi : Integrable g μ
  · obtain ⟨hp, hn⟩ := (integrable_iff_lintegral_ofReal_lt_top_of_aemeasurable hg).1 hi
    simp only [signedToReal, hp.ne, hn.ne, ne_eq, not_false_eq_true, and_self, ite_true]
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  · rw [integral_undef hi, signedToReal]
    refine (ite_eq_right_iff.2 fun ⟨hp, hn⟩ => ?_).symm
    exact (hi ((integrable_iff_lintegral_ofReal_lt_top_of_aemeasurable hg).2
      ⟨hp.lt_top, hn.lt_top⟩)).elim

/-- The Bochner integral of a measurable real function through its positive and negative parts. -/
theorem integral_eq_signedToReal_lintegral {β : Type*} [MeasurableSpace β] (μ : Measure β)
    {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂μ =
      signedToReal (∫⁻ x, ENNReal.ofReal (g x) ∂μ) (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) :=
  integral_eq_signedToReal_lintegral_of_aemeasurable hg.aemeasurable

/-- `signedToReal` is measurable. -/
theorem measurable_signedToReal : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ => signedToReal p.1 p.2 := by
  simp_rw [signedToReal_def]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact ((measurableSet_singleton ∞).compl.preimage measurable_fst).inter
    ((measurableSet_singleton ∞).compl.preimage measurable_snd)

end MeasureTheory
