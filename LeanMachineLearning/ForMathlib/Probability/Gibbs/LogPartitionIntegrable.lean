/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability of the free energy of a random energy with an integrable bound

## Main results

* `MeasureTheory.abs_log_integral_exp_le_abs_log_add`: the free energy of an energy bounded by `C`
  is at most `C` plus the absolute value of the logarithm of the total mass.
* `MeasureTheory.integrable_log_integral_exp_of_ae_abs_le`: if a random energy is bounded by an
  integrable function of the randomness, then its free energy is integrable.
-/

public section

namespace MeasureTheory

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {P : Measure Ω}
  {μ : Measure α} [IsFiniteMeasure μ]

/-- For a finite measure `μ ≠ 0` and an energy `f` with `|f| ≤ C` almost everywhere,
`|log ∫ exp f dμ| ≤ |log μ(univ)| + C`. -/
theorem abs_log_integral_exp_le_abs_log_add [NeZero μ] {f : α → ℝ} {C : ℝ}
    (hf : AEMeasurable f μ) (hC : ∀ᵐ a ∂μ, |f a| ≤ C) :
    |Real.log (∫ a, Real.exp (f a) ∂μ)| ≤ |Real.log (μ.real Set.univ)| + C :=
  sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans
    (abs_log_integral_exp_sub_log_measureReal_le hf hC))

/-- **A random energy with an integrable bound has an integrable free energy.** Let `E ω a` be
jointly measurable and `|E ω a| ≤ B ω` almost everywhere, with an integrable function `B`. Then
`ω ↦ log ∫ exp (E ω a) dμ(a)` is integrable for all finite measures. -/
theorem integrable_log_integral_exp_of_ae_abs_le [IsFiniteMeasure P] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {B : Ω → ℝ} (hB : Integrable B P)
    (h : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, |E ω a| ≤ B ω) :
    Integrable (fun ω => Real.log (∫ a, Real.exp (E ω a) ∂μ)) P := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  exact ((integrable_const |Real.log (μ.real Set.univ)|).add hB).mono'
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log.aestronglyMeasurable
    (h.mono fun ω hω => abs_log_integral_exp_le_abs_log_add
      (hE.comp measurable_prodMk_left).aemeasurable hω)

end MeasureTheory
