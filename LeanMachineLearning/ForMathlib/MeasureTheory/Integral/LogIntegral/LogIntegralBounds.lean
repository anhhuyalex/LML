/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio

/-!
# The logarithm of the average of a bounded positive function

If `e^{-S} ≤ g ≤ e^S` then the average of `g` against a probability measure lies in
`[e^{-S}, e^S]`, so its logarithm is bounded by `S` in absolute value. For two functions `a`, `b`
with values in `[e^{-S}, e^S]`, `|∫ log a - ∫ log b| ≤ e^S ∫ |a - b|`.
-/

@[expose] public section

open MeasureTheory Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {G : Measure α} [IsProbabilityMeasure G] {g : α → ℝ}
  {S : ℝ}

/-- The average of a function with values in `[e^{-S}, e^S]` lies in `[e^{-S}, e^S]`. -/
theorem integral_mem_Icc_exp_of_bounds (h0 : ∀ a, exp (-S) ≤ g a) (hS : ∀ a, g a ≤ exp S)
    (hg : Integrable g G) : exp (-S) ≤ ∫ a, g a ∂G ∧ ∫ a, g a ∂G ≤ exp S := by
  constructor
  · calc exp (-S) = ∫ _a, exp (-S) ∂G := by simp
      _ ≤ ∫ a, g a ∂G := integral_mono (integrable_const _) hg h0
  · calc ∫ a, g a ∂G ≤ ∫ _a, exp S ∂G := integral_mono hg (integrable_const _) hS
      _ = exp S := by simp

/-- **The logarithm of the average of a function with values in `[e^{-S}, e^S]`** is at most `S`
in absolute value. -/
theorem abs_log_integral_le_of_bounds (h0 : ∀ a, exp (-S) ≤ g a) (hS : ∀ a, g a ≤ exp S)
    (hg : Integrable g G) : |log (∫ a, g a ∂G)| ≤ S := by
  have h := integral_mem_Icc_exp_of_bounds h0 hS hg
  exact abs_log_le_of_exp_neg_le_of_le_exp h.1 h.2

/-- **The mean logarithms of two functions with values in `[e^{-S}, e^S]`** differ by at most `e^S`
times the `L¹` distance of the functions. -/
theorem abs_integral_log_sub_integral_log_le {a b : α → ℝ} (ham : AEMeasurable a G)
    (hbm : AEMeasurable b G) (ha : ∀ x, exp (-S) ≤ a x ∧ a x ≤ exp S)
    (hb : ∀ x, exp (-S) ≤ b x ∧ b x ≤ exp S) :
    |∫ x, log (a x) ∂G - ∫ x, log (b x) ∂G| ≤ exp S * ∫ x, |a x - b x| ∂G := by
  have hlog : ∀ f : α → ℝ, AEMeasurable f G → (∀ x, exp (-S) ≤ f x ∧ f x ≤ exp S) →
      Integrable (fun x => log (f x)) G := fun f hfm hf =>
    .of_bound (measurable_log.comp_aemeasurable hfm).aestronglyMeasurable S
      (ae_of_all _ fun x => abs_log_le_of_exp_neg_le_of_le_exp (hf x).1 (hf x).2)
  have hint : ∀ f : α → ℝ, AEMeasurable f G → (∀ x, exp (-S) ≤ f x ∧ f x ≤ exp S) →
      Integrable f G := fun f hfm hf =>
    .of_bound hfm.aestronglyMeasurable (exp S)
      (ae_of_all _ fun x => abs_le.2 ⟨by linarith [(hf x).1, exp_pos S, exp_pos (-S)], (hf x).2⟩)
  rw [← integral_sub (hlog a ham ha) (hlog b hbm hb), ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun x => log (a x) - log (b x))
    (g := fun x => exp S * |a x - b x|) (((hint a ham ha).sub (hint b hbm hb)).abs.const_mul _)
    (ae_of_all _ fun x => abs_log_sub_log_le_exp_mul (ha x).1 (hb x).1)

end MeasureTheory
