/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio

/-!
# Averages of bounded positive functions and of their logarithms

If `e^{-S} ≤ g ≤ e^S` then the average of `g` against a probability measure lies in
`[e^{-S}, e^S]`. For two functions `a`, `b` with values in `[e^{-S}, e^S]`,
`|∫ log a - ∫ log b| ≤ e^S ∫ |a - b|`. For a finite measure `G` and `m ≤ g ≤ M`, the difference
`log ∫ g - log G(univ)` is between `log m` and `log M`. The bound of the logarithm of the average of
`g = e^f` is `MeasureTheory.abs_log_integral_exp_le_of_ae_abs_le`.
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

omit [IsProbabilityMeasure G] in
/-- **The logarithm of the integral of a function between two positive constants** `m` and `M`. Its
difference from the logarithm of the total mass is between `log m` and `log M`. -/
theorem log_integral_sub_log_measureReal_univ_mem_Icc [IsFiniteMeasure G] [NeZero G]
    (hg : AEMeasurable g G) {m M : ℝ} (hm : 0 < m) (h : ∀ᵐ x ∂G, g x ∈ Set.Icc m M) :
    log (∫ x, g x ∂G) - log (G.real Set.univ) ∈ Set.Icc (log m) (log M) := by
  have hG : 0 < G.real Set.univ := measureReal_univ_pos
  have hi := Integrable.of_mem_Icc _ _ hg h
  have h2 := integral_mono_ae (integrable_const _) hi (h.mono fun _ hx => hx.1)
  have h3 := integral_mono_ae hi (integrable_const _) (h.mono fun _ hx => hx.2)
  rw [integral_const, smul_eq_mul, mul_comm] at h2
  rw [integral_const, smul_eq_mul, mul_comm (G.real Set.univ)] at h3
  have h0 := (mul_pos hm hG).trans_le h2
  rw [← log_div h0.ne' hG.ne']
  exact ⟨log_le_log hm ((le_div_iff₀ hG).2 h2), log_le_log (div_pos h0 hG) ((div_le_iff₀ hG).2 h3)⟩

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
