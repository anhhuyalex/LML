/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralExp
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Elementary bounds on the logarithm of a finite sum of exponentials

This module contains uniform Lipschitz and absolute bounds on `log ∑ exp`:
* `abs_log_sum_exp_sub_le_of_forall`: `log ∑ exp (u + h)` is 1-Lipschitz for the supremum norm
  (the counting-measure case of `MeasureTheory.abs_log_integral_exp_sub_le`); in the `ℓ¹` form,
  `abs_log_sum_exp_sub_le`.
* `abs_log_sum_exp_le`: `|log ∑ exp (w + h)| ≤ |log ∑ exp h| + ∑ |w|`.
* `abs_log_sum_exp_sub_log_card_le`: `|log ∑ exp u - log (card α)| ≤ sup |u|`.
* `abs_log_sum_exp_le_of_forall`: bound on `|log ∑ exp u|` by `log (card α) + sup |u|`.
* `log_sum_exp_le_add_log_sum_sum_exp`: the finite-cover bound, comparing one energy with a finite
  family of energies.
-/

@[expose] public section

open Finset Real

variable {α : Type*} [Fintype α] [Nonempty α]

/-- **`log ∑ₐ exp (· + h)` is 1-Lipschitz for the sup norm:** if `|uₐ - vₐ| ≤ M` for all `a`, then
`|log ∑ₐ exp (uₐ + hₐ) - log ∑ₐ exp (vₐ + hₐ)| ≤ M`. -/
theorem abs_log_sum_exp_sub_le_of_forall (h u v : α → ℝ) {M : ℝ} (hM : ∀ a, |u a - v a| ≤ M) :
    |Real.log (∑ a, Real.exp (u a + h a)) - Real.log (∑ a, Real.exp (v a + h a))| ≤ M := by
  let _ : MeasurableSpace α := ⊤
  have := MeasureTheory.abs_log_integral_exp_sub_le (μ := .count) (f := fun a => u a + h a)
    (g := fun a => v a + h a) .of_finite .of_finite
    (MeasureTheory.ae_of_all _ fun a => by simpa using hM a)
  simpa using this

omit [Nonempty α] in
/-- **`log ∑ₐ exp (· + h)` is 1-Lipschitz** for the `ℓ¹` norm:
`|log ∑ₐ exp (uₐ + hₐ) - log ∑ₐ exp (vₐ + hₐ)| ≤ ∑ₐ |uₐ - vₐ|`. For an empty `α` both sides
are `0`. -/
theorem abs_log_sum_exp_sub_le (h u v : α → ℝ) :
    |Real.log (∑ a, Real.exp (u a + h a)) - Real.log (∑ a, Real.exp (v a + h a))| ≤
      ∑ a, |u a - v a| := by
  cases isEmpty_or_nonempty α
  · simp
  exact abs_log_sum_exp_sub_le_of_forall h u v fun a => Finset.single_le_sum
    (f := fun b => |u b - v b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

omit [Nonempty α] in
/-- `|log ∑ₐ exp (wₐ + hₐ)| ≤ |log ∑ₐ exp hₐ| + ∑ₐ |wₐ|`, for any finite `α`. -/
theorem abs_log_sum_exp_le (h w : α → ℝ) :
    |Real.log (∑ a, Real.exp (w a + h a))| ≤ |Real.log (∑ a, Real.exp (h a))| + ∑ a, |w a| := by
  have h₁ := abs_log_sum_exp_sub_le h w (fun _ => 0)
  simp only [zero_add, sub_zero] at h₁
  linarith [abs_sub_abs_le_abs_sub (Real.log (∑ a, Real.exp (w a + h a)))
    (Real.log (∑ a, Real.exp (h a)))]

/-- **`log ∑ₐ exp (uₐ)` is within `M` of `log (card α)`** when `|uₐ| ≤ M` for all `a`. -/
theorem abs_log_sum_exp_sub_log_card_le (u : α → ℝ) {M : ℝ} (hM : ∀ a, |u a| ≤ M) :
    |Real.log (∑ a, Real.exp (u a)) - Real.log (Fintype.card α)| ≤ M := by
  have h := abs_log_sum_exp_sub_le_of_forall (fun _ => 0) u (fun _ => 0) (by simpa using hM)
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- Bound on `|log ∑ₐ exp (uₐ)|` by `log (card α) + M` when `|uₐ| ≤ M` for all `a`. -/
theorem abs_log_sum_exp_le_of_forall (u : α → ℝ) {M : ℝ} (hM : ∀ a, |u a| ≤ M) :
    |Real.log (∑ a, Real.exp (u a))| ≤ Real.log (Fintype.card α) + M := by
  have h_tri := abs_le.mp (abs_log_sum_exp_sub_log_card_le u hM)
  have h1 : 1 ≤ (Fintype.card α : ℝ) := by
    have : 1 ≤ Fintype.card α := Fintype.card_pos
    exact_mod_cast this
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card α) := Real.log_nonneg h1
  rw [abs_le]
  constructor
  · linarith [h_tri.1, hlog_nonneg]
  · linarith [h_tri.2]

/-- **Finite-cover bound.** If every configuration `a` has an index `j` with `E a ≤ ε + T j a`,
then `log ∑ₐ exp (E a) ≤ ε + log ∑ⱼ ∑ₐ exp (T j a)`. -/
theorem log_sum_exp_le_add_log_sum_sum_exp {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : α → ℝ} {T : ι → α → ℝ} {ε : ℝ} (h : ∀ a, ∃ j, E a ≤ ε + T j a) :
    log (∑ a, exp (E a)) ≤ ε + log (∑ j, ∑ a, exp (T j a)) := by
  have hpos : (0 : ℝ) < ∑ j, ∑ a, exp (T j a) :=
    sum_pos (fun _ _ => sum_pos (fun _ _ => exp_pos _) univ_nonempty) univ_nonempty
  have hle : ∑ a, exp (E a) ≤ exp ε * ∑ j, ∑ a, exp (T j a) := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun a _ => ?_
    obtain ⟨j, hj⟩ := h a
    calc exp (E a) ≤ exp ε * exp (T j a) := by rw [← exp_add]; exact exp_le_exp.2 hj
      _ ≤ exp ε * ∑ j, exp (T j a) := mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun j => exp (T j a)) (fun _ _ => (exp_pos _).le) (mem_univ j))
          (exp_pos _).le
  calc log (∑ a, exp (E a)) ≤ log (exp ε * ∑ j, ∑ a, exp (T j a)) :=
        log_le_log (sum_pos (fun _ _ => exp_pos _) univ_nonempty) hle
    _ = _ := by rw [log_mul (exp_pos _).ne' hpos.ne', log_exp]

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Nonempty α] in
/-- The log-partition function of a finite measurable random energy is measurable. -/
theorem measurable_log_sum_exp {H : Ω → α → ℝ}
    (hmeas : ∀ a, Measurable fun ω => H ω a) (β : ℝ) :
    Measurable fun ω => Real.log (∑ a, Real.exp (β * H ω a)) :=
  (Finset.measurable_sum _ fun a _ => ((hmeas a).const_mul β).exp).log

omit [Nonempty α] in
/-- An integrable envelope for a finite random energy gives an integrable log-partition
function. The envelope may depend on the environment, for example through a Gaussian field. -/
theorem integrable_log_sum_exp_of_abs_le [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ) {B : Ω → ℝ} (hB : Integrable B μ)
    (hb : ∀ᵐ ω ∂μ, ∀ a, |E ω a| ≤ B ω) :
    Integrable (fun ω => Real.log (∑ a, Real.exp (E ω a))) μ := by
  cases isEmpty_or_nonempty α
  · simp
  refine ((integrable_const (Real.log (Fintype.card α))).add hB).mono'
    (Finset.aemeasurable_fun_sum _ fun a _ => (hE a).exp).log.aestronglyMeasurable ?_
  filter_upwards [hb] with ω hω
  simpa only [Real.norm_eq_abs, Pi.add_apply] using abs_log_sum_exp_le_of_forall (E ω) hω

/-- The expected log-partition function is within the expected energy envelope of `log card`.
This keeps an environment-dependent envelope rather than requiring a uniform constant. -/
theorem abs_integral_log_sum_exp_sub_log_card_le [IsProbabilityMeasure μ] {E : Ω → α → ℝ}
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ) {B : Ω → ℝ} (hB : Integrable B μ)
    (hb : ∀ᵐ ω ∂μ, ∀ a, |E ω a| ≤ B ω) :
    |(∫ ω, Real.log (∑ a, Real.exp (E ω a)) ∂μ) - Real.log (Fintype.card α)| ≤ ∫ ω, B ω ∂μ := by
  have hi := integrable_log_sum_exp_of_abs_le hE hB hb
  have hc : (∫ ω, Real.log (∑ a, Real.exp (E ω a)) ∂μ) - Real.log (Fintype.card α) =
      ∫ ω, Real.log (∑ a, Real.exp (E ω a)) - Real.log (Fintype.card α) ∂μ := by
    exact (integral_sub_const_of_isProbabilityMeasure μ _ _ hi).symm
  rw [hc, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB ?_
  filter_upwards [hb] with ω hω
  simpa only [Real.norm_eq_abs] using abs_log_sum_exp_sub_log_card_le (E ω) hω

/-- A uniform energy bound bounds the expected log-partition function's difference from
`log card` by the same constant. -/
theorem abs_integral_log_sum_exp_sub_log_card_le_const [IsProbabilityMeasure μ]
    {E : Ω → α → ℝ} (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ) {B : ℝ}
    (hb : ∀ ω a, |E ω a| ≤ B) :
    |(∫ ω, Real.log (∑ a, Real.exp (E ω a)) ∂μ) - Real.log (Fintype.card α)| ≤ B := by
  simpa using abs_integral_log_sum_exp_sub_log_card_le (μ := μ) hE (B := fun _ => B)
    (integrable_const B) (ae_of_all _ hb)

end MeasureTheory
