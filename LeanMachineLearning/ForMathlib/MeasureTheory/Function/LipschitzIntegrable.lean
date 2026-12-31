/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lipschitz functions of integrable functions

A Lipschitz function grows at most linearly, so for a finite measure its composition with an
integrable function is integrable. Mathlib has `LipschitzWith.comp_memLp` for Lipschitz functions
that vanish at `0`, where the measure can be infinite.

On a pseudometric space the same holds when the distance to a point is integrable
(`LipschitzWith.integrable_of_integrable_dist`). For a probability measure the mean of the
function is then within `K ∫ d(x, x₀) dμ` of its value at `x₀`
(`LipschitzWith.norm_integral_sub_le_integral_dist`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace LipschitzWith

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {φ : E → F} {K : ℝ≥0}

/-- A `K`-Lipschitz function satisfies `‖φ z‖ ≤ ‖φ 0‖ + K ‖z‖`. -/
theorem norm_le_add_mul_norm (hφ : LipschitzWith K φ) (z : E) : ‖φ z‖ ≤ ‖φ 0‖ + K * ‖z‖ := by
  have h := hφ.norm_sub_le z 0
  rw [sub_zero] at h
  calc ‖φ z‖ = ‖φ 0 + (φ z - φ 0)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl h)

/-- **Exponential moments of a Lipschitz function of a noisy point:** if `U` has the Lipschitz
constant `K` and `exp (|t| K ‖Z‖)` is integrable, then `exp (t U(x + Z))` is integrable for every
`x`. -/
theorem integrable_exp_mul_comp_add {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] {U : E → ℝ} {K : ℝ≥0} (hU : LipschitzWith K U) {Z : Ω → E} {t : ℝ}
    (hexp : Integrable (fun ω => Real.exp (|t| * K * ‖Z ω‖)) μ) (hZ : AEStronglyMeasurable Z μ)
    (x : E) : Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ := by
  have hc : Continuous fun z => Real.exp (t * U (x + z)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (hU.continuous.comp (continuous_const.add continuous_id)))
  refine (hexp.const_mul (Real.exp (t * U x))).mono' (hc.comp_aestronglyMeasurable hZ)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have h : |U (x + Z ω) - U x| ≤ K * ‖Z ω‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hU.dist_le_mul (x + Z ω) x
  have h2 : t * (U (x + Z ω) - U x) ≤ |t| * (K * ‖Z ω‖) := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg t))
  linarith

/-- A Lipschitz function of an integrable function is integrable for a finite measure. -/
theorem integrable_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (hφ : LipschitzWith K φ) {f : α → E} (hf : Integrable f μ) : Integrable (fun x => φ (f x)) μ :=
  ((integrable_const ‖φ 0‖).add (hf.norm.const_mul K)).mono'
    (hφ.continuous.comp_aestronglyMeasurable hf.1) (ae_of_all _ fun _ => hφ.norm_le_add_mul_norm _)

/-- A Lipschitz function of a function in `Lᵖ` is in `Lᵖ` for a finite measure. Unlike
`LipschitzWith.comp_memLp`, the function need not vanish at `0`. -/
theorem memLp_comp_of_isFiniteMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ENNReal} (hφ : LipschitzWith K φ) {f : α → E} (hf : MemLp f p μ) :
    MemLp (fun x => φ (f x)) p μ := by
  have h := (hφ.sub (LipschitzWith.const (φ 0))).comp_memLp (by simp) hf
  refine (h.add (memLp_const (φ 0))).ae_eq (ae_of_all _ fun x => ?_)
  simp

section PseudoMetric

variable {α : Type*} [MeasurableSpace α] [PseudoMetricSpace α] {μ : Measure α} {g : α → F}

/-- A Lipschitz function on a pseudometric space is integrable for a finite measure under which the
distance to a point is integrable. -/
theorem integrable_of_integrable_dist [IsFiniteMeasure μ] (hg : LipschitzWith K g)
    (hgm : AEStronglyMeasurable g μ) (x₀ : α) (hd : Integrable (fun x => dist x x₀) μ) :
    Integrable g μ :=
  ((integrable_const ‖g x₀‖).add (hd.const_mul K)).mono' hgm (ae_of_all _ fun x =>
    (norm_le_norm_add_norm_sub' (g x) (g x₀)).trans
      (add_le_add_right (by simpa only [dist_eq_norm] using hg.dist_le_mul x x₀) _))

/-- **The mean of a Lipschitz function against its value at a point:**
`‖∫ g dμ - g x₀‖ ≤ K ∫ d(x, x₀) dμ` for a probability measure `μ`. -/
theorem norm_integral_sub_le_integral_dist [NormedSpace ℝ F] [CompleteSpace F]
    [IsProbabilityMeasure μ] (hg : LipschitzWith K g) (hgm : AEStronglyMeasurable g μ) (x₀ : α)
    (hd : Integrable (fun x => dist x x₀) μ) :
    ‖∫ x, g x ∂μ - g x₀‖ ≤ K * ∫ x, dist x x₀ ∂μ := by
  have hi := hg.integrable_of_integrable_dist hgm x₀ hd
  rw [← integral_const_mul, ← one_smul ℝ (g x₀), ← probReal_univ (μ := μ), ← integral_const,
    ← integral_sub hi (integrable_const _)]
  exact norm_integral_le_of_norm_le (hd.const_mul K) (ae_of_all _ fun x => by
    simpa only [dist_eq_norm] using hg.dist_le_mul x x₀)

end PseudoMetric

end LipschitzWith
