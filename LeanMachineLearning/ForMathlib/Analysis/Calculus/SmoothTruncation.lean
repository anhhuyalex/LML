/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Smooth truncations

The functions `T n x = (n + 1) arctan (x / (n + 1))` are smooth and bounded, their derivatives are
at most one, and they converge to the identity. A functional inequality for bounded smooth functions
is extended to unbounded functions by means of the compositions `T n ∘ f`, because the gradient of
`T n ∘ f` is at most the gradient of `f`.

## Main results

* `Real.exists_seq_contDiff_truncation`: the truncations.
* `norm_fderiv_comp_le`: the gradient of a truncated function.
-/

public section

open Filter Real Set Topology
open scoped ContDiff

/-- Smooth bounded truncations `T n x = (n + 1) arctan (x / (n + 1))` of the identity. -/
theorem Real.exists_seq_contDiff_truncation : ∃ T : ℕ → ℝ → ℝ, ∀ n,
    ContDiff ℝ ∞ (T n) ∧ (∃ B, ∀ x, |T n x| ≤ B) ∧ (∀ x, ‖deriv (T n) x‖ ≤ 1) ∧
      (∀ x, |T n x| ≤ |x|) ∧ ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x) := by
  let T : ℕ → ℝ → ℝ := fun n x => (n + 1) * arctan (x / (n + 1))
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (T n) (1 / (1 + (x / (n + 1)) ^ 2)) x := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    refine (((hasDerivAt_id x).div_const (n + 1 : ℝ)).arctan.const_mul (n + 1 : ℝ)).congr_deriv ?_
    simp only [id]
    field_simp
  have hd1 (n : ℕ) (x : ℝ) : ‖deriv (T n) x‖ ≤ 1 := by
    rw [(hd n x).deriv, norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg (x / (n + 1))]) (by positivity)
  refine ⟨T, fun n => ⟨contDiff_const.mul (contDiff_arctan.comp (contDiff_id.div_const _)),
    ⟨(n + 1) * (π / 2), fun x => ?_⟩, hd1 n, fun x => ?_,
    fun x => ?_⟩⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(neg_pi_div_two_lt_arctan _).le,
      (arctan_lt_pi_div_two _).le⟩) (by positivity)
  · simpa [T] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (hd n y).differentiableAt) (fun y _ => hd1 n y) (mem_univ 0) (mem_univ x)
  · have h0 : HasDerivAt (fun t : ℝ => arctan (x * t)) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul x).arctan
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 h0).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        .of_forall fun n => (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)⟩)
    refine h1.congr fun n => ?_
    simp [T, div_eq_mul_inv]

/-- The composition with a function whose derivative is at most one has a smaller gradient. -/
theorem norm_fderiv_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {T : ℝ → ℝ} (hT : Differentiable ℝ T) (hT1 : ∀ x, ‖deriv T x‖ ≤ 1) (hf : Differentiable ℝ f)
    (x : E) : ‖fderiv ℝ (fun x => T (f x)) x‖ ≤ ‖fderiv ℝ f x‖ := by
  have h1 := (hT (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt
  rw [show fderiv ℝ (fun x => T (f x)) x = _ from h1.fderiv, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hT1 _)
