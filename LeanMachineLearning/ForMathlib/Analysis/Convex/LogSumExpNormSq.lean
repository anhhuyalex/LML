/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The log of a sum of exponentials of squared norms of affine maps

For a finite family of maps `M s : V → E` between real normed spaces, preserving convex
combinations (e.g. affine maps), and `γ ≥ 0`, the
function `X ↦ log ∑ s, exp (γ ‖M s X‖²)` (the restricted pressure of the Hopfield model) has

* convexity (`convexOn_log_sum_exp_norm_sq`, a case of `MeasureTheory.convexOn_log_integral_exp`
  for the counting measure) and hence convex sublevel sets (`convex_setOf_log_sum_exp_norm_sq_le`),
  and
* Lipschitz dependence on the vectors `M s X` on the set where they are bounded by `R`
  (`abs_log_sum_exp_norm_sq_sub_le`): the constant is `2 γ R δ` when the vectors move by `δ`.

* `norm_add_smul_sq_le`: convexity of the squared norm along a segment, in any real normed space.
-/

@[expose] public section

open Finset

variable {V E α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Convexity of the squared norm along a segment, in any real normed space. -/
theorem norm_add_smul_sq_le (a b : E) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ‖l • a + (1 - l) • b‖ ^ 2 ≤ l * ‖a‖ ^ 2 + (1 - l) * ‖b‖ ^ 2 := by
  simpa using ((convexOn_univ_norm (E := E)).pow (fun _ _ => norm_nonneg _) 2).2
    (Set.mem_univ a) (Set.mem_univ b) h0 (sub_nonneg.2 h1) (by ring)

/-- **Convexity of the restricted pressure.** Let each `M s` preserve convex combinations (for
instance an affine map) and `γ ≥ 0`. Then `X ↦ log ∑ s, exp (γ ‖M s X‖²)` is convex: the
counting-measure case of `MeasureTheory.convexOn_log_integral_exp`, since each exponent is a convex
function of `X`. For empty `α` the function is the constant `log 0 = 0`. -/
theorem convexOn_log_sum_exp_norm_sq [Fintype α] (M : α → V → E)
    (hM : ∀ s X Y (p : ℝ), M s (p • X + (1 - p) • Y) = p • M s X + (1 - p) • M s Y)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ fun X => Real.log (∑ s, Real.exp (γ * ‖M s X‖ ^ 2)) := by
  cases isEmpty_or_nonempty α
  · simpa using convexOn_const (0 : ℝ) convex_univ
  let _ : MeasurableSpace α := ⊤
  have := MeasureTheory.convexOn_log_integral_exp (μ := .count)
    (Φ := fun X s => γ * ‖M s X‖ ^ 2) convex_univ (fun s => ⟨convex_univ,
      fun X _ Y _ p q hp hq hpq => by
        obtain rfl : q = 1 - p := by linarith
        simp only [smul_eq_mul, hM]
        nlinarith [mul_le_mul_of_nonneg_left (norm_add_smul_sq_le (M s X) (M s Y) hp
          (by linarith)) hγ]⟩)
    (fun _ _ => .of_finite)
  simpa using this

/-- **Convex sublevel sets of the restricted pressure** (`convexOn_log_sum_exp_norm_sq`). -/
theorem convex_setOf_log_sum_exp_norm_sq_le [Fintype α] (M : α → V → E)
    (hM : ∀ s X Y (p : ℝ), M s (p • X + (1 - p) • Y) = p • M s X + (1 - p) • M s Y)
    {γ : ℝ} (hγ : 0 ≤ γ) (a : ℝ) :
    Convex ℝ {X : V | Real.log (∑ s, Real.exp (γ * ‖M s X‖ ^ 2)) ≤ a} := by
  simpa only [Set.mem_univ, true_and] using (convexOn_log_sum_exp_norm_sq M hM hγ).convex_le a

omit [NormedSpace ℝ E] in
/-- **The restricted pressure is Lipschitz where the vectors are bounded.** If the vectors
`x s, y s` have norm at most `R` and `‖x s - y s‖ ≤ δ`, then
`|log ∑ s, exp (γ ‖x s‖²) - log ∑ s, exp (γ ‖y s‖²)| ≤ 2 γ R δ`. -/
theorem abs_log_sum_exp_norm_sq_sub_le [Fintype α] [Nonempty α] (x y : α → E) {γ R δ : ℝ}
    (hγ : 0 ≤ γ) (hx : ∀ s, ‖x s‖ ≤ R) (hy : ∀ s, ‖y s‖ ≤ R) (hxy : ∀ s, ‖x s - y s‖ ≤ δ) :
    |Real.log (∑ s, Real.exp (γ * ‖x s‖ ^ 2)) - Real.log (∑ s, Real.exp (γ * ‖y s‖ ^ 2))| ≤
      2 * γ * R * δ := by
  have := abs_log_sum_exp_sub_le_of_forall (fun _ => (0 : ℝ)) (fun s => γ * ‖x s‖ ^ 2)
    (fun s => γ * ‖y s‖ ^ 2) (M := 2 * γ * R * δ) fun s => by
      have h1 : |‖x s‖ - ‖y s‖| ≤ δ := (abs_norm_sub_norm_le _ _).trans (hxy s)
      have h2 : ‖x s‖ + ‖y s‖ ≤ 2 * R := by linarith [hx s, hy s]
      have h3 : 0 ≤ ‖x s‖ + ‖y s‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
      calc |γ * ‖x s‖ ^ 2 - γ * ‖y s‖ ^ 2|
          = γ * (|‖x s‖ - ‖y s‖| * (‖x s‖ + ‖y s‖)) := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hγ, sq_sub_sq, abs_mul,
              abs_of_nonneg h3]
            ring
        _ ≤ γ * (δ * (2 * R)) := by gcongr
        _ = 2 * γ * R * δ := by ring
  simpa using this
