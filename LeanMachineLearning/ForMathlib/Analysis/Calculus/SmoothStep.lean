/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth step with bounded derivatives

For `a < b` there is a smooth function that is `0` on `(-∞, a]`, `1` on `[b, ∞)`, and has values in
`[0, 1]`. Its derivatives are zero outside `[a, b]`, so they are bounded. The statement gives the
first three derivatives as functions, in the form that the Lindeberg replacement method uses.

## Main results

* `Real.exists_step_hasDerivAt_abs_le`: the step and the bounds of its derivatives.
-/

public section

open Filter Set Topology

/-- **A smooth step** from `0` on `(-∞, a]` to `1` on `[b, ∞)` with three bounded derivatives. -/
theorem Real.exists_step_hasDerivAt_abs_le {a b : ℝ} (hab : a < b) :
    ∃ (B : ℝ) (χ χ₁ χ₂ χ₃ : ℝ → ℝ), 1 ≤ B ∧
    (∀ t, HasDerivAt χ (χ₁ t) t) ∧ (∀ t, HasDerivAt χ₁ (χ₂ t) t) ∧ (∀ t, HasDerivAt χ₂ (χ₃ t) t) ∧
    (∀ t, |χ₁ t| ≤ B) ∧ (∀ t, |χ₂ t| ≤ B) ∧ (∀ t, |χ₃ t| ≤ B) ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ a, χ t = 0) ∧ ∀ t, b ≤ t → χ t = 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a)) with hχ
  have h4 : ContDiff ℝ 4 χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h3 : ContDiff ℝ 3 (deriv χ) := (contDiff_succ_iff_deriv (n := 3).1 h4).2.2
  have h0 (t : ℝ) (ht : t ≤ a) : χ t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hba.le)
  have h1 (t : ℝ) (ht : b ≤ t) : χ t = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div hba).2 (sub_le_sub_right ht a))
  have hc : HasCompactSupport (deriv χ) := by
    refine .intro (isCompact_Icc (a := a) (b := b)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · have e : χ =ᶠ[𝓝 t] fun _ => 0 :=
        Filter.Eventually.mono (Iio_mem_nhds (not_le.1 h)) fun y hy => h0 y (mem_Iio.1 hy).le
      rw [e.deriv_eq, deriv_const]
    · have e : χ =ᶠ[𝓝 t] fun _ => 1 :=
        Filter.Eventually.mono (Ioi_mem_nhds (not_le.1 h)) fun y hy => h1 y (mem_Ioi.1 hy).le
      rw [e.deriv_eq, deriv_const]
  obtain ⟨D, hD⟩ := hc.exists_forall_hasDerivAt_abs_le h3
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous h3.continuous
  refine ⟨max 1 (max A D), χ, deriv χ, deriv (deriv χ), deriv (deriv (deriv χ)), le_max_left _ _,
    fun t => (h4.differentiable (by norm_num) t).hasDerivAt, fun t => (hD t).1.1,
    fun t => (hD t).1.2.1, fun t => (hA t).trans ?_, fun t => (hD t).2.1.trans ?_,
    fun t => (hD t).2.2.1.trans ?_, fun t => ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, h0, h1⟩ <;> simp
