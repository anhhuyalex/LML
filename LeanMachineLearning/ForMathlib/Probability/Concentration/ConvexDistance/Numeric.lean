/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scalar inequality in Talagrand's convex-distance induction

For `r ∈ (0, 1]` there is `λ ∈ [0, 1]` with `r ^ (-λ) * exp ((1 - λ) ^ 2 / 4) ≤ 2 - r`
(`ConvexDistance.exists_lambda_rpow_mul_exp_le_two_sub`). This is the one-dimensional step of the
induction in Section 6 of Talagrand, *A new look at independence* (Theorem 6.1), used for
Lemma 4.4.5 of Talagrand's *Spin Glasses*.
-/

@[expose] public section

open Real Set

namespace ConvexDistance

/-- The function `s ↦ exp (s - s²) + exp (-s)` is nonincreasing on `[0, 1/2]`. -/
theorem antitoneOn_exp_sub_sq_add_exp_neg :
    AntitoneOn (fun s : ℝ => Real.exp (s - s ^ 2) + Real.exp (-s)) (Icc 0 (1 / 2)) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.exp (s - s ^ 2) + Real.exp (-s))
      ((1 - 2 * s) * Real.exp (s - s ^ 2) - Real.exp (-s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * s) s := by
      have := (hasDerivAt_id' s).sub (hasDerivAt_pow 2 s)
      convert this using 1
      norm_num
    have h2 := (h1.exp)
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have := h2.add h3
    convert this using 1
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hd s).deriv]
  have hs' := interior_Icc (a := (0 : ℝ)) (b := 1 / 2) ▸ hs
  have h1 : 1 - 2 * s ≤ Real.exp (-2 * s + s ^ 2) := by
    have := Real.add_one_le_exp (-2 * s)
    have h2 : Real.exp (-2 * s) ≤ Real.exp (-2 * s + s ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg s])
    linarith
  have h2 : Real.exp (-s) = Real.exp (s - s ^ 2) * Real.exp (-2 * s + s ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  have := Real.exp_pos (s - s ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left h1 this.le]

/-- `exp (1 / 4) ≤ 4 / 3`, from `exp x ≤ 1 / (1 - x)` for `x < 1`. -/
theorem exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

/-- **The scalar step of Talagrand's convex-distance induction.** For `0 < r ≤ 1` there is
`λ ∈ [0, 1]` with `r ^ (-λ) exp ((1 - λ)² / 4) ≤ 2 - r`. -/
theorem exists_lambda_rpow_mul_exp_le_two_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ r ^ (-lam) * Real.exp ((1 - lam) ^ 2 / 4) ≤ 2 - r := by
  set s : ℝ := -Real.log r with hs
  have hs0 : 0 ≤ s := by rw [hs]; have := Real.log_nonpos hr0.le hr1; linarith
  have hr : r = Real.exp (-s) := by rw [hs, neg_neg, Real.exp_log hr0]
  by_cases hs1 : 1 / 2 ≤ s
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    have h1 := exp_quarter_le_four_thirds
    have h2 : r ≤ 2 / 3 := by
      have h3 : Real.exp (-s) ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith)
      have h4 : (1 : ℝ) + 1 / 2 ≤ Real.exp (1 / 2) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      have h5 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; simp
      have h6 := Real.exp_pos (-(1 / 2 : ℝ))
      rw [hr]
      nlinarith
    simp only [neg_zero, Real.rpow_zero, one_mul, sub_zero, one_pow]
    norm_num
    linarith
  · push Not at hs1
    refine ⟨1 - 2 * s, by linarith, by linarith, ?_⟩
    have h1 : r ^ (-(1 - 2 * s)) = Real.exp (s * (1 - 2 * s)) := by
      rw [hr, ← Real.exp_mul]; congr 1; ring
    have h2 : (1 - (1 - 2 * s)) ^ 2 / 4 = s ^ 2 := by ring
    rw [h1, h2, ← Real.exp_add]
    have := antitoneOn_exp_sub_sq_add_exp_neg ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1.le⟩ hs0
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero] at this
    have h3 : s * (1 - 2 * s) + s ^ 2 = s - s ^ 2 := by ring
    rw [h3, hr]
    linarith

end ConvexDistance
