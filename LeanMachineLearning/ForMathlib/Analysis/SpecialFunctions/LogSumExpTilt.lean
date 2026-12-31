/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Positivity.Finset

/-!
# The finite log-partition function in a tilt parameter

For a finite nonempty type `α`, an energy `d : α → ℝ` and an observable `b : α → ℝ`:

* `convexOn_log_sum_exp_add_mul`: `s ↦ log ∑ₓ exp (d x + s b x)` is convex (Hölder);
* `log_sum_exp_add_sub_ge`: tilting an energy `f` by `g ≥ m` on a set `T` raises the
  log-partition function by at least `m + log (Gibbs mass of T)`;
* `sum_exp_div_mul_le_log_sum_exp_add_sub`: tilting `f` by `g` raises the log-partition function by
  at least the Gibbs average of `g`;
* `abs_log_sum_exp_sub_le_of_sub_le`: if `f - φ ≤ g ≤ f`, the log-partition functions for `f` and
  `g` differ by at most the Gibbs average of `φ`.

The derivative in the tilt is `hasDerivAt_log_sum_exp_add_mul` (`LogSumExpDeriv.lean`).
-/

@[expose] public section

open Finset

variable {α : Type*} [Fintype α] [Nonempty α]

/-- **Convexity of the log-partition function in a tilt parameter.**  For weights `exp (d x)` and
an observable `b`, `s ↦ log ∑ₓ exp (d x + s b x)` is convex: the counting-measure case of
`MeasureTheory.convexOn_log_integral_exp` (Hölder's inequality). -/
theorem convexOn_log_sum_exp_add_mul (d b : α → ℝ) :
    ConvexOn ℝ Set.univ (fun s => Real.log (∑ x, Real.exp (d x + s * b x))) := by
  let _ : MeasurableSpace α := ⊤
  have := MeasureTheory.convexOn_log_integral_exp (μ := MeasureTheory.Measure.count)
    (Φ := fun s x => d x + s * b x) convex_univ
    (fun x => (convexOn_const (d x) convex_univ).add
      ((LinearMap.lsmul ℝ ℝ).flip (b x) |>.convexOn convex_univ))
    (fun _ _ => .of_finite)
  simpa using this

/-- **Lower bound by a set where the tilt is large.**  If `m ≤ g x` on a nonempty set `T`, the
log-partition function of the tilted energy `f + g` exceeds that of `f` by at least `m` plus the
log of the Gibbs mass of `T`:
`m + log (∑_{x ∈ T} e^{f x} / ∑ₓ e^{f x}) ≤ log ∑ₓ e^{f x + g x} - log ∑ₓ e^{f x}`. -/
theorem log_sum_exp_add_sub_ge (f g : α → ℝ) (m : ℝ) (T : Finset α) (hT : T.Nonempty)
    (hm : ∀ x ∈ T, m ≤ g x) :
    m + Real.log ((∑ x ∈ T, Real.exp (f x)) / ∑ x, Real.exp (f x)) ≤
      Real.log (∑ x, Real.exp (f x + g x)) - Real.log (∑ x, Real.exp (f x)) := by
  have hZ : 0 < ∑ x, Real.exp (f x) :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  have hA : 0 < ∑ x ∈ T, Real.exp (f x) := Finset.sum_pos (fun x _ => Real.exp_pos _) hT
  have h1 : Real.exp m * ∑ x ∈ T, Real.exp (f x) ≤ ∑ x, Real.exp (f x + g x) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ T) fun x _ _ => (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hm x hx])
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos m) hA) h1
  rw [Real.log_mul (Real.exp_pos m).ne' hA.ne', Real.log_exp] at h2
  rw [Real.log_div hA.ne' hZ.ne']
  linarith

/-- **The Gibbs inequality.** The log-partition function of the energy `f + g` exceeds that of `f`
by at least the Gibbs average of `g` with the energy `f`. -/
theorem sum_exp_div_mul_le_log_sum_exp_add_sub (f g : α → ℝ) :
    ∑ x, Real.exp (f x) / (∑ y, Real.exp (f y)) * g x ≤
      Real.log (∑ x, Real.exp (f x + g x)) - Real.log (∑ x, Real.exp (f x)) := by
  let _ : MeasurableSpace α := ⊤
  have h := MeasureTheory.integral_tilted_le_log_integral_exp_add_sub_log_integral_exp
    (μ := MeasureTheory.Measure.count) (e := f) (a := g) .of_finite .of_finite .of_finite
  simpa [MeasureTheory.integral_count_tilted_smul, div_mul_eq_mul_div] using h

/-- **The error of the log-partition function for a smaller energy.** If `f - φ ≤ g ≤ f`, then the
log-partition functions for `f` and `g` differ by at most the Gibbs average of `φ` with the
energy `f`. -/
theorem abs_log_sum_exp_sub_le_of_sub_le {f g φ : α → ℝ} (hgf : ∀ x, g x ≤ f x)
    (hfg : ∀ x, f x - φ x ≤ g x) :
    |Real.log (∑ x, Real.exp (f x)) - Real.log (∑ x, Real.exp (g x))| ≤
      ∑ x, Real.exp (f x) / (∑ y, Real.exp (f y)) * φ x := by
  have hpos (h : α → ℝ) : 0 < ∑ x, Real.exp (h x) :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  have hmono {h k : α → ℝ} (hhk : ∀ x, h x ≤ k x) :
      Real.log (∑ x, Real.exp (h x)) ≤ Real.log (∑ x, Real.exp (k x)) :=
    Real.log_le_log (hpos h) (Finset.sum_le_sum fun x _ => Real.exp_le_exp.2 (hhk x))
  rw [abs_of_nonneg (sub_nonneg.2 (hmono hgf))]
  have h1 := sum_exp_div_mul_le_log_sum_exp_add_sub f fun x => -φ x
  have h2 := hmono (h := fun x => f x + -φ x) hfg
  simp only [mul_neg, Finset.sum_neg_distrib] at h1
  linarith
