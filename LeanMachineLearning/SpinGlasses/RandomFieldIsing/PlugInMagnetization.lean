/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights
import LeanMachineLearning.ForMathlib.Probability.Gibbs.PlugInLogMeanExp
import LeanMachineLearning.SpinGlasses.RandomFieldIsing.OneAddedSpin
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SelfAveraging
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The cavity average is a function of the mean magnetization up to the Gibbs variance

Krzakala--Zdeborová, Exercise 2.2 (3).  For the random field Ising model with fields `h`, the
Gibbs average of `e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))` (with the weights `rfimGibbsWeight`) is
the average of `exp (g (S̄))` with `g s = -β s² / 2 + log (2 cosh (β (s + h')))`, a function that is
`2 β`-Lipschitz on `[-1, 1]`.  Hence its logarithm differs from `g` evaluated at the mean
magnetization `⟨S̄⟩` by at most `2 β e^{4 β} √Var(S̄)`.

* `rfimMagnetization`: the Gibbs mean `⟨S̄⟩` of the magnetization `S̄ = ∑ σᵢ / N`.
* `abs_log_rfim_cavity_sub_le`: the plug-in bound, in terms of the Gibbs variance
  `⟨S̄²⟩ - ⟨S̄⟩²`.
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {N : ℕ} (β : ℝ)

/-- The Gibbs mean `⟨S̄⟩ = ∑ ρ, p(ρ) (∑ᵢ ρᵢ / N)` of the magnetization. -/
noncomputable def rfimMagnetization (h : Fin N → ℝ) : ℝ :=
  ∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N)

variable {β}

theorem rfimMagnetization_def (h : Fin N → ℝ) :
    rfimMagnetization β h = ∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) := rfl

theorem abs_rfimMagnetization_le_one (h : Fin N → ℝ) : |rfimMagnetization β h| ≤ 1 :=
  Weights.abs_sum_mul_le (rfimGibbsWeight_nonneg β h) (sum_rfimGibbsWeight β h)
    abs_sum_units_div_le_one

/-- The Gibbs variance `⟨S̄²⟩ - ⟨S̄⟩²` of the magnetization is nonnegative. -/
theorem rfimMagnetization_variance_nonneg (h : Fin N → ℝ) :
    0 ≤ ∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 -
      rfimMagnetization β h ^ 2 :=
  Gibbs.sum_mul_sq_sub_sq_nonneg (rfimGibbsWeight_nonneg β h) (sum_rfimGibbsWeight β h)

theorem rfimMagnetization_variance_le_one (h : Fin N → ℝ) :
    ∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 -
      rfimMagnetization β h ^ 2 ≤ 1 := by
  have := Gibbs.sum_mul_sq_sub_sq_le (rfimGibbsWeight_nonneg β h) (sum_rfimGibbsWeight β h)
    abs_sum_units_div_le_one
  rw [one_pow] at this
  exact this

@[fun_prop]
theorem measurable_rfimMagnetization (β : ℝ) :
    Measurable (rfimMagnetization β : (Fin N → ℝ) → ℝ) := by
  simp only [funext (rfimMagnetization_def (β := β) (N := N))]
  fun_prop

/-- The function `s ↦ -β s² / 2 + log (2 cosh (β (s + c)))` is `2 β`-Lipschitz on `[-1, 1]`. -/
theorem abs_cavity_exponent_sub_le (hβ : 0 ≤ β) (c : ℝ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(-(β / 2) * a ^ 2 + Real.log (2 * Real.cosh (β * (a + c)))) -
        (-(β / 2) * b ^ 2 + Real.log (2 * Real.cosh (β * (b + c))))| ≤ 2 * β * |a - b| := by
  have h1 : |Real.log (2 * Real.cosh (β * (a + c))) - Real.log (2 * Real.cosh (β * (b + c)))| ≤
      β * |a - b| := by
    refine (Real.abs_log_two_mul_cosh_sub_le _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hβ]
    congr 2; ring
  have h2 : |-(β / 2) * a ^ 2 - -(β / 2) * b ^ 2| ≤ β * |a - b| := by
    have : -(β / 2) * a ^ 2 - -(β / 2) * b ^ 2 = -(β / 2) * ((a - b) * (a + b)) := by ring
    rw [this, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ β / 2), abs_mul]
    have : |a + b| ≤ 2 := (abs_add_le a b).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ β / 2 * |a - b|)]
  calc _ = |(-(β / 2) * a ^ 2 - -(β / 2) * b ^ 2) +
          (Real.log (2 * Real.cosh (β * (a + c))) -
            Real.log (2 * Real.cosh (β * (b + c))))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **The cavity average is a function of the mean magnetization** (Krzakala--Zdeborová,
Exercise 2.2 (3)). For `β ≥ 0`, `N ≠ 0` and all fields,
`|log ⟨e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))⟩ - (-β ⟨S̄⟩² / 2 + log (2 cosh (β (⟨S̄⟩ + h'))))|`
is at most `2 β e^{4 β} √(⟨S̄²⟩ - ⟨S̄⟩²)`. -/
theorem abs_log_rfim_cavity_sub_le (hβ : 0 ≤ β) (h : Fin N → ℝ) (h' : ℝ) :
    |Real.log (∑ ρ, rfimGibbsWeight β h ρ *
        (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
          (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h'))))) -
        (-(β / 2) * rfimMagnetization β h ^ 2 +
          Real.log (2 * Real.cosh (β * (rfimMagnetization β h + h'))))| ≤
      2 * β * Real.exp (4 * β) * Real.sqrt
        (∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 -
          rfimMagnetization β h ^ 2) := by
  have hsum : ∑ ρ, rfimGibbsWeight β h ρ *
        (Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2) *
          (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h')))) =
      ∑ ρ, rfimGibbsWeight β h ρ *
        Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 +
          Real.log (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h')))) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Real.exp_add, Real.exp_log (by positivity)]
  rw [hsum]
  have := Gibbs.abs_log_sum_mul_exp_sub_le_sqrt (p := rfimGibbsWeight β h)
    (t := fun ρ : Fin N → ℤˣ => (∑ i, ((ρ i : ℤ) : ℝ)) / N)
    (g := fun s => -(β / 2) * s ^ 2 + Real.log (2 * Real.cosh (β * (s + h'))))
    (K := 1) (L := 2 * β) (rfimGibbsWeight_nonneg β h) (sum_rfimGibbsWeight β h) (by positivity)
    abs_sum_units_div_le_one (fun a b ha hb => abs_cavity_exponent_sub_le hβ h' ha hb)
  have e : (2 * β) * Real.exp (2 * (2 * β) * 1) = 2 * β * Real.exp (4 * β) := by
    congr 2; ring
  rw [e] at this
  exact this

end SpinGlasses
