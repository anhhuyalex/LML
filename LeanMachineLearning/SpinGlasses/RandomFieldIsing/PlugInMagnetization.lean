/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PlugInLogMeanExp
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.OneAddedSpin

/-!
# The cavity average is a function of the mean magnetization up to the Gibbs variance

Krzakala--Zdeborová, Exercise 2.2 (3).  For the random field Ising model with fields `h`, the
Gibbs average of `e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))` (`rfimCavityAverage`) is the average of
`exp (g (S̄))` with `g s = -β s² / 2 + log (2 cosh (β (s + h')))`, a function that is
`2 β`-Lipschitz on `[-1, 1]`.  Hence its logarithm differs from `g` evaluated at the mean
magnetization `⟨S̄⟩` by at most `2 β e^{4 β} √Var(S̄)`.

* `rfimGibbsWeight`, `rfimMagnetization`, `rfimMagnetizationVariance`: the Gibbs probability,
  the mean `⟨S̄⟩` and the variance `⟨S̄²⟩ - ⟨S̄⟩²` of the magnetization `S̄ = ∑ σᵢ / N`.
* `abs_log_rfimCavityAverage_sub_le`: the plug-in bound.
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {N : ℕ} (β : ℝ)

/-- The Gibbs probability of the configuration `ρ` in the random field Ising model with fields
`h`. -/
noncomputable def rfimGibbsWeight (h : Fin N → ℝ) (ρ : Fin N → ℤˣ) : ℝ :=
  Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) /
    rfimPartition β h

/-- The Gibbs mean `⟨S̄⟩ = ∑ ρ, p(ρ) (∑ᵢ ρᵢ / N)` of the magnetization. -/
noncomputable def rfimMagnetization (h : Fin N → ℝ) : ℝ :=
  ∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N)

/-- The Gibbs variance `⟨S̄²⟩ - ⟨S̄⟩²` of the magnetization. -/
noncomputable def rfimMagnetizationVariance (h : Fin N → ℝ) : ℝ :=
  ∑ ρ, rfimGibbsWeight β h ρ * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 - rfimMagnetization β h ^ 2

variable {β}

theorem rfimPartition_pos (h : Fin N → ℝ) : 0 < rfimPartition β h :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem rfimGibbsWeight_nonneg (h : Fin N → ℝ) (ρ : Fin N → ℤˣ) : 0 ≤ rfimGibbsWeight β h ρ :=
  div_nonneg (Real.exp_pos _).le (rfimPartition_pos h).le

theorem sum_rfimGibbsWeight (h : Fin N → ℝ) : ∑ ρ, rfimGibbsWeight β h ρ = 1 := by
  unfold rfimGibbsWeight
  rw [← Finset.sum_div]
  exact div_self (rfimPartition_pos h).ne'

/-- The magnetization `S̄ = ∑ σᵢ / N` of a configuration has absolute value at most one. -/
theorem abs_sum_units_div_le_one (ρ : Fin N → ℤˣ) : |(∑ i, ((ρ i : ℤ) : ℝ)) / N| ≤ 1 := by
  simpa using abs_le.2 (by simpa using sum_spins_div_card_mem_Icc ρ)

theorem abs_rfimMagnetization_le_one (h : Fin N → ℝ) : |rfimMagnetization β h| ≤ 1 :=
  Gibbs.abs_sum_mul_le (rfimGibbsWeight_nonneg (β := β) h) (sum_rfimGibbsWeight h)
    abs_sum_units_div_le_one

theorem rfimMagnetizationVariance_nonneg (h : Fin N → ℝ) : 0 ≤ rfimMagnetizationVariance β h :=
  Gibbs.sum_mul_sq_sub_sq_nonneg (rfimGibbsWeight_nonneg h) (sum_rfimGibbsWeight h)

theorem rfimMagnetizationVariance_le_one (h : Fin N → ℝ) : rfimMagnetizationVariance β h ≤ 1 := by
  have := Gibbs.sum_mul_sq_sub_sq_le (rfimGibbsWeight_nonneg (β := β) h)
    (sum_rfimGibbsWeight h) abs_sum_units_div_le_one
  rw [one_pow] at this
  exact this

theorem measurable_rfimMagnetization (β : ℝ) :
    Measurable (rfimMagnetization β : (Fin N → ℝ) → ℝ) := by
  unfold rfimMagnetization rfimGibbsWeight rfimPartition
  fun_prop

theorem measurable_rfimMagnetizationVariance (β : ℝ) :
    Measurable (rfimMagnetizationVariance β : (Fin N → ℝ) → ℝ) := by
  unfold rfimMagnetizationVariance rfimMagnetization rfimGibbsWeight rfimPartition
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

/-- The cavity average is the Gibbs average of `exp (g S̄)` with
`g s = -β s² / 2 + log (2 cosh (β (s + h')))`. -/
theorem rfimCavityAverage_eq_sum (h : Fin N → ℝ) (h' : ℝ) :
    rfimCavityAverage β h h' = ∑ ρ, rfimGibbsWeight β h ρ *
      Real.exp (-(β / 2) * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) ^ 2 +
        Real.log (2 * Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N + h')))) := by
  unfold rfimCavityAverage rfimGibbsWeight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have e : ∀ X Y : ℝ, 0 < Y → Real.exp (X + Real.log Y) = Real.exp X * Y := fun X Y hY => by
    rw [Real.exp_add, Real.exp_log hY]
  rw [e _ _ (by positivity)]
  ring

/-- **The cavity average is a function of the mean magnetization** (Krzakala--Zdeborová,
Exercise 2.2 (3)). For `β ≥ 0`, `N ≠ 0` and all fields,
`|log ⟨e^{-β S̄² / 2} 2 cosh (β (S̄ + h'))⟩ - (-β ⟨S̄⟩² / 2 + log (2 cosh (β (⟨S̄⟩ + h'))))|`
is at most `2 β e^{4 β} √(⟨S̄²⟩ - ⟨S̄⟩²)`. -/
theorem abs_log_rfimCavityAverage_sub_le (hβ : 0 ≤ β) (h : Fin N → ℝ) (h' : ℝ) :
    |Real.log (rfimCavityAverage β h h') -
        (-(β / 2) * rfimMagnetization β h ^ 2 +
          Real.log (2 * Real.cosh (β * (rfimMagnetization β h + h'))))| ≤
      2 * β * Real.exp (4 * β) * Real.sqrt (rfimMagnetizationVariance β h) := by
  rw [rfimCavityAverage_eq_sum]
  have := Gibbs.abs_log_sum_mul_exp_sub_le_sqrt (p := rfimGibbsWeight β h)
    (t := fun ρ : Fin N → ℤˣ => (∑ i, ((ρ i : ℤ) : ℝ)) / N)
    (g := fun s => -(β / 2) * s ^ 2 + Real.log (2 * Real.cosh (β * (s + h'))))
    (K := 1) (L := 2 * β) (rfimGibbsWeight_nonneg h) (sum_rfimGibbsWeight h) (by positivity)
    abs_sum_units_div_le_one (fun a b ha hb => abs_cavity_exponent_sub_le hβ h' ha hb)
  have e : (2 * β) * Real.exp (2 * (2 * β) * 1) = 2 * β * Real.exp (4 * β) := by
    congr 2; ring
  rw [e] at this
  exact this

end SpinGlasses
