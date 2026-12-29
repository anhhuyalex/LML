/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshQuadratic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshSqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates

/-!
# Upper bounds for the Hopfield log weight

Talagrand, Section 4.3. For rows `η i` in a real inner product space, a field `h ≥ 0`, a root
`m = tanh (β m + h)` and `ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) - (β N / 2) ‖z‖ ^ 2`,
`N = card ι`:

* `SpinGlasses.sum_log_cosh_sub_le_of_root`: **Lemma 4.3.7**, (4.80);
* `SpinGlasses.sum_log_cosh_sub_le_of_root_of_two_mul_le_norm`: the pointwise bound of
  Proposition 4.3.6, (4.74)--(4.78), for `‖z‖ ≥ 2 m` on the event (4.76).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SpinGlasses

/-- **Lemma 4.3.7 (4.80).** Let `β ≥ 1`, `h ≥ 0` and `m > 0` with `m = tanh (β m + h)`. For any
finite family of rows `η i` in a real inner product space and any `z`,
`∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2 ≤ N b + β/2 (∑ i, ⟪η i, z⟫² - N ‖z‖²)
  - β/512 ∑ i, min 1 ((⟪η i, z⟫² - m²)²)`, with `b = log cosh (β m + h) - β m² / 2`. -/
theorem sum_log_cosh_sub_le_of_root {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (η : ι → E) {β h m : ℝ} (hβ : 1 ≤ β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) (z : E) :
    ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 ≤
      Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) +
        β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - Fintype.card ι * ‖z‖ ^ 2) -
          β / 512 * ∑ i, min 1 ((⟪η i, z⟫ ^ 2 - m ^ 2) ^ 2) := by
  have hrow : ∀ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) ≤
      Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 + β * ⟪η i, z⟫ ^ 2 / 2 -
        β / 512 * min 1 ((⟪η i, z⟫ ^ 2 - m ^ 2) ^ 2) := fun i =>
    (Real.log_cosh_mul_add_le_log_cosh_mul_sqrt_sq_add (by linarith) hh _).trans
      (Real.log_cosh_mul_sqrt_add_le_of_root hβ hh hm hroot (sq_nonneg _))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  nlinarith [hsum]

/-- **Proposition 4.3.6, pointwise bound (4.74)--(4.78).** Let `β > 0`, `h ≥ 0`, `m > 0` with
`m = tanh (β m + h)`, `a = 1 - β (1 - m²)` (positive by `m ≤ 1`-type root estimates) and
`b = log cosh (β m + h) - β m² / 2`. If `‖z‖ ≥ 2 m` and the rows satisfy the Gram bound (4.76)
at `z`, `∑ i, ⟪η i, z⟫² ≤ (1 + a / 8) N ‖z‖²`, then
`∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2 ≤ N b - N β a ‖z‖² / 16`. -/
theorem sum_log_cosh_sub_le_of_root_of_two_mul_le_norm {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (η : ι → E) {β h m : ℝ} (hβ : 0 < β) (hh : 0 ≤ h)
    (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) (hN : 0 < Fintype.card ι) {z : E}
    (hz : 2 * m ≤ ‖z‖)
    (hgram : ∑ i, ⟪η i, z⟫ ^ 2 ≤ (1 + (1 - β * (1 - m ^ 2)) / 8) * Fintype.card ι * ‖z‖ ^ 2) :
    ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 ≤
      Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) -
        Fintype.card ι * β * (1 - β * (1 - m ^ 2)) / 16 * ‖z‖ ^ 2 := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot)
  set Y : ℝ := (1 + a / 8) * ‖z‖ ^ 2 with hY
  set t : ℝ := Real.sqrt Y with ht
  have hY0 : 0 ≤ Y := by positivity
  have ht2 : t ^ 2 = Y := Real.sq_sqrt hY0
  have hzt : ‖z‖ ≤ t :=
    Real.le_sqrt_of_sq_le (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  have hmean : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ⟪η i, z⟫ ^ 2 ≤ Y := by
    rw [inv_mul_le_iff₀ hNr]
    exact hgram.trans_eq (by ring)
  have hJ := Real.sum_log_cosh_mul_add_le_mul_log_cosh_mul_sqrt_add hβ.le hh
    (fun i => ⟪η i, z⟫)
  have hmono := Real.monotoneOn_log_cosh_mul_sqrt_add hβ.le hh
    (Set.mem_Ici.2 (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ⟪η i, z⟫ ^ 2))
    (Set.mem_Ici.2 hY0) hmean
  have hf := Real.log_cosh_sub_sq_sub_le_of_root_of_le hβ hh hm.le hroot
    (z := t) (by linarith)
  have hq : (‖z‖ / 2) ^ 2 ≤ (t - m) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hkey : Real.log (Real.cosh (β * t + h)) ≤
      Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 + β * Y / 2 - β * a / 8 * ‖z‖ ^ 2 := by
    linear_combination hf + β / 2 * ht2 +
      mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ β * a / 2)
  have hmono' : Real.log (Real.cosh (β * Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
      ∑ i, ⟪η i, z⟫ ^ 2) + h)) ≤ Real.log (Real.cosh (β * t + h)) := hmono
  have h3 := hJ.trans (mul_le_mul_of_nonneg_left (hmono'.trans hkey) hNr.le)
  rw [hY] at h3
  linarith [h3]

end SpinGlasses
