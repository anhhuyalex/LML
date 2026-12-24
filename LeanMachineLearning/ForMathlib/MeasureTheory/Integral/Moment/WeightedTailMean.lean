/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The mean for a weight that is constant on a half-line

* `MeasureTheory.integral_id_mul_mul_measureReal_Ici_le`: if a weight `w ≥ 0` is one on `[Y, ∞)`,
  then its mean `∫ x w / ∫ w` is at most the mean of `μ` conditioned on `[Y, ∞)`. The weight on
  `(-∞, Y)` can only lower the mean.
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- **A weight below `Y` lowers the mean.** Let `w ≥ 0` be a weight that is one on `[Y, ∞)`. Then
the mean of `w` is at most the mean of the measure on `[Y, ∞)`. Both means are multiplied by the
masses, so no mass has to be positive. -/
theorem integral_id_mul_mul_measureReal_Ici_le {μ : Measure ℝ} {w : ℝ → ℝ} {Y : ℝ}
    (hw : 0 ≤ w) (hwY : ∀ x, Y ≤ x → w x = 1) (hi : Integrable w μ)
    (hxi : Integrable (fun x => x * w x) μ) :
    (∫ x, x * w x ∂μ) * μ.real (Ici Y) ≤ (∫ x in Ici Y, x ∂μ) * ∫ x, w x ∂μ := by
  have h1 : ∫ x in Ici Y, w x ∂μ = μ.real (Ici Y) := by
    rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) measurableSet_Ici hwY, setIntegral_const,
      smul_eq_mul, mul_one]
  have h2 : EqOn (fun x => x * w x) (fun x => x) (Ici Y) := fun x hx => by
    simp only [hwY x hx, mul_one]
  have h3 : Y * μ.real (Ici Y) ≤ ∫ x in Ici Y, x ∂μ := by
    rw [← h1, ← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ici h2]
    exact setIntegral_mono_on (hi.const_mul Y).integrableOn hxi.integrableOn measurableSet_Ici
      fun x hx => mul_le_mul_of_nonneg_right hx (hw x)
  have h4 : ∫ x in Iio Y, x * w x ∂μ ≤ Y * ∫ x in Iio Y, w x ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hxi.integrableOn (hi.const_mul Y).integrableOn measurableSet_Iio
      fun x hx => mul_le_mul_of_nonneg_right (le_of_lt hx) (hw x)
  rw [← integral_add_compl measurableSet_Iio hxi, ← integral_add_compl measurableSet_Iio hi,
    compl_Iio, h1, setIntegral_congr_fun measurableSet_Ici h2]
  have h5 := mul_le_mul_of_nonneg_right h4 (measureReal_nonneg (μ := μ) (s := Ici Y))
  have h6 := mul_le_mul_of_nonneg_right h3
    (integral_nonneg hw : 0 ≤ ∫ x, w x ∂μ.restrict (Iio Y))
  linarith only [h5, h6]

end MeasureTheory
