/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Jensen's inequality for powers of a lower integral

For a probability measure and `p ≥ 1`, `(∫⁻ f)^p ≤ ∫⁻ f^p`, the `ℝ≥0∞`-valued Jensen inequality for
the convex function `x ↦ x^p`. It follows from Hölder's inequality against the constant `1`, so no
finiteness or integrability is needed (only a.e. measurability of `f`).

## Main declarations

* `MeasureTheory.rpow_lintegral_le_lintegral_rpow`: real exponents `p ≥ 1`.
* `MeasureTheory.pow_lintegral_le_lintegral_pow`: natural exponents `n ≠ 0`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- **Jensen's inequality for the lower integral and a power `p ≥ 1`**, for a probability
measure: `(∫⁻ f)^p ≤ ∫⁻ f^p`. -/
theorem rpow_lintegral_le_lintegral_rpow {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂μ) ^ p ≤ ∫⁻ x, f x ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf aemeasurable_const (g := fun _ => 1)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h
  calc (∫⁻ x, f x ∂μ) ^ p ≤ ((∫⁻ x, f x ^ p ∂μ) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h (by linarith)
    _ = ∫⁻ x, f x ^ p ∂μ := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]

/-- The natural-power case of `rpow_lintegral_le_lintegral_rpow`. -/
theorem pow_lintegral_le_lintegral_pow {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {n : ℕ} (hn : n ≠ 0) :
    (∫⁻ x, f x ∂μ) ^ n ≤ ∫⁻ x, f x ^ n ∂μ := by
  have := rpow_lintegral_le_lintegral_rpow hf (p := n)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
  simpa [ENNReal.rpow_natCast] using this

end MeasureTheory
