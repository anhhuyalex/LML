/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogOneAddSeries
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Series of `E log (1 + b Y)` for independent `b` and `Y`

For independent `b` (law `Qb`) and `Y` (law `Q`), with `|b Y| < 1` almost surely and
`log (1 - |b Y|)` integrable,
`E log (1 + b Y) = -∑_{n ≥ 1} E(-b)^n E Y^n / n`. This separates the moments of `b`, which have a
sign in Talagrand's Franz-Leone proof (6.118), from the moments of `Y`.
-/

@[expose] public section

open MeasureTheory Real

namespace MeasureTheory

variable {β Ω : Type*} [MeasurableSpace β] [MeasurableSpace Ω]

/-- **Series of the expected logarithm for independent factors.** -/
theorem hasSum_integral_neg_pow_mul_div (Qb : Measure ℝ) [SFinite Qb] (Q : Measure Ω)
    [SFinite Q] {Y : Ω → ℝ} (hY : Measurable Y)
    (h1 : ∀ᵐ z ∂Qb.prod Q, |z.1 * Y z.2| < 1)
    (hint : Integrable (fun z : ℝ × Ω => log (1 - |z.1 * Y z.2|)) (Qb.prod Q)) :
    HasSum (fun n : ℕ => (∫ b, (-b) ^ (n + 1) ∂Qb) * (∫ w, Y w ^ (n + 1) ∂Q) / (n + 1))
      (-∫ z : ℝ × Ω, log (1 + z.1 * Y z.2) ∂Qb.prod Q) := by
  have h := hasSum_integral_neg_pow_div_of_abs_lt_one (μ := Qb.prod Q)
    (X := fun z : ℝ × Ω => z.1 * Y z.2)
    ((measurable_fst.mul (hY.comp measurable_snd)).aemeasurable) h1 hint
  convert h using 2 with n
  rw [integral_div]
  congr 1
  have : ∀ z : ℝ × Ω, (-(z.1 * Y z.2)) ^ (n + 1) = (-z.1) ^ (n + 1) * Y z.2 ^ (n + 1) :=
    fun z => by rw [← neg_mul, mul_pow]
  simp_rw [this]
  exact (integral_prod_mul (fun b : ℝ => (-b) ^ (n + 1)) (fun w => Y w ^ (n + 1))).symm

end MeasureTheory
