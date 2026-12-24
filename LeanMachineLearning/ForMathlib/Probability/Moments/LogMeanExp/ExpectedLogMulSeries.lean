/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogOneAddSeries
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Series of `E log (1 + b Y)` for independent `b` and `Y`

For independent measurable `b` (law `Qb` on any space) and `Y` (law `Q`), with `|b Y| < 1` almost
surely and `log (1 - |b Y|)` integrable, `E log (1 + b Y) = -∑_{n ≥ 1} E(-b)^n E Y^n / n`. This
separates the moments of `b`, which have a sign in Talagrand's Franz-Leone proof (6.118), from the
moments of `Y`.
-/

@[expose] public section

open MeasureTheory Real

namespace MeasureTheory

variable {β Ω : Type*} [MeasurableSpace β] [MeasurableSpace Ω]

/-- **Series of the expected logarithm for independent factors.** For measurable `b` on `β` and
`Y` on `Ω` under the product law `Qb ⊗ Q`, if `|b Y| < 1` almost surely and `log (1 - |b Y|)` is
integrable, then `E log (1 + b Y) = -∑_{n ≥ 0} E(-b)^{n+1} E Y^{n+1} / (n + 1)`. -/
theorem hasSum_integral_neg_comp_pow_mul_div (Qb : Measure β) [SFinite Qb] (Q : Measure Ω)
    [SFinite Q] {b : β → ℝ} (hb : Measurable b) {Y : Ω → ℝ} (hY : Measurable Y)
    (h1 : ∀ᵐ z ∂Qb.prod Q, |b z.1 * Y z.2| < 1)
    (hint : Integrable (fun z : β × Ω => log (1 - |b z.1 * Y z.2|)) (Qb.prod Q)) :
    HasSum (fun n : ℕ => (∫ x, (-b x) ^ (n + 1) ∂Qb) * (∫ w, Y w ^ (n + 1) ∂Q) / (n + 1))
      (-∫ z : β × Ω, log (1 + b z.1 * Y z.2) ∂Qb.prod Q) := by
  have h := hasSum_integral_neg_pow_div_of_abs_lt_one (μ := Qb.prod Q)
    (X := fun z : β × Ω => b z.1 * Y z.2)
    (((hb.comp measurable_fst).mul (hY.comp measurable_snd)).aemeasurable) h1 hint
  convert h using 2 with n
  rw [integral_div]
  congr 1
  have : ∀ z : β × Ω, (-(b z.1 * Y z.2)) ^ (n + 1) = (-b z.1) ^ (n + 1) * Y z.2 ^ (n + 1) :=
    fun z => by rw [← neg_mul, mul_pow]
  simp_rw [this]
  exact (integral_prod_mul (fun x => (-b x) ^ (n + 1)) (fun w => Y w ^ (n + 1))).symm

/-- **Series of the expected logarithm for independent factors**, with `b` given by its law
`Qb` on `ℝ`: the case `b = id` of `hasSum_integral_neg_comp_pow_mul_div`. -/
theorem hasSum_integral_neg_pow_mul_div (Qb : Measure ℝ) [SFinite Qb] (Q : Measure Ω)
    [SFinite Q] {Y : Ω → ℝ} (hY : Measurable Y)
    (h1 : ∀ᵐ z ∂Qb.prod Q, |z.1 * Y z.2| < 1)
    (hint : Integrable (fun z : ℝ × Ω => log (1 - |z.1 * Y z.2|)) (Qb.prod Q)) :
    HasSum (fun n : ℕ => (∫ b, (-b) ^ (n + 1) ∂Qb) * (∫ w, Y w ^ (n + 1) ∂Q) / (n + 1))
      (-∫ z : ℝ × Ω, log (1 + z.1 * Y z.2) ∂Qb.prod Q) :=
  hasSum_integral_neg_comp_pow_mul_div Qb Q measurable_id hY h1 hint

end MeasureTheory
