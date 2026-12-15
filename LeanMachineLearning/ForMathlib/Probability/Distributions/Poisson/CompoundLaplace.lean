/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LaplaceTransformENNReal
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundProduct

/-!
# The Laplace functional of a compound Poisson block

Let `N ~ Po(r)` be independent of the i.i.d. points `X_l` of law `ν`. For a measurable function `f`
with values in `[0, ∞]`, `E exp(-∑_{l < N} f(X_l)) = exp(-∫ (1 - exp(-f)) d(r ν))`. No integrability
is needed. The exponential of `-x`, `x ∈ [0, ∞]`, is `EReal.exp (-(x : EReal))`.

## Main results

* `ProbabilityTheory.lintegral_pow_poissonMeasure_of_le_one`: the generating function of the Poisson
  law on `[0, 1]`.
* `ProbabilityTheory.lintegral_exp_neg_sum_poisson_infinitePi`: the Laplace functional of a block.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The generating function of the Poisson law at `b ∈ [0, 1]`:
`∫ b^n dPo(r) = exp(-r (1 - b))`, as a lower Lebesgue integral. -/
theorem lintegral_pow_poissonMeasure_of_le_one (r : ℝ≥0) {b : ℝ≥0∞} (hb : b ≤ 1) :
    ∫⁻ n, b ^ n ∂Po(r) = EReal.exp (-((r * (1 - b) : ℝ≥0∞) : EReal)) := by
  lift b to ℝ≥0 using (hb.trans_lt ENNReal.one_lt_top).ne
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have h1 : (r : ℝ≥0∞) * (1 - b) = ENNReal.ofReal (r * (1 - b)) := by
    rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_sub _ b.coe_nonneg]
    simp
  have h2 : ∀ n : ℕ, (b : ℝ≥0∞) ^ n = ENNReal.ofReal ((b : ℝ) ^ n) := fun n => by
    rw [ENNReal.ofReal_pow b.coe_nonneg]
    simp
  rw [h1, EReal.exp_neg_coe_ofReal (mul_nonneg r.coe_nonneg (sub_nonneg.2 hb'))]
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pow_poissonMeasure r _)
    (ae_of_all _ fun n => by positivity), integral_pow_poissonMeasure]
  congr 2
  ring

/-- **Laplace functional of one Poisson block.** If `N ~ Po(r)` is independent of the i.i.d. points
`X_l ~ ν`, then `E exp(-∑_{l < N} f(X_l)) = exp(-∫ (1 - exp(-f)) d(r ν))`. -/
theorem lintegral_exp_neg_sum_poisson_infinitePi {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (r : ℝ≥0) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q : ℕ × (ℕ → S), EReal.exp (-((∑ l ∈ Finset.range q.1, f (q.2 l) : ℝ≥0∞) : EReal))
        ∂(Po(r).prod (Measure.infinitePi fun _ : ℕ => ν)) =
      EReal.exp (-((∫⁻ s, (1 - EReal.exp (-(f s : EReal))) ∂((r : ℝ≥0∞) • ν) : ℝ≥0∞) :
        EReal)) := by
  have hh : Measurable fun s => EReal.exp (-(f s : EReal)) :=
    EReal.measurable_exp_neg_coe_comp hf
  have hle : ∫⁻ s, EReal.exp (-(f s : EReal)) ∂ν ≤ 1 :=
    (lintegral_mono fun s => EReal.exp_neg_coe_le_one _).trans (by simp)
  simp_rw [EReal.exp_neg_coe_sum]
  rw [lintegral_prod _ (measurable_prod_range_block hh).aemeasurable]
  simp_rw [lintegral_prod_infinitePi_const ν _ hh, Finset.card_range]
  rw [lintegral_pow_poissonMeasure_of_le_one r hle, lintegral_smul_measure,
    lintegral_sub hh (hle.trans_lt ENNReal.one_lt_top).ne
      (ae_of_all _ fun s => EReal.exp_neg_coe_le_one _)]
  simp

end ProbabilityTheory
