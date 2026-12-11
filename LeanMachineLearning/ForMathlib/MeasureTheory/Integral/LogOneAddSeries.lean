/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Power series of the expected logarithm

`E log (1 + X) = -∑_{n ≥ 1} E (-X)^n / n` for a random variable with `|X| < 1` almost surely and
`E |log (1 - |X|)| < ∞`. This is the expansion used in Talagrand's proof of Lemma 6.5.5 (Franz-Leone
bound), where it is applied to `X = b ⟨∏ f_j⟩`.

## Main declarations

* `MeasureTheory.hasSum_integral_neg_pow_div_of_abs_lt_one`
-/

@[expose] public section

open MeasureTheory Real Finset

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- **Power series of the expected logarithm.** If `|X| < 1` almost surely and
`log (1 - |X|)` is integrable, then `∑ₙ ∫ (-X)^(n+1)/(n+1) = -∫ log (1 + X)`: the expectation of
`log (1 + X)` is `-∑_{n≥1} E (-X)^n / n`. No uniform bound `|X| ≤ q < 1` is needed; the
integrability of `log (1 - |X|)` is exactly the finiteness of `∑ₙ E |X|^n / n`. -/
theorem hasSum_integral_neg_pow_div_of_abs_lt_one (hX : AEMeasurable X μ)
    (h1 : ∀ᵐ ω ∂μ, |X ω| < 1) (hint : Integrable (fun ω => log (1 - |X ω|)) μ) :
    HasSum (fun n : ℕ => ∫ ω, (-X ω) ^ (n + 1) / (n + 1) ∂μ) (-∫ ω, log (1 + X ω) ∂μ) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω => (-X ω) ^ (n + 1) / (n + 1)) μ := fun n =>
    ((hX.neg.pow_const (n + 1)).div_const _).aestronglyMeasurable
  -- pointwise series for the absolute values
  have habs : ∀ᵐ ω ∂μ, HasSum (fun n : ℕ => |X ω| ^ (n + 1) / (n + 1)) (-log (1 - |X ω|)) :=
    h1.mono fun ω h => Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_abs])
  have hle : ∀ᵐ ω ∂μ, ∀ n : ℕ, ‖(-X ω) ^ (n + 1) / (n + 1)‖ ≤ -log (1 - |X ω|) := by
    filter_upwards [habs] with ω h n
    have : ‖(-X ω) ^ (n + 1) / (n + 1)‖ = |X ω| ^ (n + 1) / (n + 1) := by
      rw [norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact le_hasSum h n fun j _ => by positivity
  have hnint : ∀ n : ℕ, Integrable (fun ω => (-X ω) ^ (n + 1) / (n + 1)) μ := fun n =>
    Integrable.mono' hint.neg (hmeas n) (hle.mono fun ω h => by simpa using h n)
  have hsumm : Summable fun n : ℕ => ∫ ω, ‖(-X ω) ^ (n + 1) / (n + 1)‖ ∂μ := by
    refine summable_of_sum_range_le (c := ∫ ω, -log (1 - |X ω|) ∂μ)
      (fun n => integral_nonneg fun ω => norm_nonneg _) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => (hnint n).norm]
    refine integral_mono_ae (integrable_finsetSum _ fun n _ => (hnint n).norm) hint.neg ?_
    filter_upwards [habs] with ω h
    have hn : ∀ n : ℕ, ‖(-X ω) ^ (n + 1) / (n + 1)‖ = |X ω| ^ (n + 1) / (n + 1) := fun n => by
      rw [norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    simp only [hn]
    exact sum_le_hasSum _ (fun n _ => by positivity) h
  have := hasSum_integral_of_summable_integral_norm hnint hsumm
  convert this using 1
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h1] with ω h
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one (x := -X ω) (by rwa [abs_neg])
  rw [hh.tsum_eq, sub_neg_eq_add]

end MeasureTheory
