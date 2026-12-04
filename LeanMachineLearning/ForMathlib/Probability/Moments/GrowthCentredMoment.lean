/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib

/-!
# Even moments of a function with a controlled growth, centred at a bounded constant

If `|f| ≤ a B` pointwise and the `n`-th moment of `B` is under control, then the `n`-th moment of
`f - m` is controlled for every constant `m` of bounded size.

* `ProbabilityTheory.integrable_and_integral_sub_pow_le_of_abs_le_mul`: for an even exponent
  `n ≠ 0`, `f - m` has an integrable `n`-th power with
  `∫ (f - m) ^ n ≤ (2 (c + b)) ^ n`, whenever `a ^ n ∫ B ^ n ≤ c ^ n` and `|m| ≤ b`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Even moments around a bounded centre.** Let `n ≠ 0` be even, `|f| ≤ a B` almost everywhere,
`|m| ≤ b`, and `a ^ n ∫ B ^ n ≤ c ^ n`. Then `(f - m) ^ n` is integrable and
`∫ (f - m) ^ n ≤ (2 (c + b)) ^ n`. -/
theorem integrable_and_integral_sub_pow_le_of_abs_le_mul {f B : Ω → ℝ} {a b c m : ℝ} {n : ℕ}
    (hn : Even n) (hn0 : n ≠ 0) (ha : 0 ≤ a) (hc : 0 ≤ c) (hf : AEStronglyMeasurable f P)
    (hB0 : ∀ᵐ ω ∂P, 0 ≤ B ω) (hfB : ∀ᵐ ω ∂P, |f ω| ≤ a * B ω)
    (hBi : Integrable (fun ω => B ω ^ n) P) (hBc : a ^ n * ∫ ω, B ω ^ n ∂P ≤ c ^ n)
    (hm : |m| ≤ b) :
    Integrable (fun ω => (f ω - m) ^ n) P ∧
      ∫ ω, (f ω - m) ^ n ∂P ≤ (2 * (c + b)) ^ n := by
  have hb : 0 ≤ b := (abs_nonneg m).trans hm
  have hpt : ∀ᵐ ω ∂P, (f ω - m) ^ n ≤ 2 ^ (n - 1) * (a ^ n * B ω ^ n + b ^ n) := by
    filter_upwards [hB0, hfB] with ω hB0 hfB
    rw [← hn.pow_abs]
    have h1 : |f ω - m| ≤ a * B ω + b := (abs_sub _ _).trans (add_le_add hfB hm)
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 _).trans ?_
    rw [← mul_pow]
    exact add_pow_le (mul_nonneg ha hB0) hb _
  have hdom : Integrable (fun ω => 2 ^ (n - 1) * (a ^ n * B ω ^ n + b ^ n)) P :=
    (((hBi.const_mul _).add (integrable_const _))).const_mul _
  have hi : Integrable (fun ω => (f ω - m) ^ n) P :=
    Integrable.mono' hdom ((hf.sub aestronglyMeasurable_const).pow _)
      (hpt.mono fun ω h => by rwa [Real.norm_of_nonneg (hn.pow_nonneg _)])
  refine ⟨hi, (integral_mono_ae hi hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (hBi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add hBc le_rfl) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_add_pow_le hc hb hn0) (by positivity)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _))
    (pow_nonneg (add_nonneg hc hb) _)

end ProbabilityTheory
