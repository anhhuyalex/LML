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

namespace MeasureTheory

/-- A bound on the norm by a function with an integrable power controls the same power of the
distance to any fixed point. The constant term in the bound is scaled by the measure's mass. -/
theorem integrable_and_integral_norm_sub_pow_le_of_ae_norm_le_mul {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → E} {B : Ω → ℝ} {a : ℝ} {n : ℕ} (hf : AEStronglyMeasurable f μ)
    (hfB : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * B x) (hB : Integrable (fun x => B x ^ n) μ) (m : E) :
    Integrable (fun x => ‖f x - m‖ ^ n) μ ∧
      ∫ x, ‖f x - m‖ ^ n ∂μ ≤
        2 ^ (n - 1) * (a ^ n * (∫ x, B x ^ n ∂μ) + μ.real Set.univ * ‖m‖ ^ n) := by
  have hbound : ∀ᵐ x ∂μ,
      ‖f x - m‖ ^ n ≤ 2 ^ (n - 1) * (a ^ n * B x ^ n + ‖m‖ ^ n) := by
    filter_upwards [hfB] with x hx
    have hle := (norm_sub_le (f x) m).trans (add_le_add hx le_rfl)
    refine (pow_le_pow_left₀ (norm_nonneg _) hle n).trans ?_
    rw [← mul_pow]
    exact add_pow_le ((norm_nonneg _).trans hx) (norm_nonneg _) n
  have hdom : Integrable (fun x => 2 ^ (n - 1) * (a ^ n * B x ^ n + ‖m‖ ^ n)) μ :=
    ((hB.const_mul _).add (integrable_const _)).const_mul _
  have hi : Integrable (fun x => ‖f x - m‖ ^ n) μ :=
    hdom.mono' ((hf.sub aestronglyMeasurable_const).norm.pow n)
      (hbound.mono fun x hx => by rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)])
  refine ⟨hi, (integral_mono_ae hi hdom hbound).trans_eq ?_⟩
  rw [integral_const_mul, integral_add (hB.const_mul _) (integrable_const _), integral_const_mul]
  rw [integral_const, smul_eq_mul]

end MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Even moments around a bounded centre.** Let `n ≠ 0` be even, `|f| ≤ a B` almost everywhere
(so `a B ≥ 0` there), `|m| ≤ b`, and `a ^ n ∫ B ^ n ≤ c ^ n`. Then `(f - m) ^ n` is integrable and
`∫ (f - m) ^ n ≤ (2 (c + b)) ^ n`. -/
theorem integrable_and_integral_sub_pow_le_of_abs_le_mul {f B : Ω → ℝ} {a b c m : ℝ} {n : ℕ}
    (hn : Even n) (hn0 : n ≠ 0) (hc : 0 ≤ c) (hf : AEStronglyMeasurable f P)
    (hfB : ∀ᵐ ω ∂P, |f ω| ≤ a * B ω)
    (hBi : Integrable (fun ω => B ω ^ n) P) (hBc : a ^ n * ∫ ω, B ω ^ n ∂P ≤ c ^ n)
    (hm : |m| ≤ b) :
    Integrable (fun ω => (f ω - m) ^ n) P ∧
      ∫ ω, (f ω - m) ^ n ∂P ≤ (2 * (c + b)) ^ n := by
  have hb : 0 ≤ b := (abs_nonneg m).trans hm
  obtain ⟨hi, hle⟩ := integrable_and_integral_norm_sub_pow_le_of_ae_norm_le_mul hf
    (by simpa only [Real.norm_eq_abs] using hfB) hBi m
  have he : (fun x => ‖f x - m‖ ^ n) = fun x => (f x - m) ^ n := by
    funext x
    rw [Real.norm_eq_abs, hn.pow_abs]
  rw [he] at hi hle
  rw [Real.norm_eq_abs, probReal_univ, one_mul] at hle
  refine ⟨hi, hle.trans ?_⟩
  have hm' := pow_le_pow_left₀ (abs_nonneg _) hm n
  refine (mul_le_mul_of_nonneg_left (add_le_add hBc hm') (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_add_pow_le hc hb hn0) (by positivity)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _))
    (pow_nonneg (add_nonneg hc hb) _)

end ProbabilityTheory
