/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import Mathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.PowSum

/-!
# Moments of a bounded random variable

For a probability measure `ν` and a random variable `f` with values in `[a, b]` almost everywhere:

* `MeasureTheory.integral_mem_Icc_of_ae_mem_Icc`: the mean `∫ f dν` lies in `[a, b]`;
* `MeasureTheory.integrable_and_integral_norm_pow_le_of_ae_norm_le`: if `‖f‖ ≤ R`, then
  `∫ ‖f‖ ^ n dν ≤ R ^ n`;
* `MeasureTheory.integral_sub_integral_pow_le_of_ae_mem_Icc` (pointwise form
  `ae_norm_sub_integral_pow_le_of_ae_mem_Icc`): the centred moment satisfies
  `∫ (f - ∫ f) ^ (2 k) dν ≤ ((b - a) ^ 2) ^ k`;
* `MeasureTheory.integral_sub_pow_le_two_pow_mul_add`: the moment around any `c` splits as
  `∫ (f - c) ^ (2 k) ≤ 2 ^ (2 k - 1) (∫ (f - ∫ f) ^ (2 k) + (∫ f - c) ^ (2 k))`.
* `MeasureTheory.integral_abs_pow_le_of_abs_sub_le`: if `|Y - X| ≤ c`, then
  `∫ |Y| ^ k ≤ 2 ^ (k - 1) (∫ |X| ^ k + c ^ k)`; here the variables need not be bounded.

In Talagrand's Section 4.5 these give the deterministic bounds on Gibbs moments of an overlap on
a ball and split a Gibbs-and-disorder moment into a Gibbs part and a disorder part.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
  {a b : ℝ}

/-- The mean of a random variable with values in `[a, b]` lies in `[a, b]`. -/
theorem integral_mem_Icc_of_ae_mem_Icc (hf : AEStronglyMeasurable f ν)
    (hab : ∀ᵐ x ∂ν, f x ∈ Icc a b) : ∫ x, f x ∂ν ∈ Icc a b :=
  Convex.integral_mem (convex_Icc a b) isClosed_Icc hab <| Integrable.of_bound hf (max |a| |b|)
    (hab.mono fun x hx => by rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hx.1 hx.2)

/-- **Absolute moments of a bounded variable:** if `‖f‖ ≤ R` almost everywhere for a probability
measure, then `‖f‖ ^ n` is integrable with a mean of at most `R ^ n`. -/
theorem integrable_and_integral_norm_pow_le_of_ae_norm_le {E : Type*} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f ν) {R : ℝ} (hR : ∀ᵐ x ∂ν, ‖f x‖ ≤ R) (n : ℕ) :
    Integrable (fun x => ‖f x‖ ^ n) ν ∧ ∫ x, ‖f x‖ ^ n ∂ν ≤ R ^ n := by
  have h : ∀ᵐ x ∂ν, ‖f x‖ ^ n ≤ R ^ n := hR.mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx n
  have hi : Integrable (fun x => ‖f x‖ ^ n) ν :=
    .of_bound (hf.norm.pow n) (R ^ n) (h.mono fun x hx => by simpa using hx)
  exact ⟨hi, (integral_mono_ae hi (integrable_const _) h).trans_eq (by simp)⟩

/-- Pointwise form of the centred-moment bound: if `f ∈ [a, b]` almost everywhere then
`‖(f - ∫ f) ^ (2 k)‖ ≤ ((b - a) ^ 2) ^ k` almost everywhere. -/
theorem ae_norm_sub_integral_pow_le_of_ae_mem_Icc (hf : AEStronglyMeasurable f ν)
    (hab : ∀ᵐ x ∂ν, f x ∈ Icc a b) (k : ℕ) :
    ∀ᵐ x ∂ν, ‖(f x - ∫ y, f y ∂ν) ^ (2 * k)‖ ≤ ((b - a) ^ 2) ^ k := by
  have hm := integral_mem_Icc_of_ae_mem_Icc hf hab
  filter_upwards [hab] with x hx
  rw [Real.norm_eq_abs, pow_mul, abs_pow, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (b - a)]
  refine pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) k
  rw [abs_of_nonneg (by linarith [hx.1, hx.2] : 0 ≤ b - a)]
  exact abs_sub_le_iff.2 ⟨by linarith [hx.2, hm.1], by linarith [hx.1, hm.2]⟩

/-- **Centred moments of a bounded variable:** if `f ∈ [a, b]` almost everywhere then
`∫ (f - ∫ f) ^ (2 k) dν ≤ ((b - a) ^ 2) ^ k`. -/
theorem integral_sub_integral_pow_le_of_ae_mem_Icc (hf : AEStronglyMeasurable f ν)
    (hab : ∀ᵐ x ∂ν, f x ∈ Icc a b) (k : ℕ) :
    ∫ x, (f x - ∫ y, f y ∂ν) ^ (2 * k) ∂ν ≤ ((b - a) ^ 2) ^ k := by
  have := norm_integral_le_of_ae_norm_le (μ := ν)
    (ae_norm_sub_integral_pow_le_of_ae_mem_Icc hf hab k)
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-- **Splitting a moment around a constant** into the centred moment and the distance of the mean:
`∫ (f - c) ^ (2 k) ≤ 2 ^ (2 k - 1) (∫ (f - ∫ f) ^ (2 k) + (∫ f - c) ^ (2 k))`, for `f ∈ [a, b]`
almost everywhere. This is `ProbabilityTheory.integral_add_pow_two_mul_le` for `f - ∫ f` and the
constant `∫ f - c`. -/
theorem integral_sub_pow_le_two_pow_mul_add (hf : AEStronglyMeasurable f ν)
    (hab : ∀ᵐ x ∂ν, f x ∈ Icc a b) (c : ℝ) (k : ℕ) :
    ∫ x, (f x - c) ^ (2 * k) ∂ν ≤
      2 ^ (2 * k - 1) * (∫ x, (f x - ∫ y, f y ∂ν) ^ (2 * k) ∂ν + (∫ y, f y ∂ν - c) ^ (2 * k)) := by
  have hbd : Integrable (fun x => (f x - ∫ y, f y ∂ν) ^ (2 * k)) ν :=
    Integrable.of_bound ((hf.sub aestronglyMeasurable_const).pow _) _
      (ae_norm_sub_integral_pow_le_of_ae_mem_Icc hf hab k)
  have h := (ProbabilityTheory.integral_add_pow_two_mul_le (hf.sub aestronglyMeasurable_const)
    aestronglyMeasurable_const hbd (integrable_const ((∫ y, f y ∂ν - c) ^ (2 * k)))).2
  simpa using h

/-- **Moments of a perturbed variable:** if `|Y - X| ≤ c` almost everywhere for a probability
measure and `|X| ^ k` is integrable, then `|Y| ^ k` is integrable and
`∫ |Y| ^ k ≤ 2 ^ (k - 1) (∫ |X| ^ k + c ^ k)`. -/
theorem integral_abs_pow_le_of_abs_sub_le {X Y : α → ℝ} {c : ℝ} {k : ℕ}
    (hY : AEStronglyMeasurable Y ν) (h : ∀ᵐ x ∂ν, |Y x - X x| ≤ c)
    (hX : Integrable (fun x => |X x| ^ k) ν) :
    Integrable (fun x => |Y x| ^ k) ν ∧
      ∫ x, |Y x| ^ k ∂ν ≤ 2 ^ (k - 1) * (∫ x, |X x| ^ k ∂ν + c ^ k) := by
  have hle := h.mono fun x hx => abs_pow_le_of_abs_sub_le hx k
  have hi := (hX.add (integrable_const (c ^ k))).const_mul (2 ^ (k - 1))
  have hY' : Integrable (fun x => |Y x| ^ k) ν :=
    hi.mono' ((continuous_abs.comp_aestronglyMeasurable hY).pow k) (hle.mono fun x hx => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  refine ⟨hY', (integral_mono_ae hY' hi hle).trans_eq ?_⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add hX (integrable_const _),
    integral_const, probReal_univ, one_smul]

end MeasureTheory
