/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.PowSum

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Moments of nested integrals

For random measures `μ ω`, a bound `‖X‖ ≤ |a| + c |b|` gives a bound of the nested second moment
`E ∫ ‖X‖² ∂(μ ω)` by those of `a` and `b`. The nested mean is at most the square root of the nested
second moment. The nested moments of order `p` of a sum are bounded by those of the terms.

## Main declarations

* `MeasureTheory.integral_integral_norm_sq_le_of_norm_le_add`.
* `MeasureTheory.integrable_and_abs_integral_integral_le_sqrt`.
* `MeasureTheory.integral_integral_norm_add_pow_le`.
-/

@[expose] public section

namespace MeasureTheory

/-- **Two-term triangle inequality in `L²` for nested integrals:** if `‖X‖ ≤ |a| + c |b|` and the
nested second moments of `a` and `b` are finite, then so is that of `X`, and
`E ∫ ‖X‖² ∂(μ ω) ≤ 2 E ∫ a² ∂(μ ω) + 2 c² E ∫ b² ∂(μ ω)`. -/
theorem integral_integral_norm_sq_le_of_norm_le_add {Ω Γ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] [NormedAddCommGroup E] {P : Measure Ω} {μ : Ω → Measure Γ}
    {X : Ω → Γ → E} {a b : Ω → Γ → ℝ} {c : ℝ}
    (hXm : AEStronglyMeasurable (fun ω => ∫ x, ‖X ω x‖ ^ 2 ∂μ ω) P)
    (hX : ∀ ω x, ‖X ω x‖ ≤ |a ω x| + c * |b ω x|)
    (ha : ∀ ω, Integrable (fun x => a ω x ^ 2) (μ ω))
    (hb : ∀ ω, Integrable (fun x => b ω x ^ 2) (μ ω))
    (hai : Integrable (fun ω => ∫ x, a ω x ^ 2 ∂μ ω) P)
    (hbi : Integrable (fun ω => ∫ x, b ω x ^ 2 ∂μ ω) P) :
    Integrable (fun ω => ∫ x, ‖X ω x‖ ^ 2 ∂μ ω) P ∧
      ∫ ω, ∫ x, ‖X ω x‖ ^ 2 ∂μ ω ∂P ≤
        2 * ∫ ω, ∫ x, a ω x ^ 2 ∂μ ω ∂P + 2 * c ^ 2 * ∫ ω, ∫ x, b ω x ^ 2 ∂μ ω ∂P := by
  have hdom := (hai.const_mul 2).add (hbi.const_mul (2 * c ^ 2))
  have hle (ω : Ω) : ∫ x, ‖X ω x‖ ^ 2 ∂μ ω ≤
      2 * ∫ x, a ω x ^ 2 ∂μ ω + 2 * c ^ 2 * ∫ x, b ω x ^ 2 ∂μ ω := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((ha ω).const_mul _) ((hb ω).const_mul _)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (((ha ω).const_mul _).add ((hb ω).const_mul _)) (Filter.Eventually.of_forall fun x => ?_)
    refine (pow_le_pow_left₀ (norm_nonneg _) (hX ω x) 2).trans (add_sq_le.trans_eq ?_)
    rw [mul_pow, sq_abs, sq_abs]
    ring
  have h0 (ω : Ω) : 0 ≤ ∫ x, ‖X ω x‖ ^ 2 ∂μ ω := integral_nonneg fun _ => sq_nonneg _
  have hi := hdom.mono' hXm (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (h0 ω)]
    exact hle ω)
  refine ⟨hi, (integral_mono hi hdom hle).trans_eq ?_⟩
  exact (integral_add (hai.const_mul _) (hbi.const_mul _)).trans
    (by rw [integral_const_mul, integral_const_mul])

/-- **Moments of a sum for nested integrals:** if the nested moments of order `p` of `X` and `Y`
are finite, then so is that of `X + Y`, and
`E ∫ ‖X + Y‖^p ∂(μ ω) ≤ 2^{p-1} (E ∫ ‖X‖^p ∂(μ ω) + E ∫ ‖Y‖^p ∂(μ ω))`. -/
theorem integral_integral_norm_add_pow_le {Ω Γ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] [NormedAddCommGroup E] {P : Measure Ω} {μ : Ω → Measure Γ}
    {X Y : Ω → Γ → E} {p : ℕ}
    (hm : AEStronglyMeasurable (fun ω => ∫ x, ‖X ω x + Y ω x‖ ^ p ∂μ ω) P)
    (hX : ∀ ω, AEStronglyMeasurable (X ω) (μ ω)) (hY : ∀ ω, AEStronglyMeasurable (Y ω) (μ ω))
    (hXp : ∀ ω, Integrable (fun x => ‖X ω x‖ ^ p) (μ ω))
    (hYp : ∀ ω, Integrable (fun x => ‖Y ω x‖ ^ p) (μ ω))
    (hXi : Integrable (fun ω => ∫ x, ‖X ω x‖ ^ p ∂μ ω) P)
    (hYi : Integrable (fun ω => ∫ x, ‖Y ω x‖ ^ p ∂μ ω) P) :
    Integrable (fun ω => ∫ x, ‖X ω x + Y ω x‖ ^ p ∂μ ω) P ∧
      ∫ ω, ∫ x, ‖X ω x + Y ω x‖ ^ p ∂μ ω ∂P ≤
        2 ^ (p - 1) * ((∫ ω, ∫ x, ‖X ω x‖ ^ p ∂μ ω ∂P) + ∫ ω, ∫ x, ‖Y ω x‖ ^ p ∂μ ω ∂P) := by
  have hle (ω : Ω) :=
    (ProbabilityTheory.integral_norm_add_pow_le (hX ω) (hY ω) (hXp ω) (hYp ω)).2
  have hdom := (hXi.add hYi).const_mul (2 ^ (p - 1) : ℝ)
  have hi := hdom.mono' hm (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
    exact hle ω)
  refine ⟨hi, (integral_mono hi hdom hle).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hXi hYi]

/-- **Cauchy–Schwarz for a mean of means:** under probability measures, a nested mean with a finite
nested second moment exists, and its absolute value is at most the square root of that moment. -/
theorem integrable_and_abs_integral_integral_le_sqrt {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure Γ}
    [∀ ω, IsProbabilityMeasure (μ ω)] {U : Ω → Γ → ℝ} (hU : ∀ ω, MemLp (U ω) 2 (μ ω))
    (hUm : AEStronglyMeasurable (fun ω => ∫ x, U ω x ∂(μ ω)) P)
    (hUi : Integrable (fun ω => ∫ x, U ω x ^ 2 ∂(μ ω)) P) :
    Integrable (fun ω => ∫ x, U ω x ∂(μ ω)) P ∧
      |∫ ω, ∫ x, U ω x ∂(μ ω) ∂P| ≤ Real.sqrt (∫ ω, ∫ x, U ω x ^ 2 ∂(μ ω) ∂P) := by
  have h := ProbabilityTheory.abs_integral_integral_mul_le_of_integral_sq_le
    (V := fun _ _ => (1 : ℝ)) hU (fun _ => memLp_const _) (by simpa only [mul_one] using hUm) hUi
    (by simpa only [one_pow, integral_const, probReal_univ, one_smul] using integrable_const _)
    (Real.sqrt_nonneg _) zero_le_one
    (Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)).ge
    (by simp only [one_pow, integral_const, probReal_univ, one_smul, le_refl])
  simpa only [mul_one] using h

end MeasureTheory
