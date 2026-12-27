/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Integrals of hyperbolic functions

For a measure `μ`, the integrals of `sinh (u + h)` and `cosh (u + h)` (with a vector-valued
weight) are linear combinations of the integrals of `exp (±u)`; the integral of `cosh u` is at
least the total mass, and `|∫ sinh u| ≤ ∫ cosh u`. If `∫ exp (±u)` is close to `E exp (±w)`, then
`∫ sinh (u + h) / ∫ cosh (u + h)` is close to `tanh (w + h)`. For a finite measure on a finite
space every function is integrable, so the hypotheses hold by `Integrable.of_finite`.
-/

@[expose] public section

open MeasureTheory

section General

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure α)

/-- The integral of `sinh (u + h) • Ψ` in terms of the integrals of `exp (±u) • Ψ`. -/
theorem integral_sinh_add_smul (Ψ : α → E) (u : α → ℝ) (h : ℝ)
    (hp : Integrable (fun a => Real.exp (u a) • Ψ a) μ)
    (hm : Integrable (fun a => Real.exp (-u a) • Ψ a) μ) :
    ∫ a, Real.sinh (u a + h) • Ψ a ∂μ =
      (2 : ℝ)⁻¹ • (Real.exp h • (∫ a, Real.exp (u a) • Ψ a ∂μ) -
        Real.exp (-h) • ∫ a, Real.exp (-u a) • Ψ a ∂μ) := by
  have heq : (fun a => Real.sinh (u a + h) • Ψ a) = fun a => (2 : ℝ)⁻¹ •
      (Real.exp h • (Real.exp (u a) • Ψ a) - Real.exp (-h) • (Real.exp (-u a) • Ψ a)) := by
    ext a
    rw [Real.sinh_add_eq_exp, smul_smul, smul_smul, ← sub_smul, smul_smul]
    congr 1
    ring
  have h1 : Integrable (fun a => Real.exp h • (Real.exp (u a) • Ψ a)) μ := hp.smul _
  have h2 : Integrable (fun a => Real.exp (-h) • (Real.exp (-u a) • Ψ a)) μ := hm.smul _
  rw [heq, integral_smul, integral_sub h1 h2, integral_smul, integral_smul]

/-- The integral of `cosh (u + h) • Ψ` in terms of the integrals of `exp (±u) • Ψ`. -/
theorem integral_cosh_add_smul (Ψ : α → E) (u : α → ℝ) (h : ℝ)
    (hp : Integrable (fun a => Real.exp (u a) • Ψ a) μ)
    (hm : Integrable (fun a => Real.exp (-u a) • Ψ a) μ) :
    ∫ a, Real.cosh (u a + h) • Ψ a ∂μ =
      (2 : ℝ)⁻¹ • (Real.exp h • (∫ a, Real.exp (u a) • Ψ a ∂μ) +
        Real.exp (-h) • ∫ a, Real.exp (-u a) • Ψ a ∂μ) := by
  have heq : (fun a => Real.cosh (u a + h) • Ψ a) = fun a => (2 : ℝ)⁻¹ •
      (Real.exp h • (Real.exp (u a) • Ψ a) + Real.exp (-h) • (Real.exp (-u a) • Ψ a)) := by
    ext a
    rw [Real.cosh_add_eq_exp, smul_smul, smul_smul, ← add_smul, smul_smul]
    congr 1
    ring
  have h1 : Integrable (fun a => Real.exp h • (Real.exp (u a) • Ψ a)) μ := hp.smul _
  have h2 : Integrable (fun a => Real.exp (-h) • (Real.exp (-u a) • Ψ a)) μ := hm.smul _
  rw [heq, integral_smul, integral_add h1 h2, integral_smul, integral_smul]

/-- The total mass of a finite measure is at most `∫ cosh u`. -/
theorem measureReal_univ_le_integral_cosh [IsFiniteMeasure μ] {u : α → ℝ}
    (hu : Integrable (fun a => Real.cosh (u a)) μ) :
    μ.real Set.univ ≤ ∫ a, Real.cosh (u a) ∂μ := by
  have h1 : μ.real Set.univ = ∫ _ : α, (1 : ℝ) ∂μ := by simp
  rw [h1]
  exact integral_mono (integrable_const 1) hu fun a => Real.one_le_cosh (u a)

/-- `|∫ sinh u| ≤ ∫ cosh u` as soon as `cosh u` is integrable. -/
theorem abs_integral_sinh_le_integral_cosh_of_integrable {u : α → ℝ}
    (hu : Integrable (fun a => Real.cosh (u a)) μ) :
    |∫ a, Real.sinh (u a) ∂μ| ≤ ∫ a, Real.cosh (u a) ∂μ :=
  abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    hu (ae_of_all _ fun a => Real.abs_sinh_le_cosh (u a)))

/-- `∫ cosh u > 0` for a nonzero finite measure. -/
theorem integral_cosh_pos [IsFiniteMeasure μ] [NeZero μ] {u : α → ℝ}
    (hu : Integrable (fun a => Real.cosh (u a)) μ) : 0 < ∫ a, Real.cosh (u a) ∂μ :=
  measureReal_univ_pos.trans_le (measureReal_univ_le_integral_cosh μ hu)

/-- `|(∫ sinh u) / ∫ cosh u| ≤ 1` for a nonzero finite measure. -/
theorem abs_integral_sinh_div_integral_cosh_le_of_integrable [IsFiniteMeasure μ] [NeZero μ]
    {u : α → ℝ} (hu : Integrable (fun a => Real.cosh (u a)) μ) :
    |(∫ a, Real.sinh (u a) ∂μ) / ∫ a, Real.cosh (u a) ∂μ| ≤ 1 := by
  have hD := integral_cosh_pos μ hu
  rw [abs_div, abs_of_pos hD, div_le_one hD]
  exact abs_integral_sinh_le_integral_cosh_of_integrable μ hu

/-- If `exp u` and `exp (-u)` are integrable, so is `cosh (u + h)`. -/
theorem integrable_cosh_add {u : α → ℝ} (hp : Integrable (fun a => Real.exp (u a)) μ)
    (hm : Integrable (fun a => Real.exp (-u a)) μ) (h : ℝ) :
    Integrable (fun a => Real.cosh (u a + h)) μ := by
  have h1 : Integrable (fun a => Real.exp h * Real.exp (u a) + Real.exp (-h) * Real.exp (-u a)) μ :=
    (hp.const_mul _).add (hm.const_mul _)
  simpa only [Real.cosh_add_eq_exp] using h1.div_const 2

/-- **A hyperbolic ratio under an approximation of `exp (±u)`.** If `∫ exp (±u)` is close to
`E * exp (±w)` for one number `E`, then `∫ sinh (u + h) / ∫ cosh (u + h)` is close to
`tanh (w + h)`. -/
theorem abs_integral_sinh_div_integral_cosh_sub_tanh_le [IsProbabilityMeasure μ] {u : α → ℝ}
    (hp : Integrable (fun a => Real.exp (u a)) μ) (hm : Integrable (fun a => Real.exp (-u a)) μ)
    (E w h : ℝ) :
    |(∫ a, Real.sinh (u a + h) ∂μ) / (∫ a, Real.cosh (u a + h) ∂μ) - Real.tanh (w + h)| ≤
      2 * Real.cosh h * (|(∫ a, Real.exp (u a) ∂μ) - E * Real.exp w| +
        |(∫ a, Real.exp (-u a) ∂μ) - E * Real.exp (-w)|) := by
  have hS := integral_sinh_add_smul μ (fun _ => (1 : ℝ)) u h (by simpa using hp) (by simpa using hm)
  have hC := integral_cosh_add_smul μ (fun _ => (1 : ℝ)) u h (by simpa using hp) (by simpa using hm)
  simp only [smul_eq_mul, mul_one] at hS hC
  have hB : 1 ≤ ∫ a, Real.cosh (u a + h) ∂μ := by
    simpa using measureReal_univ_le_integral_cosh μ (integrable_cosh_add μ hp hm h)
  have ht := (Real.abs_tanh_lt_one (w + h)).le
  set D₁ := (∫ a, Real.exp (u a) ∂μ) - E * Real.exp w
  set D₂ := (∫ a, Real.exp (-u a) ∂μ) - E * Real.exp (-w)
  have hdiff : (∫ a, Real.sinh (u a + h) ∂μ) - Real.tanh (w + h) * ∫ a, Real.cosh (u a + h) ∂μ =
      (Real.exp h * D₁ - Real.exp (-h) * D₂) / 2 -
        Real.tanh (w + h) * ((Real.exp h * D₁ + Real.exp (-h) * D₂) / 2) := by
    have h0 : Real.sinh (w + h) = Real.tanh (w + h) * Real.cosh (w + h) := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    rw [Real.sinh_add_eq_exp, Real.cosh_add_eq_exp] at h0
    rw [hS, hC]
    linear_combination E * h0
  have hpos := one_pos.trans_le hB
  rw [div_sub' hpos.ne', mul_comm (∫ a, Real.cosh (u a + h) ∂μ), hdiff, abs_div, abs_of_pos hpos]
  refine (div_le_self (abs_nonneg _) hB).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul]
  have h1 := Real.abs_exp_mul_sub_exp_neg_mul_div_two_le h D₁ D₂
  have h2 := Real.abs_exp_mul_add_exp_neg_mul_div_two_le h D₁ D₂
  have h3 := mul_le_mul ht h2 (abs_nonneg _) zero_le_one
  linarith

/-- **A hyperbolic ratio with a linear factor.** If `∫ S exp (±u)` is close to
`± c E exp (±w)` and `∫ exp (±u)` is close to `E exp (±w)`, with `|c| ≤ 1`, then
`∫ S cosh (u + h) / ∫ cosh (u + h)` is close to `c` times `∫ sinh (u + h) / ∫ cosh (u + h)`. -/
theorem abs_integral_mul_cosh_div_integral_cosh_sub_le [IsProbabilityMeasure μ] {S u : α → ℝ}
    (hp : Integrable (fun a => Real.exp (u a)) μ) (hm : Integrable (fun a => Real.exp (-u a)) μ)
    (hSp : Integrable (fun a => S a * Real.exp (u a)) μ)
    (hSm : Integrable (fun a => S a * Real.exp (-u a)) μ) {c : ℝ} (hc : |c| ≤ 1) (E w h : ℝ) :
    |(∫ a, S a * Real.cosh (u a + h) ∂μ) / (∫ a, Real.cosh (u a + h) ∂μ) -
        c * ((∫ a, Real.sinh (u a + h) ∂μ) / ∫ a, Real.cosh (u a + h) ∂μ)| ≤
      Real.cosh h * ((|(∫ a, Real.exp (u a) ∂μ) - E * Real.exp w| +
          |(∫ a, Real.exp (-u a) ∂μ) - E * Real.exp (-w)|) +
        (|(∫ a, S a * Real.exp (u a) ∂μ) - c * E * Real.exp w| +
          |(∫ a, S a * Real.exp (-u a) ∂μ) + c * E * Real.exp (-w)|)) := by
  have hS := integral_sinh_add_smul μ (fun _ => (1 : ℝ)) u h (by simpa using hp) (by simpa using hm)
  have hC := integral_cosh_add_smul μ S u h (by simpa only [smul_eq_mul, mul_comm] using hSp)
    (by simpa only [smul_eq_mul, mul_comm] using hSm)
  simp only [smul_eq_mul, mul_one, mul_comm _ (S _)] at hS hC
  have hB : 1 ≤ ∫ a, Real.cosh (u a + h) ∂μ := by
    simpa using measureReal_univ_le_integral_cosh μ (integrable_cosh_add μ hp hm h)
  set D₁ := (∫ a, Real.exp (u a) ∂μ) - E * Real.exp w
  set D₂ := (∫ a, Real.exp (-u a) ∂μ) - E * Real.exp (-w)
  set D₃ := (∫ a, S a * Real.exp (u a) ∂μ) - c * E * Real.exp w
  set D₄ := (∫ a, S a * Real.exp (-u a) ∂μ) + c * E * Real.exp (-w)
  have hdiff : (∫ a, S a * Real.cosh (u a + h) ∂μ) - c * ∫ a, Real.sinh (u a + h) ∂μ =
      (Real.exp h * (D₃ - c * D₁) + Real.exp (-h) * (D₄ + c * D₂)) / 2 := by
    rw [hS, hC]; ring
  have hpos := one_pos.trans_le hB
  rw [← mul_div_assoc, ← sub_div, hdiff, abs_div, abs_of_pos hpos]
  refine (div_le_self (abs_nonneg _) hB).trans
    ((Real.abs_exp_mul_add_exp_neg_mul_div_two_le h _ _).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Real.cosh_pos h).le
  have hb (a b : ℝ) : |a| + |c * b| ≤ |a| + |b| := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg b)]
  linarith [(abs_sub D₃ (c * D₁)).trans (hb D₃ D₁), (abs_add_le D₄ (c * D₂)).trans (hb D₄ D₂)]

end General

section Finite

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α)
  [IsProbabilityMeasure μ] [Finite α]

/-- `1 ≤ ∫ cosh u` against a finite probability measure. -/
theorem one_le_integral_cosh (u : α → ℝ) : 1 ≤ ∫ a, Real.cosh (u a) ∂μ := by
  simpa using measureReal_univ_le_integral_cosh μ (u := u) Integrable.of_finite

end Finite
