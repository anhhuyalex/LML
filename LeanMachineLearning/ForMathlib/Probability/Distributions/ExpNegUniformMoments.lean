/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The law of `exp (-γ X)` for `X` uniform on `[0, 1]`

If `X` is uniform on `[0, 1]` and `γ ≥ 0`, the weight `a = exp (-γ X)` takes values in
`[exp (-γ), 1]`. This file computes its moments. In Talagrand's assignment problem
(*Mean Field Models for Spin Glasses*, Vol. I, Chapter 7) the costs are uniform and the weights are
`exp (-βN c)`, so `γ = βN`; nothing here depends on that model.

## Main declarations

* `ProbabilityTheory.integral_exp_neg_mul`, `ProbabilityTheory.integral_exp_neg_mul_le`:
  `∫₀¹ exp (-t x) dx = (1 - exp (-t)) / t ≤ 1 / t` (Talagrand (7.39)).
* `ProbabilityTheory.ae_map_exp_neg_mul_mem_Icc`, `ProbabilityTheory.ae_map_exp_neg_mul`: support.
* `ProbabilityTheory.integral_rpow_map_exp_neg_mul`: `E a^p = (1 - exp (-pγ)) / (pγ)`
  (Talagrand, Lemma 7.4.2), with the bounds `integral_map_exp_neg_mul_le` (`E a ≤ 1 / γ`) and
  `integral_sq_map_exp_neg_mul_le` (`E a² ≤ 1 / (2γ)`).
* `ProbabilityTheory.integral_sub_exp_neg_mul_le`: `0 ≤ E[exp (-γ₁ X) - exp (-γ₂ X)] ≤ 1/γ₁ - 1/γ₂`
  for `0 < γ₁ ≤ γ₂`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 7.4.2 and Section 7.6.
-/

@[expose] public section

open Real MeasureTheory

namespace ProbabilityTheory

/-- **Talagrand (7.39), the integral.** `∫₀¹ exp (-t x) dx = (1 - exp (-t)) / t` for `t ≠ 0`. -/
theorem integral_exp_neg_mul {t : ℝ} (ht : t ≠ 0) :
    ∫ x in (0 : ℝ)..1, exp (-(t * x)) = (1 - exp (-t)) / t := by
  rw [intervalIntegral.integral_comp_mul_left (fun y => exp (-y)) ht,
    intervalIntegral.integral_comp_neg (fun y => exp y), integral_exp]
  simp [div_eq_inv_mul]

/-- `∫₀¹ exp (-t x) dx ≤ 1 / t` for `t > 0`. -/
theorem integral_exp_neg_mul_le {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, exp (-(t * x)) ≤ 1 / t := by
  rw [integral_exp_neg_mul ht.ne']
  gcongr
  linarith [exp_pos (-t)]

/-- The law of the weight `a = exp (-γ X)` for `X` uniform on `[0, 1]` (Talagrand (7.6) with
`γ = βN`). -/
local notation "ρ[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- The weight law is a probability measure. -/
instance isProbabilityMeasure_map_exp_neg_mul (γ : ℝ) : IsProbabilityMeasure ρ[γ] := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  infer_instance

/-- Expectations under the weight law are integrals over `[0, 1]`. -/
theorem integral_map_exp_neg_mul {γ : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ a, g a ∂ρ[γ] = ∫ x in (0 : ℝ)..1, g (exp (-(γ * x))) := by
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- At scale `γ ≥ 0`, the weight law is supported on `[exp(-γ), 1]`. -/
theorem ae_map_exp_neg_mul_mem_Icc {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ a ∂ρ[γ], a ∈ Set.Icc (exp (-γ)) 1 := by
  refine (ae_map_iff (by fun_prop) measurableSet_Icc).2
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ⟨exp_le_exp.2 ?_, exp_le_one_iff.2 ?_⟩)
  · linarith [mul_le_mul_of_nonneg_left hx.2 hγ]
  · linarith [mul_nonneg hγ hx.1]

/-- **(W0)** The weights lie in `(0, 1]` for `γ ≥ 0`. -/
theorem ae_map_exp_neg_mul {γ : ℝ} (hγ : 0 ≤ γ) : ∀ᵐ a ∂ρ[γ], a ∈ Set.Ioc 0 1 :=
  (ae_map_exp_neg_mul_mem_Icc hγ).mono fun _ ha => ⟨(exp_pos _).trans_le ha.1, ha.2⟩

/-- **Talagrand, Lemma 7.4.2 (7.39).** `E a^p = (1 - exp (-pγ)) / (pγ)`. -/
theorem integral_rpow_map_exp_neg_mul {γ p : ℝ} (h : p * γ ≠ 0) :
    ∫ a, a ^ p ∂ρ[γ] = (1 - exp (-(p * γ))) / (p * γ) := by
  rw [integral_map_exp_neg_mul (g := fun a => a ^ p) (by fun_prop), ← integral_exp_neg_mul h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [← exp_mul]
  ring_nf

/-- **Talagrand (7.39), the bound.** `E a^p ≤ 1 / (pγ)` for `pγ > 0`. -/
theorem integral_rpow_map_exp_neg_mul_le {γ p : ℝ} (h : 0 < p * γ) :
    ∫ a, a ^ p ∂ρ[γ] ≤ 1 / (p * γ) := by
  rw [integral_rpow_map_exp_neg_mul h.ne']
  gcongr
  linarith [exp_pos (-(p * γ))]

/-- **(W1)** `E a ≤ 1 / γ`. -/
theorem integral_map_exp_neg_mul_le {γ : ℝ} (hγ : 0 < γ) : ∫ a, a ∂ρ[γ] ≤ 1 / γ := by
  simpa using integral_rpow_map_exp_neg_mul_le (p := 1) (γ := γ) (by simpa using hγ)

/-- **(W2)** `E a² ≤ 1 / (2γ)`. -/
theorem integral_sq_map_exp_neg_mul_le {γ : ℝ} (hγ : 0 < γ) :
    ∫ a, a ^ 2 ∂ρ[γ] ≤ 1 / (2 * γ) := by
  have := integral_rpow_map_exp_neg_mul_le (p := 2) (γ := γ) (by positivity)
  simpa using this

/-- **Exact mean-difference bound for uniform-cost weights** (notes Section 4, refuting the
`N/N'` side claim of F9): for `0 < γ₁ ≤ γ₂`,
`0 ≤ E[exp (-γ₁ X) - exp (-γ₂ X)] ≤ 1 / γ₁ - 1 / γ₂`.
Indeed `g(γ) = (1 - exp (-γ)) / γ` has derivative `(γ e^{-γ} - 1 + e^{-γ}) / γ² ∈ [-1/γ², 0]`. -/
theorem integral_sub_exp_neg_mul_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (h12 : γ₁ ≤ γ₂) :
    0 ≤ ∫ x in (0 : ℝ)..1, (exp (-(γ₁ * x)) - exp (-(γ₂ * x))) ∧
      ∫ x in (0 : ℝ)..1, (exp (-(γ₁ * x)) - exp (-(γ₂ * x))) ≤ 1 / γ₁ - 1 / γ₂ := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le h12
  have hcont₁ : Continuous fun x : ℝ => exp (-(γ₁ * x)) := by fun_prop
  have hcont₂ : Continuous fun x : ℝ => exp (-(γ₂ * x)) := by fun_prop
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (exp (-(γ₁ * x)) - exp (-(γ₂ * x))) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
    rw [sub_nonneg]
    exact exp_le_exp.2 (by nlinarith [hx.1])
  refine ⟨hnn, ?_⟩
  rw [intervalIntegral.integral_sub (hcont₁.intervalIntegrable _ _) (hcont₂.intervalIntegrable _ _),
    integral_exp_neg_mul hγ₁.ne', integral_exp_neg_mul hγ₂.ne']
  -- `(1 - e^{-γ₁})/γ₁ - (1 - e^{-γ₂})/γ₂ = (1/γ₁ - 1/γ₂) - (e^{-γ₁}/γ₁ - e^{-γ₂}/γ₂)`
  -- and `e^{-γ}/γ` is decreasing on `(0, ∞)`.
  have hdec : exp (-γ₂) / γ₂ ≤ exp (-γ₁) / γ₁ := by
    refine div_le_div₀ (exp_pos _).le (exp_le_exp.2 (by linarith)) hγ₁ h12
  have hrewrite : (1 - exp (-γ₁)) / γ₁ - (1 - exp (-γ₂)) / γ₂ =
      (1 / γ₁ - 1 / γ₂) - (exp (-γ₁) / γ₁ - exp (-γ₂) / γ₂) := by ring
  linarith

end ProbabilityTheory
