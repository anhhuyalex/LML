/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The uniform-cost weight law (Talagrand, Section 7.4)

In Talagrand's assignment problem the costs `c(i, j)` are i.i.d. uniform on `[0, 1]` and the
weights are `a(i, j) = exp (-βN c(i, j))`. With `γ = βN`, the law of one weight is the image of
the uniform law on `[0, 1]` under `x ↦ exp (-γ x)`. The estimates of Section 7.4 use only four
properties of this law:

* (W0) `0 < a ≤ 1` almost surely (`ae_map_exp_neg_mul`);
* (W1) `E a ≤ 1 / γ` (`integral_map_exp_neg_mul_le`);
* (W2) `E a² ≤ 1 / (2γ)` (`integral_sq_map_exp_neg_mul_le`);
* (W3) `E exp (-λ a) ≤ λ ^ (-1 / (2γ))` for `γ ≥ 1` and `λ ≥ 1`
  (`integral_exp_neg_mul_map_exp_neg_mul_le`, Lemma 7.4.9).

The moments come from Lemma 7.4.2, (7.39) (`integral_rpow_map_exp_neg_mul`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemmas 7.4.2 and 7.4.9.
-/

@[expose] public section

open Real MeasureTheory

namespace SpinGlasses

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

/-- **Talagrand, Lemma 7.4.9.** For `γ ≥ 1` (the book's `βN ≥ 1`) and `λ ≥ 1`,
`E exp (-λ exp (-γ X)) ≤ exp (-log λ / (2γ))` for `X` uniform on `[0, 1]`. Two cases, as in the
book: for `λ ≤ exp γ` the weight `λ exp (-γ X)` is at least `1` with probability `log λ / γ`, and
for `λ ≥ exp γ` the weight is at least `λ exp (-γ) ≥ log λ / γ`. The book obtains the last
inequality from the monotonicity of `x / log x` on `[e, ∞)`; here it follows from
`exp y ≥ 1 + y` and `(γ - 1)(log λ - γ) ≥ 0`. -/
theorem integral_exp_neg_mul_exp_neg_le {γ l : ℝ} (hγ : 1 ≤ γ) (hl : 1 ≤ l) :
    ∫ x in (0 : ℝ)..1, exp (-(l * exp (-(γ * x)))) ≤ exp (-(log l / (2 * γ))) := by
  have hγ0 : 0 < γ := by linarith
  have hlog : 0 ≤ log l := log_nonneg hl
  have hcont : Continuous fun x : ℝ => exp (-(l * exp (-(γ * x)))) := by fun_prop
  rcases le_or_gt (log l) γ with hsmall | hlarge
  · -- The book's first case, `λ ≤ exp (βN)`.
    set s := log l / γ with hs
    have hs0 : 0 ≤ s := div_nonneg hlog hγ0.le
    have hs1 : s ≤ 1 := (div_le_one hγ0).2 hsmall
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h₁ : ∫ x in (0 : ℝ)..s, exp (-(l * exp (-(γ * x)))) ≤ s / 2 := by
      have := intervalIntegral.integral_mono_on hs0 (hcont.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume) (c := (1 / 2 : ℝ))) fun x hx => ?_
      · simpa [div_eq_inv_mul, mul_comm] using this
      refine (exp_le_exp.2 (neg_le_neg ?_)).trans exp_neg_one_lt_half.le
      have : -(γ * x) ≥ -log l := by
        have := mul_le_mul_of_nonneg_left hx.2 hγ0.le
        rw [hs, mul_div_cancel₀ _ hγ0.ne'] at this; linarith
      calc (1 : ℝ) = l * exp (-log l) := by rw [exp_neg, exp_log (by linarith)]; field_simp
        _ ≤ l * exp (-(γ * x)) := by gcongr
    have h₂ : ∫ x in s..1, exp (-(l * exp (-(γ * x)))) ≤ 1 - s := by
      have := intervalIntegral.integral_mono_on hs1 (hcont.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun x _ => ?_
      · simpa using this
      rw [exp_le_one_iff, neg_nonpos]; positivity
    calc _ ≤ s / 2 + (1 - s) := add_le_add h₁ h₂
      _ = 1 + (-(s / 2)) := by ring
      _ ≤ exp (-(s / 2)) := by linarith [add_one_le_exp (-(s / 2))]
      _ = exp (-(log l / (2 * γ))) := by rw [hs, div_div, mul_comm γ 2]
  · -- The book's second case, `λ ≥ exp (βN)`: then `λ exp (-βN) ≥ log λ / (βN)`.
    have hkey : log l / γ ≤ l * exp (-γ) := by
      have h1 : log l - γ + 1 ≤ exp (log l - γ) := by linarith [add_one_le_exp (log l - γ)]
      rw [exp_sub, exp_log (by linarith), le_div_iff₀ (exp_pos γ)] at h1
      rw [div_le_iff₀ hγ0, exp_neg, show l * (exp γ)⁻¹ * γ = γ * l / exp γ by ring,
        le_div_iff₀ (exp_pos γ)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hγ0.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hγ) (sub_nonneg.2 hlarge.le)) (exp_pos γ).le]
    have := intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := exp (-(l * exp (-γ))))) fun x hx => by
        gcongr; nlinarith [hx.2]
    have h2 : log l / (2 * γ) ≤ log l / γ := div_le_div_of_nonneg_left hlog hγ0 (by linarith)
    calc _ ≤ ∫ x in (0 : ℝ)..1, exp (-(l * exp (-γ))) := this
      _ = exp (-(l * exp (-γ))) := by simp
      _ ≤ _ := exp_le_exp.2 (by linarith)

/-- The law of the weight `a = exp (-γ X)` for `X` uniform on `[0, 1]` (Talagrand (7.6) with
`γ = βN`). -/
local notation "ρ[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- The weight law is a probability measure. -/
theorem isProbabilityMeasure_map_exp_neg_mul (γ : ℝ) : IsProbabilityMeasure ρ[γ] := by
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

/-- **(W3), Lemma 7.4.9 for the law.** `E exp (-λ a) ≤ λ ^ (-1 / (2γ))` for `γ ≥ 1`, `λ ≥ 1`;
this is the book's `exp (-log λ / (2βN))`. -/
theorem integral_exp_neg_mul_map_exp_neg_mul_le {γ l : ℝ} (hγ : 1 ≤ γ) (hl : 1 ≤ l) :
    ∫ a, exp (-(l * a)) ∂ρ[γ] ≤ l ^ (-(2 * γ)⁻¹) := by
  rw [integral_map_exp_neg_mul (g := fun a => exp (-(l * a))) (by fun_prop),
    rpow_def_of_pos (by linarith)]
  refine (integral_exp_neg_mul_exp_neg_le hγ hl).trans_eq ?_
  congr 1
  ring

end SpinGlasses
