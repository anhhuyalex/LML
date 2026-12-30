/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintCapacity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.HazardLipschitz
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A numerical criterion for the capacity bound of a half-space

For the half-space `[κ, ∞)` the replica-symmetric value of the hard constraint is
`𝔼 log (2 cosh (z √r)) - r (1 - s) / 2 + α 𝔼 log Φ ((√s z - κ) / √(1 - s))`. This file states the
conditions of the capacity bound in terms of four numerical bounds: an upper bound for one average
of `log Φ`, and two-sided bounds for the averages of `log (2 cosh (b z))` for three numbers `b`.
The overlap is parametrized by `a = √(s / (1 - s))`, so that `s = a² / (a² + 1)`, and
`c = 1 / √(1 - s)`.

## Main results

* `SpinGlasses.exists_hardConstraint_value_neg_of_bounds`: from the numerical bounds, a pair
  `(r, s)` with `s = 𝔼 tanh² (z √r)` at which the replica-symmetric value is negative.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-- For the half-space `[κ, ∞)` and `a² + 1 = c²`, `s = a² / c²`, the probability in the
replica-symmetric value is `Φ (a z - κ c)`. -/
theorem measureReal_gaussianReal_sqrt_mem_Ici {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hac : a ^ 2 + 1 = c ^ 2) (κ z : ℝ) :
    (gaussianReal 0 1).real {ξ | √(a ^ 2 / c ^ 2) * z + √(1 - a ^ 2 / c ^ 2) * ξ ∈ Ici κ} =
      cdf (gaussianReal 0 1) (a * z - κ * c) := by
  have h1 : 1 - a ^ 2 / c ^ 2 = (1 / c) ^ 2 := by
    have hsub : c ^ 2 - a ^ 2 = 1 := by rw [← hac, add_sub_cancel_left]
    rw [div_pow, one_pow, one_sub_div (by positivity), hsub]
  have h2 : {ξ | √(a ^ 2 / c ^ 2) * z + √(1 - a ^ 2 / c ^ 2) * ξ ∈ Ici κ} =
      Ici (-(a * z - κ * c)) := by
    ext ξ
    rw [h1, ← div_pow, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    simp only [mem_ofPred_eq, mem_Ici, div_mul_eq_mul_div, one_mul, ← add_div, le_div_iff₀ hc]
    constructor <;> intro h <;> linarith
  rw [h2, measureReal_gaussianReal_Ici_neg]

/-- **A numerical criterion.** Let `a² + 1 = c²` and let `V` be an upper bound of
`𝔼 log Φ (a z - κ c)`. For `0 < b₀ < b₁ < b₂` let `[lᵢ, uᵢ]` contain `𝔼 log (2 cosh (bᵢ z))`, and
suppose that these bounds show that `F b = 𝔼 log (2 cosh (b z)) - b² / (2 c²)` is larger at `b₁`
than at `b₀` and `b₂`. If the bound of the maximum of `F` by extrapolated secant lines, plus `α V`,
is negative, then the replica-symmetric value of the half-space `[κ, ∞)` at the density `α` is
negative for `s = a² / c²` and some `r ≥ 0` with `s = 𝔼 tanh² (z √r)`. -/
theorem exists_hardConstraint_value_neg_of_bounds {κ a c V α b₀ b₁ b₂ l₀ u₀ l₁ u₁ l₂ u₂ : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hac : a ^ 2 + 1 = c ^ 2) (hα : 0 ≤ α)
    (hV : ∫ z, Real.log (cdf (gaussianReal 0 1) (a * z - κ * c)) ∂gaussianReal 0 1 ≤ V)
    (h0 : 0 < b₀) (h01 : b₀ < b₁) (h12 : b₁ < b₂)
    (hL₀ : ∫ z, Real.log (2 * Real.cosh (b₀ * z)) ∂gaussianReal 0 1 ∈ Icc l₀ u₀)
    (hL₁ : ∫ z, Real.log (2 * Real.cosh (b₁ * z)) ∂gaussianReal 0 1 ∈ Icc l₁ u₁)
    (hL₂ : ∫ z, Real.log (2 * Real.cosh (b₂ * z)) ∂gaussianReal 0 1 ∈ Icc l₂ u₂)
    (h1 : u₀ - b₀ ^ 2 / (2 * c ^ 2) < l₁ - b₁ ^ 2 / (2 * c ^ 2))
    (h2 : u₂ - b₂ ^ 2 / (2 * c ^ 2) < l₁ - b₁ ^ 2 / (2 * c ^ 2))
    (hneg₁ : u₁ - b₁ ^ 2 / (2 * c ^ 2) + (u₁ - b₁ ^ 2 / (2 * c ^ 2) -
      (l₀ - b₀ ^ 2 / (2 * c ^ 2))) / (b₁ ^ 2 - b₀ ^ 2) * (b₂ ^ 2 - b₁ ^ 2) + α * V < 0)
    (hneg₂ : u₁ - b₁ ^ 2 / (2 * c ^ 2) + (u₁ - b₁ ^ 2 / (2 * c ^ 2) -
      (l₂ - b₂ ^ 2 / (2 * c ^ 2))) / (b₂ ^ 2 - b₁ ^ 2) * (b₁ ^ 2 - b₀ ^ 2) + α * V < 0) :
    ∃ r s : ℝ, 0 ≤ r ∧ s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
      ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 +
        α * ∫ z, Real.log ((gaussianReal 0 1).real {ξ | √s * z + √(1 - s) * ξ ∈ Ici κ})
          ∂gaussianReal 0 1 < 0 := by
  set F : ℝ → ℝ := fun r =>
    ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - a ^ 2 / c ^ 2) / 2 with hF
  have e1 : 1 - a ^ 2 / c ^ 2 = 1 / c ^ 2 := by
    rw [one_sub_div (by positivity), ← hac, add_sub_cancel_left]
  have hFb {b : ℝ} (hb : 0 < b) : F (b ^ 2) =
      ∫ z, Real.log (2 * Real.cosh (b * z)) ∂gaussianReal 0 1 - b ^ 2 / (2 * c ^ 2) := by
    simp only [hF, Real.sqrt_sq hb.le, e1, mul_comm _ b]
    ring
  have hb1 := h0.trans h01
  have hb2 := hb1.trans h12
  have hr1 : b₀ ^ 2 < b₁ ^ 2 := pow_lt_pow_left₀ h01 h0.le two_ne_zero
  have hr2 : b₁ ^ 2 < b₂ ^ 2 := pow_lt_pow_left₀ h12 hb1.le two_ne_zero
  obtain ⟨r, hr, hs, hle⟩ := exists_integral_tanh_sq_eq_and_le_add_max hF (by positivity) hr1 hr2
    (by rw [hFb h0, hFb hb1]; linarith [hL₀.2, hL₁.1])
    (by rw [hFb hb2, hFb hb1]; linarith [hL₂.2, hL₁.1])
  refine ⟨r, _, (by positivity : (0 : ℝ) ≤ b₀ ^ 2).trans hr.1.le, hs, ?_⟩
  simp only [measureReal_gaussianReal_sqrt_mem_Ici ha hc hac]
  refine lt_of_le_of_lt (add_le_add hle (mul_le_mul_of_nonneg_left hV hα)) ?_
  rw [hFb h0, hFb hb1, hFb hb2]
  have m1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub
    (sub_le_sub_right hL₁.2 (b₁ ^ 2 / (2 * c ^ 2)))
    (sub_le_sub_right hL₀.1 (b₀ ^ 2 / (2 * c ^ 2)))) (sub_pos.2 hr1).le) (sub_pos.2 hr2).le
  have m2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub
    (sub_le_sub_right hL₁.2 (b₁ ^ 2 / (2 * c ^ 2)))
    (sub_le_sub_right hL₂.1 (b₂ ^ 2 / (2 * c ^ 2)))) (sub_pos.2 hr2).le) (sub_pos.2 hr1).le
  rcases max_cases ((∫ z, Real.log (2 * Real.cosh (b₁ * z)) ∂gaussianReal 0 1 -
      b₁ ^ 2 / (2 * c ^ 2) - (∫ z, Real.log (2 * Real.cosh (b₀ * z)) ∂gaussianReal 0 1 -
        b₀ ^ 2 / (2 * c ^ 2))) / (b₁ ^ 2 - b₀ ^ 2) * (b₂ ^ 2 - b₁ ^ 2))
    ((∫ z, Real.log (2 * Real.cosh (b₁ * z)) ∂gaussianReal 0 1 -
      b₁ ^ 2 / (2 * c ^ 2) - (∫ z, Real.log (2 * Real.cosh (b₂ * z)) ∂gaussianReal 0 1 -
        b₂ ^ 2 / (2 * c ^ 2))) / (b₂ ^ 2 - b₁ ^ 2) * (b₁ ^ 2 - b₀ ^ 2)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h] <;> linarith [hL₁.2]

end SpinGlasses
