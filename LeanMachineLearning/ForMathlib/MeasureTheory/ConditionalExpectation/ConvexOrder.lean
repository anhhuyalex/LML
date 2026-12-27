/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ConvexIntegrable

/-!
# Conditional expectations and the convex order

A conditional expectation is smaller than the variable in the convex order:
`𝔼 Φ(𝔼[X | m]) ≤ 𝔼 Φ(X)` for every continuous convex function `Φ`. The functions `x ↦ (x - t)₊` give
the comparison of the stop-loss functions.

## Main results

* `ConvexOn.integral_comp_condExp_le`: the inequality for a continuous convex function on a Banach
  space.
* `MeasureTheory.lintegral_ofReal_condExp_sub_le`: `𝔼 (𝔼[X | m] - t)₊ ≤ 𝔼 (X - t)₊`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.3(b).
-/

public section

open Set MeasureTheory

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Φ : E → ℝ}
  {X : Ω → E}

/-- A continuous convex function of a conditional expectation is integrable if the same function of
the variable is. -/
theorem ConvexOn.integrable_comp_condExp (hm : m ≤ m₀) (hc : ConvexOn ℝ univ Φ)
    (hΦ : Continuous Φ) (hX : Integrable X μ) (hΦX : Integrable (fun ω => Φ (X ω)) μ) :
    Integrable (fun ω => Φ (μ[X | m] ω)) μ :=
  hc.integrable_comp_of_le hΦ integrable_condExp integrable_condExp
    (hc.map_condExp_le_univ hm hΦ.lowerSemicontinuous hX hΦX)

/-- **A conditional expectation is smaller in the convex order**: `𝔼 Φ(𝔼[X | m]) ≤ 𝔼 Φ(X)`. -/
theorem ConvexOn.integral_comp_condExp_le (hm : m ≤ m₀) (hc : ConvexOn ℝ univ Φ)
    (hΦ : Continuous Φ) (hX : Integrable X μ) (hΦX : Integrable (fun ω => Φ (X ω)) μ) :
    ∫ ω, Φ (μ[X | m] ω) ∂μ ≤ ∫ ω, Φ (X ω) ∂μ :=
  (integral_mono_ae (hc.integrable_comp_condExp hm hΦ hX hΦX) integrable_condExp
    (hc.map_condExp_le_univ hm hΦ.lowerSemicontinuous hX hΦX)).trans_eq (integral_condExp hm)

end Banach

/-- **Conditional expectations are smaller in the stop-loss order**. -/
theorem MeasureTheory.lintegral_ofReal_condExp_sub_le (hm : m ≤ m₀) {X : Ω → ℝ}
    (hX : Integrable X μ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (μ[X | m] ω - t) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (X ω - t) ∂μ := by
  have hconv : ConvexOn ℝ univ fun x : ℝ => max (x - t) 0 :=
    ((convexOn_id convex_univ).add_const (-t)).sup (convexOn_const 0 convex_univ)
  have hc : Continuous fun x : ℝ => max (x - t) 0 := by fun_prop
  have hi : Integrable (fun ω => max (X ω - t) 0) μ := (hX.sub (integrable_const t)).pos_part
  have hmax (x : ℝ) : ENNReal.ofReal x = ENNReal.ofReal (max x 0) := by
    rcases le_total x 0 with h | h <;> simp [h, ENNReal.ofReal_of_nonpos]
  simp only [hmax (_ - t)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal (hconv.integrable_comp_condExp hm hc hX hi)
      (ae_of_all _ fun _ => le_max_right _ _)]
  exact ENNReal.ofReal_le_ofReal (hconv.integral_comp_condExp_le hm hc hX hi)
