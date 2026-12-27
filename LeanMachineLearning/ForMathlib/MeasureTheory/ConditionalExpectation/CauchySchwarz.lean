/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The conditional Cauchy–Schwarz inequality

## Main results

* `MeasureTheory.sq_condExp_le_condExp_mul_condExp`: if `X ^ 2 ≤ V * Y`, then
  `𝔼[X | m] ^ 2 ≤ 𝔼[V | m] * 𝔼[Y | m]`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.3.
-/

public section

open Set

namespace MeasureTheory

/-- **Conditional Cauchy–Schwarz inequality**: if `X ^ 2 ≤ V * Y` with `V, Y ≥ 0`, then
`𝔼[X | m] ^ 2 ≤ 𝔼[V | m] * 𝔼[Y | m]`. -/
theorem sq_condExp_le_condExp_mul_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y V : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) (hV : Integrable V μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hV0 : 0 ≤ᵐ[μ] V) (h : ∀ᵐ ω ∂μ, X ω ^ 2 ≤ V ω * Y ω) :
    ∀ᵐ ω ∂μ, μ[X | m] ω ^ 2 ≤ μ[V | m] ω * μ[Y | m] ω := by
  have hq (a : ℚ) : ∀ᵐ ω ∂μ, 0 ≤ μ[Y | m] ω * ((a : ℝ) * a) + -2 * μ[X | m] ω * a +
      μ[V | m] ω := by
    have h1 : 0 ≤ᵐ[μ] (((a : ℝ) * a) • Y + (-2 * a : ℝ) • X) + V := by
      filter_upwards [hY0, hV0, h] with ω h1 h2 h3
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      have h4 : |2 * (a : ℝ) * X ω| ≤ V ω + a ^ 2 * Y ω := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        nlinarith [sq_nonneg (V ω - a ^ 2 * Y ω), mul_le_mul_of_nonneg_left h3 (sq_nonneg (a : ℝ))]
      linarith [le_abs_self (2 * (a : ℝ) * X ω)]
    filter_upwards [condExp_nonneg (m := m) h1,
      condExp_add ((hY.smul ((a : ℝ) * a)).add (hX.smul (-2 * a : ℝ))) hV m,
      condExp_add (hY.smul ((a : ℝ) * a)) (hX.smul (-2 * a : ℝ)) m,
      condExp_smul (μ := μ) ((a : ℝ) * a) Y m, condExp_smul (μ := μ) (-2 * a : ℝ) X m]
      with ω h1 h2 h3 h4 h5
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5
    rw [h2, h3, h4, h5] at h1
    linarith
  filter_upwards [ae_all_iff.2 hq] with ω hω
  have hreal (a : ℝ) : 0 ≤ μ[Y | m] ω * (a * a) + -2 * μ[X | m] ω * a + μ[V | m] ω := by
    have hcl : IsClosed {a : ℝ | 0 ≤ μ[Y | m] ω * (a * a) + -2 * μ[X | m] ω * a + μ[V | m] ω} :=
      isClosed_le continuous_const (by fun_prop)
    exact hcl.closure_subset_iff.2 (range_subset_iff.2 hω) (Rat.denseRange_cast a)
  have hd := discrim_le_zero hreal
  rw [discrim] at hd
  linarith

end MeasureTheory
