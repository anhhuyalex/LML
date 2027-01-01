/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Analysis.AntitoneDivSelf

/-!
# The mean of a function of sub-linear growth

* `AntitoneOn.integral_comp_le_two_mul`: `𝔼 ψ(X) ≤ 2 ψ(𝔼 X)` if `ψ` is nondecreasing and `ψ x / x`
  is nonincreasing.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.41(d).
-/

public section

open MeasureTheory Set

variable {ψ : ℝ → ℝ}

/-- **Jensen's inequality up to a factor for functions of sub-linear growth**: if `ψ` is
nondecreasing, `0 ≤ ψ 0` and `ψ x / x` is nonincreasing, then `𝔼 ψ(X) ≤ 2 ψ(𝔼 X)` for integrable
`X ≥ 0`. A concave `ψ` has the factor `1`. -/
theorem AntitoneOn.integral_comp_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hψ : AntitoneOn (fun x ↦ ψ x / x) (Ioi 0))
    (hmono : MonotoneOn ψ (Ici 0)) (h0 : 0 ≤ ψ 0) (hX : Integrable X P) (hX0 : 0 ≤ᵐ[P] X) :
    ∫ ω, ψ (X ω) ∂P ≤ 2 * ψ (∫ ω, X ω ∂P) := by
  rcases (integral_nonneg_of_ae hX0).eq_or_lt with h | h
  · have hz := (integral_eq_zero_iff_of_nonneg_ae hX0 hX).1 h.symm
    have : ∫ ω, ψ (X ω) ∂P = ∫ _, ψ 0 ∂P := integral_congr_ae (by
      filter_upwards [hz] with ω hω; simp [hω])
    rw [this, ← h, integral_const, probReal_univ, one_smul]
    linarith
  · have hnn : 0 ≤ᵐ[P] fun ω ↦ ψ (X ω) := by
      filter_upwards [hX0] with ω hω using h0.trans (hmono self_mem_Ici hω hω)
    have hint : Integrable (fun ω ↦ 1 + X ω / ∫ ω, X ω ∂P) P :=
      (integrable_const 1).add (hX.div_const _)
    calc ∫ ω, ψ (X ω) ∂P ≤ ∫ ω, (1 + X ω / ∫ ω, X ω ∂P) * ψ (∫ ω, X ω ∂P) ∂P := by
          refine integral_mono_of_nonneg hnn (hint.mul_const _) ?_
          filter_upwards [hX0] with ω hω
          exact hψ.map_le_one_add_div_mul_map hmono h0 h hω
      _ = 2 * ψ (∫ ω, X ω ∂P) := by
          have hone : ∫ ω, X ω / ∫ ω, X ω ∂P ∂P = 1 := by rw [integral_div, div_self h.ne']
          rw [integral_mul_const, integral_add (integrable_const _) (hX.div_const _), hone]
          norm_num
