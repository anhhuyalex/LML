/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import Mathlib.Probability.Moments.Tilted

/-!
# A uniform bound passes to averages and tilted averages

For any measure `ν` and function `e`, the tilted measure `ν.tilted e` is zero or a probability
measure, so a vector-valued observable of norm at most `M ≥ 0` has tilted average of norm at most
`M`.  No hypothesis on `ν` or on the integrability of `exp e` is needed.

## Main declarations

* `MeasureTheory.norm_integral_le_of_forall_norm_le`: the same bound for any measure that is zero
  or a probability measure;
* `MeasureTheory.abs_integral_mul_sub_integral_mul_le_of_abs_le`: the covariance under such a
  measure of functions bounded by `M` and `B` is at most `2 M B`;
* `MeasureTheory.norm_integral_tilted_le_of_forall_norm_le`: `‖∫ Y d(ν.tilted e)‖ ≤ M`;
* `MeasureTheory.abs_integral_tilted_le_of_forall_abs_le`: the same for real `f`,
  `|∫ f d(ν.tilted e)| ≤ M`;
* `MeasureTheory.norm_integral_tilted_restrict_le`,
  `MeasureTheory.norm_integral_integral_tilted_restrict_le`: the same for a tilt of a restriction
  to `B` and an observable that is bounded on `B`, also averaged over random tilts.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A uniform bound on an observable bounds its average** for a measure that is zero or a
probability measure.  The hypothesis `0 ≤ M` is needed only for the zero measure (it follows from
`hY` when the space is nonempty). -/
theorem norm_integral_le_of_forall_norm_le {ρ : Measure Ξ} [IsZeroOrProbabilityMeasure ρ]
    {Y : Ξ → E} {M : ℝ} (hM : 0 ≤ M) (hY : ∀ ξ, ‖Y ξ‖ ≤ M) : ‖∫ ξ, Y ξ ∂ρ‖ ≤ M :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ hY)).trans
    (mul_le_of_le_one_right hM measureReal_le_one)

/-- The covariance of two functions bounded by `M` and `B` is at most `2 M B`. -/
theorem abs_integral_mul_sub_integral_mul_le_of_abs_le {ρ : Measure Ξ}
    [IsZeroOrProbabilityMeasure ρ] {f g : Ξ → ℝ} {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ ξ, |f ξ| ≤ M) (hg : ∀ ξ, |g ξ| ≤ B) :
    |∫ ξ, f ξ * g ξ ∂ρ - (∫ ξ, f ξ ∂ρ) * ∫ ξ, g ξ ∂ρ| ≤ 2 * M * B := by
  have h1 : |∫ ξ, f ξ * g ξ ∂ρ| ≤ M * B :=
    norm_integral_le_of_forall_norm_le (Y := fun ξ => f ξ * g ξ) (mul_nonneg hM hB) fun ξ =>
      abs_mul_le_mul_of_abs_le (hf ξ) (hg ξ)
  have h2 : |(∫ ξ, f ξ ∂ρ) * ∫ ξ, g ξ ∂ρ| ≤ M * B := by
    rw [abs_mul]
    exact mul_le_mul (norm_integral_le_of_forall_norm_le (Y := f) hM hf)
      (norm_integral_le_of_forall_norm_le (Y := g) hB hg) (abs_nonneg _) hM
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **A uniform bound on an observable bounds its tilted average**, for every measure `ν` and
tilting function `e` (the tilted measure is zero or a probability measure). -/
theorem norm_integral_tilted_le_of_forall_norm_le {ν : Measure Ξ} {e : Ξ → ℝ} {Y : Ξ → E}
    {M : ℝ} (hM : 0 ≤ M) (hY : ∀ ξ, ‖Y ξ‖ ≤ M) : ‖∫ ξ, Y ξ ∂ν.tilted e‖ ≤ M :=
  norm_integral_le_of_forall_norm_le hM hY

/-- **A uniform bound on a real observable bounds its tilted average in absolute value**, for every
measure `ν` and tilting function `e`. -/
theorem abs_integral_tilted_le_of_forall_abs_le {ν : Measure Ξ} {e : Ξ → ℝ} {f : Ξ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ ξ, |f ξ| ≤ M) : |∫ ξ, f ξ ∂ν.tilted e| ≤ M := by
  have h := norm_integral_tilted_le_of_forall_norm_le (ν := ν) (e := e) (Y := f) hM fun ξ => by
    simpa only [Real.norm_eq_abs] using hf ξ
  simpa only [Real.norm_eq_abs] using h

/-- **A mean under a tilted restriction is bounded by the supremum on the set.** If `‖g‖ ≤ C` on a
measurable set `B`, for `g` with values in any normed space, then `‖∫ g d(μ|_B)^ψ‖ ≤ C` for every
tilt `ψ`. -/
theorem norm_integral_tilted_restrict_le {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    {B : Set E} (hB : MeasurableSet B) (ψ : E → ℝ) {g : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ z ∈ B, ‖g z‖ ≤ C) : ‖∫ z, g z ∂(μ.restrict B).tilted ψ‖ ≤ C := by
  have hae : ∀ᵐ z ∂(μ.restrict B).tilted ψ, ‖g z‖ ≤ C :=
    (tilted_absolutelyContinuous _ _).ae_le ((ae_restrict_mem hB).mono fun z hz => hg z hz)
  refine (norm_integral_le_of_norm_le_const hae).trans (mul_le_of_le_one_right hC ?_)
  rcases eq_zero_or_isProbabilityMeasure ((μ.restrict B).tilted ψ) with h0 | h1
  · simp [h0]
  · simp

/-- **An averaged mean under tilted restrictions is bounded by the supremum on the set.** If
`‖g‖ ≤ C` on a measurable set `B`, then `‖E ∫ g d(μ|_B)^{ψ_ω}‖ ≤ C` for all random tilts `ψ_ω`. -/
theorem norm_integral_integral_tilted_restrict_le {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure E} {B : Set E} (hB : MeasurableSet B) (ψ : Ω → E → ℝ)
    {g : E → F} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ z ∈ B, ‖g z‖ ≤ C) :
    ‖∫ ω, ∫ z, g z ∂(μ.restrict B).tilted (ψ ω) ∂P‖ ≤ C :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω =>
    norm_integral_tilted_restrict_le hB (ψ ω) hC hg)).trans_eq (by simp)

end MeasureTheory
