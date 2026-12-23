/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentSignsInRandomFields
public import Mathlib.Probability.Moments.Basic

/-!
# The tail of a weighted sum of independent uniform signs

For independent uniform signs `δ i` and real weights `y i`, the sum `∑ i, δ i y i` is at least `s`
with probability at most `exp (-s² / (2 ∑ i, y i²))`. The signs are the coordinates of a uniform
point of the discrete cube `κ → ℤˣ`.

## Main results

* `ProbabilityTheory.measureReal_uniformOn_le_sum_units_mul_le`: the tail bound.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, 1963.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **The tail of a weighted sum of independent uniform signs.** The bound holds for every positive
number `v ≥ ∑ i, y i²`, so that `v` may be chosen positive if all weights are zero. -/
theorem measureReal_uniformOn_le_sum_units_mul_le {κ : Type*} [Fintype κ] (y : κ → ℝ) {s v : ℝ}
    (hs : 0 ≤ s) (hv : 0 < v) (hyv : ∑ i, y i ^ 2 ≤ v) :
    (uniformOn (Set.univ : Set (κ → ℤˣ))).real {δ | s ≤ ∑ i, ((δ i : ℤ) : ℝ) * y i} ≤
      Real.exp (-s ^ 2 / (2 * v)) := by
  refine (measure_ge_le_exp_mul_mgf (μ := uniformOn (Set.univ : Set (κ → ℤˣ))) s
    (div_nonneg hs hv.le) (.of_finite)).trans ?_
  have h : mgf (fun δ : κ → ℤˣ => ∑ i, ((δ i : ℤ) : ℝ) * y i) (uniformOn Set.univ) (s / v) =
      Real.exp (∑ i, Real.log (Real.cosh (s / v * y i))) := by
    rw [← integral_uniformOn_exp_sum_units_mul, mgf]
    simp only [Finset.mul_sum, mul_left_comm]
  have hle : ∑ i, Real.log (Real.cosh (s / v * y i)) ≤ (s / v) ^ 2 / 2 * v :=
    calc ∑ i, Real.log (Real.cosh (s / v * y i))
        ≤ ∑ i, (s / v) ^ 2 / 2 * y i ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.log_le_iff_le_exp (Real.cosh_pos _)]
          exact (Real.cosh_le_exp_half_sq _).trans_eq (by ring_nf)
      _ = (s / v) ^ 2 / 2 * ∑ i, y i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hyv (by positivity)
  rw [h, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((add_le_add_right hle _).trans_eq ?_)
  field_simp
  ring

end ProbabilityTheory
