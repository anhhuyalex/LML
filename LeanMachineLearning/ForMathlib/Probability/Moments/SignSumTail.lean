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

* `ProbabilityTheory.measureReal_uniformOn_le_sum_units_mul_le_exp`: the Chernoff bound.
* `ProbabilityTheory.measureReal_uniformOn_le_sum_units_mul_le`: the Gaussian tail bound.
* `ProbabilityTheory.exists_lt_one_forall_measureReal_uniformOn_le_sum_units_mul_le`: every rate
  below `log 2` for a level below `1`, for signs `y i`.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, 1963.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

/-- **The Chernoff bound for a weighted sum of independent uniform signs:** for `l ≥ 0` the sum is
at least `s` with probability at most `exp (-l s + ∑ i, log cosh (l y i))`. -/
theorem measureReal_uniformOn_le_sum_units_mul_le_exp {κ : Type*} [Fintype κ] (y : κ → ℝ) (s : ℝ)
    {l : ℝ} (hl : 0 ≤ l) :
    (uniformOn (Set.univ : Set (κ → ℤˣ))).real {δ | s ≤ ∑ i, ((δ i : ℤ) : ℝ) * y i} ≤
      Real.exp (-l * s + ∑ i, Real.log (Real.cosh (l * y i))) := by
  refine (measure_ge_le_exp_mul_mgf (μ := uniformOn (Set.univ : Set (κ → ℤˣ))) s hl
    (.of_finite)).trans_eq ?_
  rw [Real.exp_add, ← integral_uniformOn_exp_sum_units_mul, mgf]
  simp only [Finset.mul_sum, mul_left_comm]

/-- **The tail of a weighted sum of independent uniform signs.** The bound holds for every positive
number `v ≥ ∑ i, y i²`, so that `v` may be chosen positive if all weights are zero. -/
theorem measureReal_uniformOn_le_sum_units_mul_le {κ : Type*} [Fintype κ] (y : κ → ℝ) {s v : ℝ}
    (hs : 0 ≤ s) (hv : 0 < v) (hyv : ∑ i, y i ^ 2 ≤ v) :
    (uniformOn (Set.univ : Set (κ → ℤˣ))).real {δ | s ≤ ∑ i, ((δ i : ℤ) : ℝ) * y i} ≤
      Real.exp (-s ^ 2 / (2 * v)) := by
  refine (measureReal_uniformOn_le_sum_units_mul_le_exp y s (div_nonneg hs hv.le)).trans ?_
  have hle : ∑ i, Real.log (Real.cosh (s / v * y i)) ≤ (s / v) ^ 2 / 2 * v :=
    calc ∑ i, Real.log (Real.cosh (s / v * y i))
        ≤ ∑ i, (s / v) ^ 2 / 2 * y i ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.log_le_iff_le_exp (Real.cosh_pos _)]
          exact (Real.cosh_le_exp_half_sq _).trans_eq (by ring_nf)
      _ = (s / v) ^ 2 / 2 * ∑ i, y i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hyv (by positivity)
  refine Real.exp_le_exp.2 ((add_le_add_right hle _).trans_eq ?_)
  field_simp
  ring

/-- **Exponential rates below `log 2`.** For `0 ≤ κ < log 2` there is a level `c < 1` such that for
any signs `y i = ±1` the mean of `δ i y i` over `n` coordinates is at least `c` with probability at
most `exp (-κ n)`. The rate `log 2` belongs to the level `1`, which is reached at one point only. -/
theorem exists_lt_one_forall_measureReal_uniformOn_le_sum_units_mul_le {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ < Real.log 2) : ∃ c ∈ Set.Ico (0 : ℝ) 1, ∀ (ι : Type*) [Fintype ι] (y : ι → ℝ),
      (∀ i, |y i| = 1) → (uniformOn (Set.univ : Set (ι → ℤˣ))).real
        {δ | c * Fintype.card ι ≤ ∑ i, ((δ i : ℤ) : ℝ) * y i} ≤
          Real.exp (-(κ * Fintype.card ι)) := by
  -- the numbers `exp (-l) * cosh l` converge to `1 / 2`
  have h : Tendsto (fun l : ℝ => (1 + Real.exp (-(2 * l))) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop two_pos)).const_add 1).div_const 2
  have hκ' : (1 + 0) / 2 < Real.exp (-κ) := by
    rw [add_zero, one_div, ← Real.exp_log two_pos, ← Real.exp_neg]
    exact Real.exp_lt_exp.2 (neg_lt_neg hκ)
  obtain ⟨l, hl, hl0⟩ := ((h.eventually_lt_const hκ').and (eventually_gt_atTop 0)).exists
  have hlog : κ + Real.log (Real.cosh l) < l := by
    have e : Real.cosh l = Real.exp l * ((1 + Real.exp (-(2 * l))) / 2) := by
      rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add]
      ring_nf
    have := Real.log_lt_log (by positivity) hl
    rw [Real.log_exp] at this
    rw [e, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    linarith
  refine ⟨(κ + Real.log (Real.cosh l)) / l, ⟨div_nonneg (add_nonneg hκ0
    (Real.log_nonneg (Real.one_le_cosh l))) hl0.le, (div_lt_one hl0).2 hlog⟩, fun ι _ y hy => ?_⟩
  refine (measureReal_uniformOn_le_sum_units_mul_le_exp y _ hl0.le).trans_eq ?_
  have hc (i : ι) : Real.cosh (l * y i) = Real.cosh l := by
    rw [← Real.cosh_abs, abs_mul, hy i, mul_one, Real.cosh_abs]
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  field_simp
  ring

end ProbabilityTheory
