/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums of the weights `√(2 ^ n)`

The weights `√(2 ^ n)` of the generic chaining bound grow geometrically, so the sum of any family of
them is comparable to the largest one.

## Main results

* `NNReal.sum_range_sqrt_two_pow_le`: a partial sum is at most four times its last term.
* `ENNReal.tsum_sqrt_two_pow_mul_comp_le`: the sum of `√(2 ^ n) c (D n)` over `n`, for an arbitrary
  sequence `D` of levels, in terms of the sum over the levels.
-/

open scoped ENNReal NNReal

public section

/-- Consecutive weights differ at most by the factor `2`. -/
theorem Real.sqrt_two_pow_succ_le (n : ℕ) : √((2 : ℝ) ^ (n + 1)) ≤ 2 * √(2 ^ n) := by
  rw [pow_succ', Real.sqrt_mul two_pos.le]
  gcongr
  exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩

/-- The partial sums of the weights `√(2 ^ n)` are at most four times the last weight. -/
theorem NNReal.sum_range_sqrt_two_pow_le (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), NNReal.sqrt (2 ^ n) ≤ 4 * NNReal.sqrt (2 ^ m) := by
  have hpow (n : ℕ) : NNReal.sqrt (2 ^ n) = NNReal.sqrt 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, NNReal.sqrt_mul, ih, pow_succ]
  have ha : (4 / 3 : ℝ≥0) ≤ NNReal.sqrt 2 :=
    NNReal.le_sqrt_iff_sq_le.2 (by rw [← NNReal.coe_le_coe]; norm_num)
  have hstep : 4 + NNReal.sqrt 2 ≤ 4 * NNReal.sqrt 2 := by
    have ha' := NNReal.coe_le_coe.2 ha
    push_cast at ha'
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith only [ha']
  simp only [hpow]
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    calc 4 * NNReal.sqrt 2 ^ m + NNReal.sqrt 2 ^ (m + 1)
        = NNReal.sqrt 2 ^ m * (4 + NNReal.sqrt 2) := by ring
      _ ≤ NNReal.sqrt 2 ^ m * (4 * NNReal.sqrt 2) := mul_le_mul_right hstep _
      _ = 4 * NNReal.sqrt 2 ^ (m + 1) := by ring

namespace ENNReal

/-- The weights `√(2 ^ n)` which are at most `b` have sum at most `4 b`. -/
theorem tsum_ite_sqrt_two_pow_le (p : ℕ → Prop) [DecidablePred p] {b : ℝ≥0∞}
    (h : ∀ n, p n → (NNReal.sqrt (2 ^ n) : ℝ≥0∞) ≤ b) :
    ∑' n, (if p n then (NNReal.sqrt (2 ^ n) : ℝ≥0∞) else 0) ≤ 4 * b := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← Finset.sum_filter]
  rcases ((Finset.range N).filter p).eq_empty_or_nonempty with hE | hE
  · simp [hE]
  set M := ((Finset.range N).filter p).max' hE
  have hM : p M := (Finset.mem_filter.1 (Finset.max'_mem _ hE)).2
  have hsub : (Finset.range N).filter p ⊆ Finset.range (M + 1) := fun n hn =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' _ n hn))
  calc _ ≤ ∑ n ∈ Finset.range (M + 1), (NNReal.sqrt (2 ^ n) : ℝ≥0∞) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ 4 * NNReal.sqrt (2 ^ M) := by exact_mod_cast NNReal.sum_range_sqrt_two_pow_le M
    _ ≤ 4 * b := by gcongr; exact h M hM

/-- Let `D n` be a level for every `n`, with `√(2 ^ n) ≤ L (D n)`. Then the sum of
`√(2 ^ n) c (D n)` over `n` is at most four times the sum of `c k * L k` over the levels `k`: the
weights of the indices with the same level form a geometric series. -/
theorem tsum_sqrt_two_pow_mul_comp_le {D : ℕ → ℕ} {L : ℕ → ℝ≥0∞} (c : ℕ → ℝ≥0∞)
    (h : ∀ n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) ≤ L (D n)) :
    ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * c (D n) ≤ 4 * ∑' k, c k * L k := by
  have hterm (n : ℕ) : (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * c (D n) =
      ∑' k, c k * (if D n = k then (NNReal.sqrt (2 ^ n) : ℝ≥0∞) else 0) := by
    rw [tsum_eq_single (D n) fun k hk => by simp [hk.symm]]
    simp [mul_comm]
  simp only [hterm]
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [ENNReal.tsum_mul_left, mul_left_comm]
  gcongr
  exact tsum_ite_sqrt_two_pow_le _ fun n hn => hn ▸ h n

end ENNReal

end
