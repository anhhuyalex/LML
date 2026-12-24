/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The left derivative at `1` of a power series with nonnegative coefficients

For `aₙ ≥ 0` with `∑ aₙ < ∞` and `K q = ∑ aₙ qⁿ`, the difference quotient `(K 1 - K q) / (1 - q)`
tends, as `q` increases to `1`, to `∑ n aₙ`, which may be infinite. Abel's limit theorem gives the
values `K q → K 1`; this is the corresponding statement for the derivative, with no assumption
on `∑ n aₙ`.

## Main results

* `ENNReal.tendsto_ofReal_tsum_sub_tsum_mul_pow_div`.
-/

public section

open Filter Set
open scoped Topology

/-- `(1 - qⁿ) / (1 - q)` is the geometric sum, so the difference quotient is a series of
nonnegative terms. -/
private lemma ofReal_quotient_eq_tsum {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ENNReal.ofReal ((∑' n, a n - ∑' n, a n * q ^ n) / (1 - q)) =
      ∑' n, ENNReal.ofReal (a n * ∑ k ∈ Finset.range n, q ^ k) := by
  have hq : 0 < 1 - q := sub_pos.2 hq1
  have haq : Summable fun n => a n * q ^ n :=
    ha.of_nonneg_of_le (fun n => mul_nonneg (ha0 n) (pow_nonneg hq0 n))
      fun n => mul_le_of_le_one_right (ha0 n) (pow_le_one₀ hq0 hq1.le)
  have hterm (n : ℕ) : a n * ∑ k ∈ Finset.range n, q ^ k = (a n - a n * q ^ n) / (1 - q) := by
    rw [geom_sum_eq hq1.ne, ← neg_sub 1 (q ^ n), ← neg_sub 1 q, neg_div_neg_eq]
    ring
  have hs : Summable fun n => a n * ∑ k ∈ Finset.range n, q ^ k := by
    simpa only [hterm] using (ha.sub haq).div_const (1 - q)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (ha0 n)
    (Finset.sum_nonneg fun k _ => pow_nonneg hq0 k)) hs]
  simp only [hterm, tsum_div_const, ha.tsum_sub haq]

/-- **The left derivative at `1`** of a power series with nonnegative summable coefficients. -/
theorem ENNReal.tendsto_ofReal_tsum_sub_tsum_mul_pow_div {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha : Summable a) :
    Tendsto (fun q => ENNReal.ofReal ((∑' n, a n - ∑' n, a n * q ^ n) / (1 - q)))
      (𝓝[<] 1) (𝓝 (∑' n, ENNReal.ofReal (n * a n))) := by
  have hev : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 ≤ q ∧ q < 1 := by
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with q hq using hq
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [tsum_eq_iSup_sum] at hb
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hb
    have hlim : Tendsto (fun q : ℝ => ∑ n ∈ s,
        ENNReal.ofReal (a n * ∑ k ∈ Finset.range n, q ^ k)) (𝓝[<] 1)
        (𝓝 (∑ n ∈ s, ENNReal.ofReal (n * a n))) := by
      refine tendsto_finsetSum _ fun n _ => ENNReal.tendsto_ofReal ?_
      have h : Continuous fun q : ℝ => a n * ∑ k ∈ Finset.range n, q ^ k := by fun_prop
      simpa [mul_comm] using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (lt_mem_nhds hs), hev] with q h hq
    rw [ofReal_quotient_eq_tsum ha0 ha hq.1 hq.2]
    exact h.trans_le (sum_le_tsum s)
  · filter_upwards [hev] with q hq
    rw [ofReal_quotient_eq_tsum ha0 ha hq.1 hq.2]
    refine lt_of_le_of_lt (tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_) hb
    rw [mul_comm (n : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (ha0 n)
    exact (Finset.sum_le_sum fun k _ => pow_le_one₀ hq.1 hq.2.le).trans (by simp)
