/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Geometric Riemann sums of a decreasing function

Let `g : ℝ → [0, ∞]` be decreasing on `(0, ∞)`, let `r ≥ 0` and `0 < α < 1`. The interval
`(0, r]` is the disjoint union of the intervals `(r α ^ (n + 1), r α ^ n]`, of length
`(1 - α) r α ^ n`. Hence

`(1 - α) ∑ n, r α ^ n g (r α ^ n) ≤ ∫₀^r g ≤ (1 - α) ∑ n, r α ^ n g (r α ^ (n + 1))`.

These bounds translate between the sums of a chaining argument and entropy integrals.

## Main results

* `AntitoneOn.measure_Ioc_mul_le_setLIntegral`: the value at the right end point, for one interval
  of any linear order.
* `AntitoneOn.mul_le_two_mul_setLIntegral_Ioc_half`: the interval `(r / 2, r]` of the real line.
* `MeasureTheory.mul_tsum_geometric_mul_le_setLIntegral_Ioc`: the first inequality, and
  `MeasureTheory.mul_sum_range_geometric_mul_le_setLIntegral_Ioc` for finitely many terms.
* `AntitoneOn.mul_sum_range_geometric_mul_le_intervalIntegral`: the first inequality for finitely
  many terms and real functions, which can have negative values.
* `MeasureTheory.setLIntegral_Ioc_le_mul_tsum_geometric`: the second inequality.
* `MeasureTheory.mul_tsum_zpow_mul_le_setLIntegral_Ioi_and_le`: both inequalities on `(0, ∞)`, with
  the sum over all integers (van Handel, *Probability in High Dimension*, Problem 5.9).
-/

open Set
open scoped ENNReal NNReal

public section

namespace MeasureTheory

/-- The value of a decreasing function at the right end point, times the measure of the interval, is
at most the integral over the interval. No measurability is needed. -/
theorem _root_.AntitoneOn.measure_Ioc_mul_le_setLIntegral {β : Type*} [LinearOrder β]
    [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {g : β → ℝ≥0∞} {a b : β} (hg : AntitoneOn g (Ioc a b)) (ν : Measure β) :
    ν (Ioc a b) * g b ≤ ∫⁻ x in Ioc a b, g x ∂ν := by
  rw [mul_comm, ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioc fun x hx =>
    hg hx (right_mem_Ioc.2 (hx.1.trans_le hx.2)) hx.2

/-- The value of a decreasing function at the right end point bounds its integral over the interval
`(r / 2, r]` from below. -/
theorem _root_.AntitoneOn.mul_le_two_mul_setLIntegral_Ioc_half {g : ℝ → ℝ≥0∞} (r : ℝ≥0)
    (hg : AntitoneOn g (Ioc (r / 2 : ℝ) r)) :
    r * g r ≤ 2 * ∫⁻ x in Ioc (r / 2 : ℝ) r, g x := by
  have hvol : volume (Ioc (r / 2 : ℝ) r) = r / 2 := by
    rw [Real.volume_Ioc, sub_half, ENNReal.ofReal_div_of_pos two_pos]
    simp
  have h := mul_le_mul_right (hg.measure_Ioc_mul_le_setLIntegral volume) 2
  rwa [hvol, ← mul_assoc, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] at h

variable {g : ℝ → ℝ≥0∞} {α : ℝ≥0}

private lemma volume_Ioc_geometric (α r : ℝ≥0) (n : ℕ) :
    volume (Ioc ((r * α ^ (n + 1) : ℝ≥0) : ℝ) (r * α ^ n : ℝ≥0)) =
      (1 - α : ℝ≥0∞) * (r * α ^ n : ℝ≥0) := by
  have h : ((r * α ^ (n + 1) : ℝ≥0) : ℝ) = α * (r * α ^ n : ℝ≥0) := by
    push_cast
    ring
  rw [Real.volume_Ioc, h, ← one_sub_mul, ENNReal.ofReal_mul' (NNReal.coe_nonneg _)]
  rw [ENNReal.ofReal_sub _ α.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

/-- The first `K` terms of the geometric Riemann sum, with the values at the right end points, are
at most the integral over `(r α ^ K, r]`. -/
theorem mul_sum_range_geometric_mul_le_setLIntegral_Ioc (hg : AntitoneOn g (Ioi 0)) (hα1 : α ≤ 1)
    (r : ℝ≥0) (K : ℕ) :
    (1 - α : ℝ≥0∞) * ∑ n ∈ Finset.range K, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * g (r * α ^ n : ℝ≥0) ≤
      ∫⁻ ε in Ioc ((r * α ^ K : ℝ≥0) : ℝ) r, g ε := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ((r * α ^ (K + 1) : ℝ≥0) : ℝ) ≤ (r * α ^ K : ℝ≥0) := by
      refine NNReal.coe_le_coe.2 ?_
      gcongr r * ?_
      exact pow_le_pow_of_le_one zero_le hα1 K.le_succ
    have h2 : ((r * α ^ K : ℝ≥0) : ℝ) ≤ r :=
      NNReal.coe_le_coe.2 (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hα1))
    rw [Finset.sum_range_succ, mul_add, ← Ioc_union_Ioc_eq_Ioc h1 h2]
    rw [lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
    refine add_le_add ?_ ih
    rw [← mul_assoc, ← volume_Ioc_geometric]
    have hsub : Ioc ((r * α ^ (K + 1) : ℝ≥0) : ℝ) (r * α ^ K : ℝ≥0) ⊆ Ioi 0 :=
      fun x hx => (NNReal.coe_nonneg _).trans_lt hx.1
    exact (hg.mono hsub).measure_Ioc_mul_le_setLIntegral volume

/-- The first `K` terms of the geometric Riemann sum of a real function, with the values at the
right end points, are at most the integral from `r α ^ K` to `r`. The function can have negative
values. -/
theorem _root_.AntitoneOn.mul_sum_range_geometric_mul_le_intervalIntegral {F : ℝ → ℝ}
    (hF : AntitoneOn F (Ioi 0)) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1) (K : ℕ) :
    (1 - a) * ∑ n ∈ Finset.range K, r * a ^ n * F (r * a ^ n) ≤ ∫ x in (r * a ^ K)..r, F x := by
  have hpos (k : ℕ) : 0 < r * a ^ k := by positivity
  have hint {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : IntervalIntegrable F volume b c :=
    AntitoneOn.intervalIntegrable (hF.mono fun x hx ↦ (lt_min hb hc).trans_le hx.1)
  induction K with
  | zero => simp
  | succ K ih =>
    have hle : r * a ^ (K + 1) ≤ r * a ^ K := by
      gcongr r * ?_
      exact pow_le_pow_of_le_one ha.le ha1 K.le_succ
    have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hint (hpos _) (hpos _)) fun x hx ↦ hF ((hpos (K + 1)).trans_le hx.1) (hpos K) hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    rw [Finset.sum_range_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (hint (hpos (K + 1)) (hpos K))
        (hint (hpos K) hr)]
    linear_combination h + ih

/-- The geometric Riemann sum with the values at the right end points is at most the integral. -/
theorem mul_tsum_geometric_mul_le_setLIntegral_Ioc (hg : AntitoneOn g (Ioi 0)) (hα1 : α ≤ 1)
    (r : ℝ≥0) :
    (1 - α : ℝ≥0∞) * ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * g (r * α ^ n : ℝ≥0) ≤
      ∫⁻ ε in Ioc (0 : ℝ) r, g ε := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
  exact iSup_le fun K => (mul_sum_range_geometric_mul_le_setLIntegral_Ioc hg hα1 r K).trans
    (lintegral_mono_set (Ioc_subset_Ioc_left (NNReal.coe_nonneg _)))

/-- The integral is at most the geometric Riemann sum with the values at the left end points. -/
theorem setLIntegral_Ioc_le_mul_tsum_geometric (hg : AntitoneOn g (Ioi 0)) (hα : 0 < α)
    (hα1 : α < 1) (r : ℝ≥0) :
    ∫⁻ ε in Ioc (0 : ℝ) r, g ε ≤
      (1 - α : ℝ≥0∞) * ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * g (r * α ^ (n + 1) : ℝ≥0) := by
  rcases eq_zero_or_pos r with rfl | hr
  · simp
  have hr' : (0 : ℝ) < r := hr
  have hsub : Ioc (0 : ℝ) r ⊆ ⋃ n : ℕ, Ioc ((r * α ^ (n + 1) : ℝ≥0) : ℝ) (r * α ^ n : ℝ≥0) := by
    intro x hx
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hx.1 hr')
      ((div_le_one hr').2 hx.2) (by exact_mod_cast hα) (by exact_mod_cast hα1)
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · push_cast
      rwa [lt_div_iff₀' hr'] at hn
    · push_cast
      rwa [div_le_iff₀' hr'] at hn'
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← mul_assoc, ← volume_Ioc_geometric, mul_comm (volume _), ← setLIntegral_const]
  have h0 : (0 : ℝ) < (r * α ^ (n + 1) : ℝ≥0) := by positivity
  exact setLIntegral_mono' measurableSet_Ioc fun x hx => hg h0 (h0.trans hx.1) hx.1.le

/-- **Geometric Riemann sums over all scales**: for `g` decreasing on `(0, ∞)` and a ratio `β > 1`,
`(1 - β⁻¹) ∑ k : ℤ, β ^ k g (β ^ k) ≤ ∫₀^∞ g ≤ (β - 1) ∑ k : ℤ, β ^ k g (β ^ k)`. -/
theorem mul_tsum_zpow_mul_le_setLIntegral_Ioi_and_le {β : ℝ} (hg : AntitoneOn g (Ioi 0))
    (hβ : 1 < β) :
    ENNReal.ofReal (1 - β⁻¹) * ∑' k : ℤ, ENNReal.ofReal (β ^ k) * g (β ^ k) ≤
        ∫⁻ ε in Ioi (0 : ℝ), g ε ∧
      ∫⁻ ε in Ioi (0 : ℝ), g ε ≤
        ENNReal.ofReal (β - 1) * ∑' k : ℤ, ENNReal.ofReal (β ^ k) * g (β ^ k) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hU : ⋃ k : ℤ, Ioc (β ^ k) (β ^ (k + 1)) = Ioi 0 := by
    refine subset_antisymm (iUnion_subset fun k x hx ↦ (zpow_pos hβ0 k).trans hx.1) fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := exists_mem_Ioc_zpow hx hβ
    exact mem_iUnion.2 ⟨k, hk⟩
  have hI : ∫⁻ ε in Ioi (0 : ℝ), g ε = ∑' k : ℤ, ∫⁻ ε in Ioc (β ^ k) (β ^ (k + 1)), g ε := by
    have hd : Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Ioc (β ^ k) (β ^ (k + 1))) :=
      (zpow_right_strictMono₀ hβ).monotone.pairwise_disjoint_on_Ioc_succ
    rw [← hU, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hd]
  rw [hI, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  constructor
  · rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_le_tsum fun k ↦ ?_
    have hv : volume (Ioc (β ^ k) (β ^ (k + 1))) =
        ENNReal.ofReal (1 - β⁻¹) * ENNReal.ofReal (β ^ (k + 1)) := by
      rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (sub_nonneg.2 (inv_le_one_of_one_le₀ hβ.le)),
        zpow_add_one₀ hβ0.ne']
      congr 1
      field_simp
    rw [Equiv.coe_addRight, ← mul_assoc, ← hv]
    rw [mul_comm, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ioc fun x hx ↦
      hg ((zpow_pos hβ0 k).trans hx.1) (zpow_pos hβ0 (k + 1)) hx.2
  · refine tsum_le_tsum fun k ↦ ?_
    have hv : volume (Ioc (β ^ k) (β ^ (k + 1))) =
        ENNReal.ofReal (β - 1) * ENNReal.ofReal (β ^ k) := by
      rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (sub_nonneg.2 hβ.le), zpow_add_one₀ hβ0.ne']
      congr 1
      ring
    rw [← mul_assoc, ← hv, mul_comm, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ioc fun x hx ↦
      hg (zpow_pos hβ0 k) ((zpow_pos hβ0 k).trans hx.1) hx.1.le

end MeasureTheory
