/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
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

* `MeasureTheory.mul_tsum_geometric_mul_le_setLIntegral_Ioc`: the first inequality.
* `MeasureTheory.setLIntegral_Ioc_le_mul_tsum_geometric`: the second inequality.
-/

open Set
open scoped ENNReal NNReal

public section

namespace MeasureTheory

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

/-- The geometric Riemann sum with the values at the right end points is at most the integral. -/
theorem mul_tsum_geometric_mul_le_setLIntegral_Ioc (hg : AntitoneOn g (Ioi 0)) (hα1 : α < 1)
    (r : ℝ≥0) :
    (1 - α : ℝ≥0∞) * ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * g (r * α ^ n : ℝ≥0) ≤
      ∫⁻ ε in Ioc (0 : ℝ) r, g ε := by
  have hanti : Antitone fun n : ℕ => ((r * α ^ n : ℝ≥0) : ℝ) := fun m n h => by
    refine NNReal.coe_le_coe.2 ?_
    gcongr r * ?_
    exact pow_le_pow_of_le_one zero_le hα1.le h
  have hdisj : Pairwise (Function.onFun Disjoint
      fun n : ℕ => Ioc ((r * α ^ (n + 1) : ℝ≥0) : ℝ) (r * α ^ n : ℝ≥0)) :=
    hanti.pairwise_disjoint_on_Ioc_succ
  have hsub : ⋃ n : ℕ, Ioc ((r * α ^ (n + 1) : ℝ≥0) : ℝ) (r * α ^ n : ℝ≥0) ⊆ Ioc (0 : ℝ) r :=
    iUnion_subset fun n => Ioc_subset_Ioc (NNReal.coe_nonneg _) (by simpa using hanti n.zero_le)
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← mul_assoc, ← volume_Ioc_geometric, mul_comm (volume _), ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
  have hx0 : 0 < x := (NNReal.coe_nonneg _).trans_lt hx.1
  exact hg hx0 (hx0.trans_le hx.2) hx.2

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

end MeasureTheory
