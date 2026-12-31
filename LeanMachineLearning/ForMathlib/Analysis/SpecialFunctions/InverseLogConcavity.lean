/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concavity of the inverse of a logarithm

The function `x ↦ 1 / (1 - log x / 2)` is concave on `(0, 1]`. By Jensen's inequality, a sum of
terms `b i / (1 + log (√(b i) / a i))`, as in Talagrand's `L¹`–`L²` inequality, is at most the
single term `b / (1 + log (√b / a))` with `b = ∑ b i` and `a ^ 2 = ∑ (a i) ^ 2`.

## Main results

* `Real.concaveOn_inv_one_sub_log_div_two`: the concavity.
* `Real.sum_sq_div_one_add_log_le`: the inequality for sums.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.11(a).
-/

public section

open Finset Set

namespace Real

/-- `x ↦ 1 / (1 + log (x ^ (-1 / 2)))` is concave on `(0, 1]` (van Handel, Problem 8.11(a)). The
limit at `0` is `0`, but the convention `log 0 = 0` gives the value `1` there. -/
theorem concaveOn_inv_one_sub_log_div_two :
    ConcaveOn ℝ (Ioc 0 1) fun x : ℝ => (1 - log x / 2)⁻¹ := by
  have hpos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < 1 - log x / 2 := by
    linarith [log_nonpos hx.1.le hx.2]
  have hder {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x : ℝ => (1 - log x / 2)⁻¹) (2 * (x * (1 - log x / 2) ^ 2))⁻¹ x := by
    have hx0 := hx.1.ne'
    refine (((hasDerivAt_log hx0).div_const 2).const_sub 1).fun_inv
      (hpos (Ioo_subset_Ioc_self hx)).ne' |>.congr_deriv ?_
    field_simp
  -- the denominator of the derivative is increasing
  have hmono : MonotoneOn (fun x : ℝ => x * (1 - log x / 2) ^ 2) (Ioc 0 1) := by
    have hd {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => x * (1 - log x / 2) ^ 2)
        ((1 - log x / 2) * (-log x / 2)) x := by
      refine ((hasDerivAt_id x).mul (((hasDerivAt_log hx.ne').div_const 2).const_sub 1
        |>.fun_pow 2)).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun x hx => (hd hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    all_goals rw [interior_Ioc] at hx
    · exact (hd hx.1).differentiableAt.differentiableWithinAt
    · rw [(hd hx.1).deriv]
      exact mul_nonneg (hpos (Ioo_subset_Ioc_self hx)).le
        (by linarith [log_nonpos hx.1.le hx.2.le])
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioc 0 1) (fun x hx => ?_) (fun x hx => ?_)
    fun x hx y hy hxy => ?_
  · exact ((((hasDerivAt_log hx.1.ne').div_const 2).const_sub 1).fun_inv
      (hpos hx).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    exact (hder hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc] at hx hy
    rw [(hder hx).deriv, (hder hy).deriv]
    have hx' := Ioo_subset_Ioc_self hx
    refine inv_anti₀ (mul_pos two_pos (mul_pos hx.1 (pow_pos (hpos hx') 2))) ?_
    exact mul_le_mul_of_nonneg_left (hmono hx' (Ioo_subset_Ioc_self hy) hxy) zero_le_two

/-- **Jensen's inequality for the bound in the `L¹`–`L²` inequality**: if `0 ≤ a i ≤ b i` and `b i`
vanishes where `a i` does, then `∑ (b i)² / (1 + log (b i / a i))` is at most
`B / (1 + log (B / A) / 2)`, where `A = ∑ (a i)²` and `B = ∑ (b i)²`. -/
theorem sum_sq_div_one_add_log_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (h0 : ∀ i ∈ s, a i = 0 → b i = 0) :
    ∑ i ∈ s, b i ^ 2 / (1 + log (b i / a i)) ≤
      (∑ i ∈ s, b i ^ 2) / (1 + log ((∑ i ∈ s, b i ^ 2) / ∑ i ∈ s, a i ^ 2) / 2) := by
  -- the terms with `b i = 0` do not contribute
  wlog hb : ∀ i ∈ s, 0 < b i generalizing s
  · have hz {i : ι} (hi : i ∈ s) (hn : i ∉ s.filter fun i => 0 < b i) : b i = 0 ∧ a i = 0 := by
      have h1 : b i ≤ 0 := not_lt.1 fun h => hn (mem_filter.2 ⟨hi, h⟩)
      exact ⟨le_antisymm h1 ((ha i hi).trans (hab i hi)),
        le_antisymm ((hab i hi).trans h1) (ha i hi)⟩
    have h := this (s.filter fun i => 0 < b i) (fun i hi => ha i (mem_filter.1 hi).1)
      (fun i hi => hab i (mem_filter.1 hi).1) (fun i hi => h0 i (mem_filter.1 hi).1)
      fun i hi => (mem_filter.1 hi).2
    rwa [sum_subset (filter_subset _ s) fun i hi hn => by simp [hz hi hn],
      sum_subset (filter_subset _ s) fun i hi hn => by simp [hz hi hn],
      sum_subset (filter_subset _ s) fun i hi hn => by simp [hz hi hn]] at h
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have ha' (i : ι) (hi : i ∈ s) : 0 < a i :=
    (ha i hi).lt_of_ne fun h => (hb i hi).ne' (h0 i hi h.symm)
  have hB : 0 < ∑ i ∈ s, b i ^ 2 := sum_pos (fun i hi => pow_pos (hb i hi) 2) hs
  have hmem (i : ι) (hi : i ∈ s) : a i ^ 2 / b i ^ 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (pow_pos (ha' i hi) 2) (pow_pos (hb i hi) 2),
      div_le_one_of_le₀ (pow_le_pow_left₀ (ha i hi) (hab i hi) 2) (sq_nonneg _)⟩
  have hJ := concaveOn_inv_one_sub_log_div_two.le_map_centerMass
    (t := s) (w := fun i => b i ^ 2) (fun i _ => sq_nonneg _) hB hmem
  simp only [centerMass, smul_eq_mul, Function.comp_apply] at hJ
  have hsum : ∑ i ∈ s, b i ^ 2 * (a i ^ 2 / b i ^ 2) = ∑ i ∈ s, a i ^ 2 :=
    sum_congr rfl fun i hi => mul_div_cancel₀ _ (pow_pos (hb i hi) 2).ne'
  rw [hsum, inv_mul_le_iff₀ hB] at hJ
  refine (sum_congr rfl fun i hi => ?_).trans_le (hJ.trans_eq ?_)
  · rw [log_div (pow_pos (ha' i hi) 2).ne' (pow_pos (hb i hi) 2).ne',
      log_div (hb i hi).ne' (ha' i hi).ne']
    simp only [log_pow, div_eq_mul_inv]
    push_cast
    ring_nf
  · rw [div_eq_mul_inv (∑ i ∈ s, b i ^ 2), inv_mul_eq_div, ← inv_div (∑ i ∈ s, b i ^ 2), log_inv]
    ring_nf

end Real
