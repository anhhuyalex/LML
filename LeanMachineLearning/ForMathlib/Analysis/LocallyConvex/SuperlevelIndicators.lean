/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Bounded functions and the convex hull of the indicators of their superlevel sets

A function `f` with values in `[a, b]` is `a + ∫ 1_{f > t} dt` over `t ∈ [a, b]`. Riemann sums of
this integral converge uniformly. So `f = a + (b - a) g`, where `g` is a uniform limit of convex
combinations of the indicators of the sets `{f > t}`. If `|f| ≤ M`, then `f` is `3 M` times a
uniform limit of elements of the absolutely convex hull of these indicators. Hence a bounded class
of functions whose superlevel sets form a Vapnik–Chervonenkis class lies in a multiple of the closed
symmetric convex hull of a Vapnik–Chervonenkis class of indicators.

## Main results

* `Nat.abs_sub_card_filter_lt_mul_div_le`: the Riemann sum for one number.
* `exists_mem_convexHull_indicator_abs_sub_le`: the approximation of a function with values in
  `[a, b]`.
* `exists_mem_absConvexHull_indicator_abs_sub_le`: the approximation of a function with `|f| ≤ M`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.14.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer
  (1996), Section 2.6.
-/

public section

open Finset Set

/-- The number of the integers `1, …, m` below `m y` is `m y` up to an error of at most `1`, for
`y ∈ [0, 1]`. -/
theorem Nat.abs_sub_card_filter_lt_mul_div_le {m : ℕ} (hm : m ≠ 0) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    |y - #{i ∈ range m | ((i + 1 : ℕ) : ℝ) < m * y} / m| ≤ 1 / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.bot_lt
  have hmy : 0 ≤ m * y := mul_nonneg hm0.le hy.1
  -- The condition is `i + 1 < ⌈m y⌉`.
  have hcard : #{i ∈ range m | ((i + 1 : ℕ) : ℝ) < m * y} = ⌈m * y⌉₊ - 1 := by
    have hle : ⌈m * y⌉₊ ≤ m := Nat.ceil_le.2 (mul_le_of_le_one_right hm0.le hy.2)
    rw [← card_range (⌈m * y⌉₊ - 1)]
    congr 1
    ext i
    simp only [mem_filter, Finset.mem_range, ← Nat.lt_ceil]
    lia
  have h1 : m * y ≤ (⌈m * y⌉₊ - 1 : ℕ) + 1 := by
    have : (⌈m * y⌉₊ : ℝ) ≤ ((⌈m * y⌉₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast le_tsub_add
    exact (Nat.le_ceil _).trans this
  have h2 : ((⌈m * y⌉₊ - 1 : ℕ) : ℝ) ≤ m * y := by
    rcases Nat.eq_zero_or_pos ⌈m * y⌉₊ with h | h
    · simpa [h] using hmy
    · rw [Nat.cast_sub h, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hmy]
  rw [hcard, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ hm0, add_mul, one_div_mul_cancel hm0.ne']
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm0]
    linarith

variable {X : Type*} {f : X → ℝ} {a b M ε : ℝ}

/-- **Functions with values in `[a, b]` and the indicators of their superlevel sets**: for every
`ε > 0` there is a convex combination `g` of the indicators of the sets `{x | t < f x}` with
`|f - (a + (b - a) g)| ≤ ε` everywhere. -/
theorem exists_mem_convexHull_indicator_abs_sub_le (hf : ∀ x, f x ∈ Icc a b) (hε : 0 < ε) :
    ∃ g ∈ convexHull ℝ (range fun t : ℝ ↦ {x | t < f x}.indicator (1 : X → ℝ)),
      ∀ x, |f x - (a + (b - a) * g x)| ≤ ε := by
  rcases le_or_gt b a with hab | hab
  · refine ⟨_, subset_convexHull ℝ _ ⟨0, rfl⟩, fun x ↦ ?_⟩
    have h1 : a = b := le_antisymm ((hf x).1.trans (hf x).2) hab
    have h2 : f x = a := le_antisymm ((hf x).2.trans hab) (hf x).1
    simpa [h2, ← h1] using hε.le
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / ε)
  have hm0 : (0 : ℝ) < m := (div_pos (sub_pos.2 hab) hε).trans hm
  have hmne : m ≠ 0 := by exact_mod_cast hm0.ne'
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨∑ i ∈ range m, (1 / m : ℝ) •
    {x | a + (b - a) * ((i + 1 : ℕ) / m) < f x}.indicator (1 : X → ℝ),
    (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) ?_
      fun i _ ↦ subset_convexHull ℝ _ ⟨_, rfl⟩, fun x ↦ ?_⟩
  · simp [hm0.ne']
  have hy : (f x - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 (hf x).1) hba.le,
      (div_le_one hba).2 (sub_le_sub_right (hf x).2 a)⟩
  have hiff (i : ℕ) : a + (b - a) * ((i + 1 : ℕ) / m) < f x ↔
      ((i + 1 : ℕ) : ℝ) < m * ((f x - a) / (b - a)) := by
    rw [← lt_sub_iff_add_lt', ← lt_div_iff₀' hba, div_lt_iff₀' hm0]
  have hsum : (∑ i ∈ range m, (1 / m : ℝ) •
      {x | a + (b - a) * ((i + 1 : ℕ) / m) < f x}.indicator (1 : X → ℝ)) x =
      #{i ∈ range m | ((i + 1 : ℕ) : ℝ) < m * ((f x - a) / (b - a))} / m := by
    simp only [Finset.sum_apply, Pi.smul_apply, indicator_apply, mem_ofPred_eq, hiff,
      Pi.one_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_boole, one_div_mul_eq_div]
  have hkey := mul_le_mul_of_nonneg_left (Nat.abs_sub_card_filter_lt_mul_div_le hmne hy) hba.le
  rw [hsum]
  calc _ = (b - a) * |(f x - a) / (b - a) -
        #{i ∈ range m | ((i + 1 : ℕ) : ℝ) < m * ((f x - a) / (b - a))} / m| := by
        have h1 : (b - a) * ((f x - a) / (b - a)) = f x - a := by field_simp
        have h2 (r : ℝ) : (b - a) * |r| = |(b - a) * r| := by rw [abs_mul, abs_of_pos hba]
        rw [h2, mul_sub, h1, sub_sub]
    _ ≤ (b - a) * (1 / m) := hkey
    _ ≤ ε := by
        rw [mul_one_div, div_le_iff₀ hm0, ← div_le_iff₀' hε]
        exact hm.le

/-- **Bounded functions and the symmetric convex hull of indicators** (Exercise 13.14 of Boucheron,
Lugosi and Massart): if `|f| ≤ M`, then for every `ε > 0` there is a `g` in the absolutely convex
hull of the indicators of the sets `{x | t < f x}` with `|f - 3 M g| ≤ ε` everywhere. -/
theorem exists_mem_absConvexHull_indicator_abs_sub_le (hf : ∀ x, |f x| ≤ M) (hε : 0 < ε) :
    ∃ g ∈ absConvexHull ℝ (range fun t : ℝ ↦ {x | t < f x}.indicator (1 : X → ℝ)),
      ∀ x, |f x - 3 * M * g x| ≤ ε := by
  obtain ⟨g, hg, hfg⟩ := exists_mem_convexHull_indicator_abs_sub_le (fun x ↦ abs_le.1 (hf x)) hε
  set A := range fun t : ℝ ↦ {x | t < f x}.indicator (1 : X → ℝ)
  have hgA : g ∈ absConvexHull ℝ A := convexHull_min subset_absConvexHull convex_absConvexHull hg
  -- The constant function `1` is the indicator of the set where `f` exceeds `-M - 1`.
  have h1 : (1 : X → ℝ) ∈ absConvexHull ℝ A := by
    refine subset_absConvexHull ⟨-M - 1, ?_⟩
    ext x
    have : -M - 1 < f x := by linarith [(abs_le.1 (hf x)).1]
    simp [this]
  have hneg : -(1 : X → ℝ) ∈ absConvexHull ℝ A := balanced_absConvexHull.neg_mem_iff.2 h1
  refine ⟨(2 / 3 : ℝ) • g + (1 / 3 : ℝ) • -(1 : X → ℝ),
    absConvex_absConvexHull.2 hgA hneg (by norm_num) (by norm_num) (by norm_num), fun x ↦ ?_⟩
  convert hfg x using 2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul]
  ring
