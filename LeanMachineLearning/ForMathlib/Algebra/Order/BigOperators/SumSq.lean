/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Coordinates bounded by a sum of squares

Over a linearly ordered ring, a bound `∑ᵢ xᵢ² ≤ c²` with `0 ≤ c` bounds every coordinate:
`|xᵢ| ≤ c`. The double-sum form bounds every entry of a matrix by its Frobenius norm.

* `Finset.abs_apply_le_of_sum_sq_le`
* `Finset.abs_apply_apply_le_of_sum_sum_sq_le`
* `Finset.card_filter_lt_abs_le`: few coordinates are large

Over a commutative ring, `Finset.sum_sum_sq_mul_sub_mul` expands the squared Frobenius distance of
the rank-one matrices `a aᵀ` and `b bᵀ`.
-/

@[expose] public section

namespace Finset

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A coordinate of a vector is bounded by any nonnegative bound on the root of its sum of
squares. -/
theorem abs_apply_le_of_sum_sq_le {x : ι → R} {c : R} (hc : 0 ≤ c)
    (h : ∑ i, x i ^ 2 ≤ c ^ 2) (i : ι) : |x i| ≤ c :=
  abs_le.2 (abs_le_of_sq_le_sq'
    ((single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (mem_univ i)).trans h)
    hc)

/-- An entry of a matrix is bounded by any nonnegative bound on its Frobenius norm. -/
theorem abs_apply_apply_le_of_sum_sum_sq_le {T : ι → κ → R} {c : R} (hc : 0 ≤ c)
    (h : ∑ i, ∑ j, T i j ^ 2 ≤ c ^ 2) (i : ι) (j : κ) : |T i j| ≤ c :=
  abs_apply_le_of_sum_sq_le hc ((single_le_sum (f := fun i' => ∑ j, T i' j ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)).trans h) j

omit [Fintype ι] in
/-- If `∑ᵢ xᵢ² ≤ (k + 1) r²` with `0 ≤ r`, then at most `k` of the numbers `|xᵢ|` are larger
than `r`. -/
theorem card_filter_lt_abs_le {s : Finset ι} {x : ι → R} {r : R} {k : ℕ} (hr : 0 ≤ r)
    (h : ∑ i ∈ s, x i ^ 2 ≤ (k + 1) * r ^ 2) : (s.filter fun i => r < |x i|).card ≤ k := by
  by_contra! hk
  have h1 : ((s.filter fun i => r < |x i|).card : R) * r ^ 2 < ∑ i ∈ s, x i ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun i hi => ?_).trans_le
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg _)
    rw [← sq_abs (x i)]
    exact pow_lt_pow_left₀ (mem_filter.1 hi).2 hr two_ne_zero
  have h2 : (k : R) + 1 ≤ ((s.filter fun i => r < |x i|).card : R) := by exact_mod_cast hk
  exact (h1.trans_le h).not_ge (mul_le_mul_of_nonneg_right h2 (sq_nonneg r))

omit [Fintype ι] in
/-- The squared Frobenius distance between the rank-one matrices `a aᵀ` and `b bᵀ`. -/
theorem sum_sum_sq_mul_sub_mul {S : Type*} [CommRing S] (s : Finset ι) (a b : ι → S) :
    ∑ i ∈ s, ∑ j ∈ s, (a i * a j - b i * b j) ^ 2 =
      (∑ i ∈ s, a i ^ 2) ^ 2 - 2 * (∑ i ∈ s, a i * b i) ^ 2 + (∑ i ∈ s, b i ^ 2) ^ 2 := by
  have e (i j : ι) : (a i * a j - b i * b j) ^ 2 =
      a i ^ 2 * a j ^ 2 - 2 * (a i * b i * (a j * b j)) + b i ^ 2 * b j ^ 2 := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sq (∑ i ∈ s, _)]

end Finset
