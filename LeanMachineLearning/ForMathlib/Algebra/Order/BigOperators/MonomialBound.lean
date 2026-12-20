/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A monomial is bounded by the powers of its total degree

For nonnegative `x i`, `∏ i, x i ^ k i ≤ 1 + ∑ i, x i ^ K` with `K = ∑ i, k i`. This reduces the
moments of a product of powers to the moments of the single factors.

A monomial in numbers of absolute value at most one has absolute value at most one
(`Finset.abs_prod_pow_le_one`, and `Finset.abs_prod_pow_mul_pow_le_one` for monomials in pairs, such
as the joint monomials of two overlaps).
-/

@[expose] public section

/-- `|x ^ m₁ * y ^ m₂| ≤ 1` when `|x| ≤ 1` and `|y| ≤ 1`. -/
theorem abs_pow_mul_pow_le_one {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y : R} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (m₁ m₂ : ℕ) : |x ^ m₁ * y ^ m₂| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_pow]
  calc |x| ^ m₁ * |y| ^ m₂ ≤ 1 * |y| ^ m₂ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hx) (pow_nonneg (abs_nonneg _) _)
    _ ≤ 1 := by rw [one_mul]; exact pow_le_one₀ (abs_nonneg _) hy

namespace Finset

/-- A monomial in numbers of absolute value at most one has absolute value at most one. -/
theorem abs_prod_pow_le_one {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) {x : ι → R} (hx : ∀ i ∈ s, |x i| ≤ 1) (m : ι → ℕ) :
    |∏ i ∈ s, x i ^ m i| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i hi => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i hi)

/-- A monomial in pairs `(x i, y i)` of numbers of absolute value at most one has absolute value at
most one. -/
theorem abs_prod_pow_mul_pow_le_one {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) {x y : ι → R} (hx : ∀ i ∈ s, |x i| ≤ 1)
    (hy : ∀ i ∈ s, |y i| ≤ 1) (m₁ m₂ : ι → ℕ) : |∏ i ∈ s, x i ^ m₁ i * y i ^ m₂ i| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i hi =>
    abs_pow_mul_pow_le_one (hx i hi) (hy i hi) _ _

/-- A monomial is at most one plus the sum of the powers of its total degree. -/
theorem prod_pow_le_one_add_sum_pow {ι R : Type*} [CommSemiring R] [LinearOrder R]
    [IsOrderedRing R] (s : Finset ι) (k : ι → ℕ) {x : ι → R} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, x i ^ k i ≤ 1 + ∑ i ∈ s, x i ^ ∑ j ∈ s, k j := by
  have h0 : 0 ≤ ∑ i ∈ s, x i ^ ∑ j ∈ s, k j := Finset.sum_nonneg fun i hi => pow_nonneg (hx i hi) _
  by_cases h : ∀ i ∈ s, x i ≤ 1
  · exact (prod_le_one₀ (fun i hi => pow_nonneg (hx i hi) _)
      fun i hi => pow_le_one₀ (hx i hi) (h i hi)).trans (le_add_of_nonneg_right h0)
  · push Not at h
    obtain ⟨j, hj, hj1⟩ := h
    obtain ⟨m, hm, hmax⟩ := s.exists_max_image x ⟨j, hj⟩
    calc ∏ i ∈ s, x i ^ k i ≤ ∏ i ∈ s, x m ^ k i := prod_le_prod₀
          (fun i hi => pow_nonneg (hx i hi) _) fun i hi => pow_le_pow_left₀ (hx i hi) (hmax i hi) _
      _ = x m ^ ∑ j ∈ s, k j := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ∑ i ∈ s, x i ^ ∑ j ∈ s, k j :=
        Finset.single_le_sum (f := fun i => x i ^ ∑ j ∈ s, k j)
          (fun i hi => pow_nonneg (hx i hi) _) hm
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

end Finset
