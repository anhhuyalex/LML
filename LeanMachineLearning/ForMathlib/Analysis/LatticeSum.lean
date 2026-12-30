/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial sums of the inverse square over a lattice

In dimension `d ≥ 3` the sum of `1 / |m|²` over the nonzero points of `ℤ^d` in the cube of radius
`R` is `O(R^(d - 2))`. Mathlib's `ZLattice` bounds cover the summable exponents only (`r < -d`);
here the exponent `-2` is above `-d` and the sum grows.

## Main results

* `card_piFinset_Icc_neg_self`, `card_piFinset_Icc_sdiff_le`: the points of a cube of `ℤ^d` and of
  its outer shell.
* `sum_piFinset_Icc_inv_sum_sq_le`: the bound `2 d 3^(d - 1) R^(d - 2)`.
* `sum_inv_le_of_injOn_momenta`: the same bound for a spectrum comparable to `|m|²`.
-/

public section

open Finset

variable {ι : Type*} [Fintype ι]

/-- The cube of radius `R` in `ℤ^ι`. -/
local notation "B[" R "]" =>
  (Fintype.piFinset fun _ : ι ↦ Finset.Icc (-((R : ℕ) : ℤ)) ((R : ℕ) : ℤ))

/-- The number of points of the cube of radius `R`. -/
theorem card_piFinset_Icc_neg_self [DecidableEq ι] (R : ℕ) :
    (#(B[R] : Finset (ι → ℤ)) : ℝ) = (2 * R + 1) ^ Fintype.card ι := by
  have h : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc, h]
  push_cast
  ring

/-- **The outer shell of a cube**: at most `2 d (2 R + 1)^(d - 1)` points of the cube of radius
`R ≥ 1` in `ℤ^d` are outside the cube of radius `R - 1`. -/
theorem card_piFinset_Icc_sdiff_le [DecidableEq ι] (R : ℕ) (hR : 1 ≤ R) :
    (#((B[R] : Finset (ι → ℤ)) \ B[R - 1]) : ℝ) ≤
      2 * Fintype.card ι * (2 * R + 1) ^ (Fintype.card ι - 1) := by
  have hsub : (B[R - 1] : Finset (ι → ℤ)) ⊆ B[R] := by
    refine Fintype.piFinset_subset _ _ fun _ ↦ Icc_subset_Icc ?_ ?_ <;> omega
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_piFinset_Icc_neg_self,
    card_piFinset_Icc_neg_self]
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans_eq ?_)
  have h1 : (2 * (R : ℝ) + 1) - (2 * ((R - 1 : ℕ) : ℝ) + 1) = 2 := by
    rw [Nat.cast_sub hR]
    push_cast
    ring
  have h2 : (((R - 1 : ℕ) : ℝ)) ≤ R := by exact_mod_cast Nat.sub_le R 1
  rw [h1, abs_two, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    max_eq_left (by linarith)]

/-- The shell of radius `R + 1` contributes at most `2 d 3^(d - 1) (R + 1)^(d - 3)`. -/
private lemma sum_shell_inv_sum_sq_le [DecidableEq ι] (hd : 3 ≤ Fintype.card ι) (R : ℕ) :
    ∑ m ∈ (B[R + 1] : Finset (ι → ℤ)) \ B[R], (∑ i, (m i : ℝ) ^ 2)⁻¹ ≤
      2 * Fintype.card ι * 3 ^ (Fintype.card ι - 1) * (R + 1) ^ (Fintype.card ι - 3) := by
  set d := Fintype.card ι with hdd
  have hsub : (B[R] : Finset (ι → ℤ)) ⊆ B[R + 1] := by
    refine Fintype.piFinset_subset _ _ fun _ ↦ Icc_subset_Icc ?_ ?_ <;> push_cast <;> omega
  have h1 : ∀ m ∈ (B[R + 1] : Finset (ι → ℤ)) \ B[R],
      (∑ i, (m i : ℝ) ^ 2)⁻¹ ≤ (((R : ℝ) + 1) ^ 2)⁻¹ := by
    intro m hm
    obtain ⟨i, hi⟩ : ∃ i, m i ∉ Icc (-(R : ℤ)) R := by
      simpa only [Fintype.mem_piFinset, not_forall] using (mem_sdiff.1 hm).2
    have h2 : (R : ℤ) + 1 ≤ |m i| := by
      rw [mem_Icc, ← abs_le, not_le] at hi
      omega
    have h3 : ((R : ℝ) + 1) ^ 2 ≤ (m i : ℝ) ^ 2 := by
      rw [← sq_abs (m i : ℝ)]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) 2
    refine inv_anti₀ (by positivity) (h3.trans ?_)
    exact single_le_sum (f := fun j ↦ (m j : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  have hcard : (#((B[R + 1] : Finset (ι → ℤ)) \ B[R]) : ℝ) ≤
      2 * d * (3 * (R + 1)) ^ (d - 1) := by
    have h := card_piFinset_Icc_sdiff_le (ι := ι) (R + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    refine h.trans ?_
    gcongr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) R]
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  have h5 : d - 1 = (d - 3) + 2 := by omega
  have h6 : ((R : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_pow, h5, pow_add ((R : ℝ) + 1)]
  field_simp

/-- **The inverse square summed over a cube** in dimension `d ≥ 3` grows at most like
`R^(d - 2)`. The point `0` contributes nothing, as `0⁻¹ = 0`. -/
theorem sum_piFinset_Icc_inv_sum_sq_le [DecidableEq ι] (hd : 3 ≤ Fintype.card ι) (R : ℕ) :
    ∑ m ∈ (B[R] : Finset (ι → ℤ)), (∑ i, (m i : ℝ) ^ 2)⁻¹ ≤
      2 * Fintype.card ι * 3 ^ (Fintype.card ι - 1) * R ^ (Fintype.card ι - 2) := by
  set d := Fintype.card ι with hdd
  set C : ℝ := 2 * d * 3 ^ (d - 1) with hC
  induction R with
  | zero =>
    have h0 : (B[0] : Finset (ι → ℤ)) = {0} := by
      ext m
      simp [funext_iff]
    rw [h0, sum_singleton, Nat.cast_zero (R := ℝ), zero_pow (by omega : d - 2 ≠ 0)]
    simp
  | succ R ih =>
    have hsub : (B[R] : Finset (ι → ℤ)) ⊆ B[R + 1] := by
      refine Fintype.piFinset_subset _ _ fun _ ↦ Icc_subset_Icc ?_ ?_ <;> push_cast <;> omega
    have hstep : (R : ℝ) ^ (d - 2) + (R + 1) ^ (d - 3) ≤ (R + 1) ^ (d - 2) := by
      have h1 : d - 2 = (d - 3) + 1 := by omega
      rw [h1, pow_succ, pow_succ, mul_add_one]
      gcongr
      linarith
    rw [← sum_sdiff hsub]
    refine (add_le_add (sum_shell_inv_sum_sq_le hd R) ih).trans ?_
    rw [← hC, ← mul_add, add_comm]
    push_cast
    exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- **A spectral sum compared with the lattice sum.** If the points of `S` have distinct momenta
`m a ≠ 0` in the cube of radius `R` and `c |m a|² ≤ lam a`, then `∑_{a ∈ S} 1 / lam a` is at most
`c⁻¹ 2 d 3^(d - 1) R^(d - 2)` in dimension `d ≥ 3`. -/
theorem sum_inv_le_of_injOn_momenta {α : Type*} (hd : 3 ≤ Fintype.card ι) {R : ℕ} {c : ℝ}
    (hc : 0 < c) (S : Finset α) (m : α → ι → ℤ) (hinj : Set.InjOn m S) (lam : α → ℝ)
    (hR : ∀ a ∈ S, ∀ i, |m a i| ≤ R) (hm : ∀ a ∈ S, 0 < ∑ i, (m a i : ℝ) ^ 2)
    (hlam : ∀ a ∈ S, c * ∑ i, (m a i : ℝ) ^ 2 ≤ lam a) :
    ∑ a ∈ S, (lam a)⁻¹ ≤
      c⁻¹ * (2 * Fintype.card ι * 3 ^ (Fintype.card ι - 1) * R ^ (Fintype.card ι - 2)) := by
  classical
  have h1 : ∀ a ∈ S, (lam a)⁻¹ ≤ c⁻¹ * (∑ i, (m a i : ℝ) ^ 2)⁻¹ := fun a ha ↦ by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hc (hm a ha)) (hlam a ha)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
  rw [← sum_image (g := m) (f := fun p : ι → ℤ ↦ (∑ i, (p i : ℝ) ^ 2)⁻¹) hinj]
  refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity).trans
    (sum_piFinset_Icc_inv_sum_sq_le hd R)
  refine image_subset_iff.2 fun a ha ↦ Fintype.mem_piFinset.2 fun i ↦ ?_
  exact mem_Icc.2 (abs_le.1 (hR a ha i))
