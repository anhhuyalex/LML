/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sums over blocks of indices

The indices `0, …, K * q - 1` are divided into `K` blocks of `q` consecutive indices. The block of
`i` is `i / q`.

## Main results

* `Fintype.sum_eq_sum_fiber_add_sum_erase`: a sum over the fibres of a map, with one fibre written
  separately.
* `Fin.card_filter_val_div_eq`: every block has `q` elements.
* `sum_abs_sub_le_of_blocks`: the oscillations of a monotone function inside the blocks have a sum
  that is controlled by the total increment.
-/

public section

/-- Splitting a sum over a finite type into the sums over the fibres of a map `g`, with the fibre of
`k₀` written separately. -/
theorem Fintype.sum_eq_sum_fiber_add_sum_erase {ι J A : Type*} [Fintype ι] [Fintype J]
    [DecidableEq J] [AddCommMonoid A] (g : ι → J) (k₀ : J) (F : ι → A) : ∑ i, F i =
      ∑ i with g i = k₀, F i + ∑ k ∈ Finset.univ.erase k₀, ∑ i with g i = k, F i :=
  (Finset.sum_fiberwise _ g F).symm.trans
    (Finset.add_sum_erase _ (fun k => ∑ i with g i = k, F i) (Finset.mem_univ k₀)).symm

/-- For `n = K * q`, the elements of `Fin n` whose quotient by `q` is `k < K` form a set of `q`
elements. -/
theorem Fin.card_filter_val_div_eq {n K q : ℕ} (hn : n = K * q) (hq : 0 < q) {k : ℕ} (hk : k < K) :
    (Finset.univ.filter fun i : Fin n => i.val / q = k).card = q := by
  have h : (Finset.univ.filter fun i : Fin n => i.val / q = k).map Fin.valEmbedding =
      Finset.Ico (k * q) ((k + 1) * q) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter_univ, Fin.valEmbedding_apply, Finset.mem_Ico,
      Nat.div_eq_iff hq]
    have h1 : (k + 1) * q ≤ n := hn ▸ Nat.mul_le_mul_right q hk
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Nat.add_mul]
      omega
    · intro hi
      exact ⟨⟨i, hi.2.trans_le h1⟩, by rw [Nat.add_mul] at hi; simp only; omega, rfl⟩
  rw [← Finset.card_map, h, Nat.card_Ico, Nat.add_mul]
  omega

/-- **The oscillation of a monotone function inside blocks.** Let `p 0 ≤ … ≤ p n` with `n = K * q`,
and divide the indices `1, …, n` into `K` blocks of `q` consecutive ones. The sum of `|p i - p j|`
over all pairs in a common block is at most `q ^ 2 * (p n - p 0)`. -/
theorem sum_abs_sub_le_of_blocks {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n K q : ℕ} (hn : n = K * q) (hq : 0 < q) {p : ℕ → R}
    (hp : ∀ i j, i ≤ j → j ≤ n → p i ≤ p j) :
    ∑ k : Fin K, ∑ i : Fin n with i.val / q = k, ∑ j : Fin n with j.val / q = k,
      |p (i + 1) - p (j + 1)| ≤ q ^ 2 * (p n - p 0) := by
  have key (k : Fin K) (i : Fin n) (hi : i.val / q = k) :
      p (k * q) ≤ p (i + 1) ∧ p (i + 1) ≤ p ((k + 1) * q) := by
    have h1 : (k.val + 1) * q ≤ n := hn ▸ Nat.mul_le_mul_right q k.isLt
    rw [Nat.div_eq_iff hq] at hi
    rw [Nat.add_mul] at h1 ⊢
    exact ⟨hp _ _ (by omega) (by omega), hp _ _ (by omega) (by omega)⟩
  have h (k : Fin K) : ∑ i : Fin n with i.val / q = k, ∑ j : Fin n with j.val / q = k,
      |p (i + 1) - p (j + 1)| ≤ q ^ 2 * (p ((k + 1) * q) - p (k * q)) := by
    refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      (abs_sub_le_iff.2 ⟨?_, ?_⟩ : _ ≤ p ((k + 1) * q) - p (k * q))).trans_eq ?_
    · exact sub_le_sub (key k i (Finset.mem_filter_univ i |>.1 hi)).2
        (key k j (Finset.mem_filter_univ j |>.1 hj)).1
    · exact sub_le_sub (key k j (Finset.mem_filter_univ j |>.1 hj)).2
        (key k i (Finset.mem_filter_univ i |>.1 hi)).1
    · simp only [Finset.sum_const, Fin.card_filter_val_div_eq hn hq k.isLt, nsmul_eq_mul]
      ring
  refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => p ((k + 1) * q) - p (k * q)),
    Finset.sum_range_sub fun k => p (k * q)]
  simp only [zero_mul, ← hn]
