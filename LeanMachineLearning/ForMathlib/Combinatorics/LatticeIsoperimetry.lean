/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import TauCeti.InformationTheory.LabelEntropy.Shearer

/-!
# The isoperimetric inequality of lattices and tori

Let `S` be a nonempty finite set in a product `∏ j, G j` of `d` groups, and let `g j ∈ G j` be
steps whose order exceeds `|S|`, such as `1` in `ℤ` or in a large cyclic group. Then `S` has at
least `2 d |S|^((d-1)/d)` edges `x ~ x ± g j e_j` to its complement. Each line along `g j e_j`
that meets `S` leaves it at least twice, so the edges in direction `j` number at least twice the
size of the projection of `S` along `j`. The Loomis–Whitney inequality, which is Shearer's lemma
for the sets of all coordinates but one, and the inequality of the arithmetic and geometric means
conclude. Cubes give equality.

## Main results

* `Finset.pow_mul_card_pow_le_sum_card_exit_pow`: the isoperimetric inequality, in the form
  `(2 d)^d |S|^(d-1) ≤ |∂S|^d`, on lattices `ℤ^ι`, on large tori and on any product of groups.

## References

* L. H. Loomis, H. Whitney, *An inequality related to the isoperimetric inequality*, Bull. Amer.
  Math. Soc. 55 (1949), 961–962.
* The use for degrees of low temperature coefficients is Lemma G.1 of J. Li, Y. Li, Y. Qi,
  H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the arithmetic construction*,
  arXiv:2612.31314 (2026).
-/

public section

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ i, AddGroup (G i)]
  [∀ i, DecidableEq (G i)]

/-- A finite set leaves along the step `h` at least once on each line in the direction `j` that
meets it, if the order of `h` exceeds the number of its elements. -/
private lemma card_image_restrict_le_card_exit (S : Finset (∀ i, G i)) (j : ι) (h : G j)
    (hh : ∀ n, 0 < n → n ≤ #S → n • h ≠ 0) :
    #(S.image (univ.erase j).restrict) ≤ #{x ∈ S | x + Pi.single j h ∉ S} := by
  refine card_le_card_of_surjOn (univ.erase j).restrict fun p hp ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hp)
  have hres (n : ℕ) : (univ.erase j).restrict (x + Pi.single j (n • h)) =
      (univ.erase j).restrict x := by
    ext ⟨i, hi⟩
    simp [Pi.single_eq_of_ne (mem_erase.1 hi).1]
  by_contra hcon
  have hmem (n : ℕ) : x + Pi.single j (n • h) ∈ S := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      by_contra hn
      refine hcon ⟨_, mem_coe.2 (mem_filter.2 ⟨ih, ?_⟩), hres n⟩
      rwa [add_assoc, ← Pi.single_add, ← succ_nsmul]
  have hinj : Set.InjOn (fun n : ℕ ↦ x + Pi.single j (n • h)) (range (#S + 1)) := by
    intro a ha b hb hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
    have hb' := mem_range.1 (mem_coe.1 hb)
    have h1 : a • h = b • h := Pi.single_injective j (add_left_cancel hab)
    have h2 : (b - a) • h = 0 := by
      rw [← Nat.sub_add_cancel hle, add_nsmul] at h1
      exact add_right_cancel (b := a • h) (by rw [zero_add, ← h1])
    by_contra hne
    exact hh (b - a) (by omega) (by omega) h2
  have hcard := card_le_card_of_injOn _ (fun n _ ↦ hmem n) hinj
  simp at hcard

/-- **The isoperimetric inequality of lattices and tori.** A nonempty finite set `S` in a product
of `d` groups, with steps `g j` of order larger than `|S|`, has at least `2 d |S|^((d-1)/d)` edges
to its complement. -/
theorem pow_mul_card_pow_le_sum_card_exit_pow {S : Finset (∀ i, G i)} (hS : S.Nonempty)
    (g : ∀ i, G i) (hg : ∀ j n, 0 < n → n ≤ #S → n • g j ≠ 0) :
    (2 * Fintype.card ι) ^ Fintype.card ι * #S ^ (Fintype.card ι - 1) ≤
      (∑ j, (#{x ∈ S | x + Pi.single j (g j) ∉ S} + #{x ∈ S | x - Pi.single j (g j) ∉ S})) ^
        Fintype.card ι := by
  set d := Fintype.card ι with hd
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · simp [h0]
  set a : ι → ℕ := fun j ↦ #(S.image (univ.erase j).restrict) with ha
  have hLW : #S ^ (d - 1) ≤ ∏ j, a j := by
    rcases Nat.eq_zero_or_pos (d - 1) with h1 | h1
    · rw [h1, pow_zero]
      exact Finset.one_le_prod fun j _ ↦ (hS.image _).card_pos
    refine card_pow_le_prod_card_image_restrict S univ (fun j ↦ univ.erase j) h1.ne' fun i ↦ ?_
    have h : (univ.filter fun j ↦ i ∈ univ.erase j) = univ.erase i := by
      ext j
      simp [eq_comm]
    rw [h, card_erase_of_mem (mem_univ i), card_univ]
  have hsum : 2 * ∑ j, a j ≤ ∑ j, (#{x ∈ S | x + Pi.single j (g j) ∉ S} +
      #{x ∈ S | x - Pi.single j (g j) ∉ S}) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have h1 := card_image_restrict_le_card_exit S j (g j) (hg j)
    have h2 := card_image_restrict_le_card_exit S j (-g j) fun n hn hn' ↦ by
      rw [neg_nsmul, Ne, neg_eq_zero]
      exact hg j n hn hn'
    simp only [Pi.single_neg, ← sub_eq_add_neg] at h2
    simp only [ha]
    omega
  have hAM : d ^ d * ∏ j, a j ≤ (∑ j, a j) ^ d := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast h0
    have h := Real.geom_mean_le_arith_mean univ (fun _ ↦ (1 : ℝ)) (fun j ↦ (a j : ℝ))
      (fun _ _ ↦ zero_le_one) (by simpa [← hd] using hd0) fun _ _ ↦ Nat.cast_nonneg _
    simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hd] at h
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun j _ ↦ Nat.cast_nonneg _) _)
      h d
    rw [Real.rpow_inv_natCast_pow (prod_nonneg fun j _ ↦ Nat.cast_nonneg _) h0.ne', div_pow,
      le_div_iff₀ (pow_pos hd0 _), mul_comm] at hpow
    exact_mod_cast hpow
  calc (2 * d) ^ d * #S ^ (d - 1) ≤ (2 * d) ^ d * ∏ j, a j := Nat.mul_le_mul_left _ hLW
    _ = 2 ^ d * (d ^ d * ∏ j, a j) := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ d * (∑ j, a j) ^ d := Nat.mul_le_mul_left _ hAM
    _ = (2 * ∑ j, a j) ^ d := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hsum _

end Finset
