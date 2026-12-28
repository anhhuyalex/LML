/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import TauCeti.InformationTheory.LabelEntropy.Shearer

/-!
# The isoperimetric inequality of the integer lattice

A nonempty finite set `S` in `ℤ^ι`, with `d = |ι|`, has at least `2 d |S|^((d-1)/d)` edges to its
complement. Each line parallel to an axis that meets `S` leaves it at least twice, so the edges in
direction `j` number at least twice the size of the projection of `S` along `j`. The Loomis–Whitney
inequality, which is Shearer's lemma for the sets of all coordinates but one, and the inequality of
the arithmetic and geometric means conclude. Cubes give equality.

## Main results

* `Finset.pow_mul_card_pow_le_sum_card_exit_pow`: the isoperimetric inequality, in the form
  `(2 d)^d |S|^(d-1) ≤ |∂S|^d`.

## References

* L. H. Loomis, H. Whitney, *An inequality related to the isoperimetric inequality*, Bull. Amer.
  Math. Soc. 55 (1949), 961–962.
* The use for degrees of low temperature coefficients is Lemma G.1 of J. Li, Y. Li, Y. Qi,
  H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the arithmetic construction*,
  arXiv:2612.31314 (2026).
-/

public section

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite set leaves along the direction `v` at least once on each line parallel to `j` that
meets it, if `v` increases the coordinate `j` and fixes the others. -/
private lemma card_image_restrict_le_card_exit (S : Finset (ι → ℤ)) (j : ι) (ε : ℤˣ) :
    #(S.image (univ.erase j).restrict) ≤ #{x ∈ S | x + Pi.single j (ε : ℤ) ∉ S} := by
  refine card_le_card_of_surjOn (univ.erase j).restrict fun p hp ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hp)
  obtain ⟨y, hy, hmax⟩ := (S.filter fun y ↦ (univ.erase j).restrict y =
    (univ.erase j).restrict x).exists_max_image (fun y ↦ (ε : ℤ) * y j)
    ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  obtain ⟨hyS, hyx⟩ := mem_filter.1 hy
  refine ⟨y, mem_coe.2 (mem_filter.2 ⟨hyS, fun h ↦ ?_⟩), hyx⟩
  have hres : (univ.erase j).restrict (y + Pi.single j (ε : ℤ)) =
      (univ.erase j).restrict x := by
    rw [← hyx]
    ext ⟨i, hi⟩
    simp [Pi.single_eq_of_ne (mem_erase.1 hi).1]
  have h1 := hmax _ (mem_filter.2 ⟨h, hres⟩)
  have h2 : (ε : ℤ) * (ε : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [Pi.add_apply, Pi.single_eq_same, mul_add, h2] at h1
  omega

/-- **The isoperimetric inequality of `ℤ^ι`.** A nonempty finite set `S` has at least
`2 d |S|^((d-1)/d)` edges to its complement, where `d` is the dimension. -/
theorem pow_mul_card_pow_le_sum_card_exit_pow {S : Finset (ι → ℤ)} (hS : S.Nonempty) :
    (2 * Fintype.card ι) ^ Fintype.card ι * #S ^ (Fintype.card ι - 1) ≤
      (∑ j, (#{x ∈ S | x + Pi.single j 1 ∉ S} + #{x ∈ S | x - Pi.single j 1 ∉ S})) ^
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
  have hsum : 2 * ∑ j, a j ≤
      ∑ j, (#{x ∈ S | x + Pi.single j 1 ∉ S} + #{x ∈ S | x - Pi.single j 1 ∉ S}) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have h1 := card_image_restrict_le_card_exit S j 1
    have h2 := card_image_restrict_le_card_exit S j (-1)
    simp only [Units.val_one, Units.val_neg, Pi.single_neg, ← sub_eq_add_neg] at h1 h2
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
