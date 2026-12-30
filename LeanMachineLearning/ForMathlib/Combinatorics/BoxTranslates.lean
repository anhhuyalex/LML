/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# The translates of a finite set inside a box

A nonempty finite set `s ⊆ ℤ ^ ι` has `∏ i, (n i - w i)⁺` translates inside the box with sides
`n i`, where `w i` is its width in the direction `i`. Hence the alternating difference of this count
over the boxes with sides `n i` or `n i - 1` is one as soon as every `w i < n i`: the difference
counts each translation class once. This turns the logarithms of the partition functions of boxes
into the free energy per site.

## Main results

* `Finset.image_add_subset_box_iff`: the translations which keep `s` in the box form a box.
* `Finset.sum_neg_one_pow_card_mul_card_translates`: the alternating difference is one.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, the placement count in the proof of Lemma A.2,
  there for `ℤ ^ 3`.
-/

public section

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset (ι → ℤ)}

/-- The translation by `v` keeps `s` inside the box with sides `n i` exactly when `v` lies in a
box whose sides are shorter by the widths of `s`. -/
theorem image_add_subset_box_iff (hs : s.Nonempty) (n : ι → ℤ) (v : ι → ℤ) :
    s.image (v + ·) ⊆ Fintype.piFinset (fun i ↦ Ico 0 (n i)) ↔
      v ∈ Fintype.piFinset fun i ↦
        Ico (-s.inf' hs fun x ↦ x i) (n i - s.sup' hs fun x ↦ x i) := by
  simp only [image_subset_iff, Fintype.mem_piFinset, mem_Ico, Pi.add_apply]
  refine ⟨fun h i ↦ ⟨?_, ?_⟩, fun h x hx i ↦ ?_⟩
  · have : -v i ≤ s.inf' hs fun x ↦ x i := le_inf' _ _ fun x hx ↦ by
      have := (h x hx i).1
      omega
    omega
  · have : s.sup' hs (fun x ↦ x i) < n i - v i := (sup'_lt_iff _).2 fun x hx ↦ by
      have := (h x hx i).2
      omega
    omega
  · have h1 : s.inf' hs (fun x ↦ x i) ≤ x i := inf'_le _ hx
    have h2 : x i ≤ s.sup' hs fun x ↦ x i := le_sup' (fun x ↦ x i) hx
    have := h i
    omega

/-- **The alternating difference of the number of translates is one.** Shrink the sides of the box
in a set `T` of directions by one and count the translations keeping `s` inside; the signed sum
over `T` is `1` if `s` is narrower than the box in every direction. -/
theorem sum_neg_one_pow_card_mul_card_translates (hs : s.Nonempty) (n : ι → ℤ)
    (hn : ∀ i, (s.sup' hs fun x ↦ x i) - (s.inf' hs fun x ↦ x i) < n i) :
    ∑ T : Finset ι, (-1 : ℤ) ^ #T * #(Fintype.piFinset fun i ↦
      Ico (-s.inf' hs fun x ↦ x i)
        (n i - (if i ∈ T then 1 else 0) - s.sup' hs fun x ↦ x i)) = 1 := by
  set w : ι → ℤ := fun i ↦ (s.sup' hs fun x ↦ x i) - s.inf' hs fun x ↦ x i with hw
  have hcard (m : ι → ℤ) (hm : ∀ i, w i ≤ m i) :
      (#(Fintype.piFinset fun i ↦ Ico (-s.inf' hs fun x ↦ x i)
        (m i - s.sup' hs fun x ↦ x i)) : ℤ) = ∏ i, (m i - w i) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    have := hm i
    rw [Int.card_Ico, Int.toNat_of_nonneg (by simp only [hw] at this; omega)]
    simp only [hw]
    omega
  have hterm (T : Finset ι) : (-1 : ℤ) ^ #T * #(Fintype.piFinset fun i ↦
      Ico (-s.inf' hs fun x ↦ x i)
        (n i - (if i ∈ T then 1 else 0) - s.sup' hs fun x ↦ x i)) =
      (-1) ^ #T * ((∏ i ∈ univ \ T, (n i - w i)) * ∏ i ∈ T, (n i - w i - 1)) := by
    rw [hcard _ fun i ↦ by have := hn i; simp only [hw]; split_ifs <;> omega,
      ← prod_sdiff (subset_univ T)]
    congr 2 <;> refine prod_congr rfl fun i hi ↦ ?_
    · simp [(mem_sdiff.1 hi).2]
    · simp only [hi, ite_true]
      ring
  simp only [hterm]
  have h := prod_add (fun _ : ι ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ)) univ
  calc ∑ T : Finset ι, (-1) ^ #T * ((∏ i ∈ univ \ T, (n i - w i)) * ∏ i ∈ T, (n i - w i - 1))
      = ∑ T ∈ univ.powerset, (∏ i ∈ T, -(n i - w i - 1)) * ∏ i ∈ univ \ T, (n i - w i) := by
        rw [powerset_univ]
        refine sum_congr rfl fun T _ ↦ ?_
        rw [prod_neg]
        ring
    _ = ∏ i, (-(n i - w i - 1) + (n i - w i)) := (prod_add _ _ _).symm
    _ = 1 := prod_eq_one fun i _ ↦ by ring

end Finset
