/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Defs

/-!
# Products with one exceptional factor
-/

@[expose] public section

/-- If the total degree is at most twice a threshold plus one, at most one factor
can exceed the threshold. A single weight `w ≤ 1` suffices to bound the whole product (no sign
condition on `w` is needed: when another factor is present, `0 ≤ f j ≤ K` forces `K ≥ 0`). -/
theorem Finset.mul_prod_le_pow_card_of_sum_le_two_mul_add_one {I A : Type*}
    [CommMonoidWithZero A] [Preorder A] [ZeroLEOneClass A] [PosMulMono A]
    (s : Finset I) (n : ℕ) {d : I → ℕ} {f : I → A} {w K : A}
    (hw : w ≤ 1)
    (hdegree : ∑ i ∈ s, d i ≤ 2 * n + 1)
    (hf : ∀ i ∈ s, 0 ≤ f i)
    (hsmall : ∀ i ∈ s, d i ≤ n → f i ≤ K)
    (hlarge : ∀ i ∈ s, n < d i → w * f i ≤ K) :
    w * ∏ i ∈ s, f i ≤ K ^ s.card := by
  classical
  have : MulPosMono A := posMulMono_iff_mulPosMono.mp inferInstance
  by_cases h : ∃ i ∈ s, n < d i
  · obtain ⟨i, hi, hni⟩ := h
    have hs (j : I) (hj : j ∈ s.erase i) : d j ≤ n := by
      have := Finset.add_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi
        (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      omega
    rw [← Finset.prod_erase_mul s f hi]
    rcases (s.erase i).eq_empty_or_nonempty with he | ⟨j₀, hj₀⟩
    · rw [he, Finset.prod_empty, one_mul, ← Finset.card_erase_add_one hi, he, Finset.card_empty,
        zero_add, pow_one]
      exact hlarge i hi hni
    have hj₀s := Finset.mem_of_mem_erase hj₀
    have hK : 0 ≤ K := (hf j₀ hj₀s).trans (hsmall j₀ hj₀s (hs j₀ hj₀))
    calc
      w * ((∏ j ∈ s.erase i, f j) * f i) = (w * f i) * ∏ j ∈ s.erase i, f j := by ac_rfl
      _ ≤ K * ∏ j ∈ s.erase i, K :=
        mul_le_mul (hlarge i hi hni)
          (Finset.prod_le_prod₀ (fun j hj => hf j (Finset.mem_of_mem_erase hj))
            (fun j hj => hsmall j (Finset.mem_of_mem_erase hj) (hs j hj)))
          (Finset.prod_nonneg fun j hj => hf j (Finset.mem_of_mem_erase hj)) hK
      _ = _ := by rw [Finset.prod_const, ← pow_succ', Finset.card_erase_add_one hi]
  · calc
      w * ∏ i ∈ s, f i ≤ ∏ i ∈ s, f i :=
        mul_le_of_le_one_left (Finset.prod_nonneg hf) hw
      _ ≤ ∏ _ ∈ s, K := Finset.prod_le_prod₀ hf fun i hi =>
        hsmall i hi (le_of_not_gt fun hni => h ⟨i, hi, hni⟩)
      _ = _ := Finset.prod_const K
