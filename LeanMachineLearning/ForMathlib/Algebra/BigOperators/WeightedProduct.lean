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
can exceed the threshold. A single weight suffices to bound the whole product. -/
theorem Finset.mul_prod_le_pow_card_of_sum_le_two_mul_add_one {I A : Type*}
    [CommMonoidWithZero A] [Preorder A] [ZeroLEOneClass A] [PosMulMono A]
    (s : Finset I) (n : ℕ) {d : I → ℕ} {f : I → A} {w K : A}
    (hw : w ∈ Set.Icc (0 : A) 1)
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
      have hpair : d i + d j ≤ ∑ l ∈ s, d l := by
        rw [← Finset.sum_erase_add s d hi]
        have hsingle : d j ≤ ∑ l ∈ s.erase i, d l :=
          Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hj
        omega
      omega
    rw [← Finset.prod_erase_mul s f hi]
    have hK : 0 ≤ K := (mul_nonneg hw.1 (hf i hi)).trans (hlarge i hi hni)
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
        mul_le_of_le_one_left (Finset.prod_nonneg hf) hw.2
      _ ≤ ∏ _ ∈ s, K := Finset.prod_le_prod₀ hf fun i hi =>
        hsmall i hi (le_of_not_gt fun hni => h ⟨i, hi, hni⟩)
      _ = _ := Finset.prod_const K
