/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Perturbation of a finite product of bounded reals

`Finset.abs_prod_sub_prod_le_pow_mul_sum`: if `|a i|, |b i| ≤ D`, then
`|∏ a - ∏ b| ≤ D ^ (|s| - 1) ∑ |a i - b i|` (telescoping, by induction on `s`).
-/

@[expose] public section

open Finset

namespace Finset

variable {ι : Type*}

/-- **Perturbation of a finite product of bounded reals.** If `|a i|, |b i| ≤ D` then
`|∏ a - ∏ b| ≤ D ^ (|s| - 1) ∑ |a i - b i|`. -/
theorem abs_prod_sub_prod_le_pow_mul_sum {s : Finset ι} {a b : ι → ℝ} {D : ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ D) (hb : ∀ i ∈ s, |b i| ≤ D) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ D ^ (s.card - 1) * ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hD : 0 ≤ D := (abs_nonneg _).trans (ha j (mem_insert_self _ _))
    have ih := ih (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    rw [prod_insert hj, prod_insert hj, sum_insert hj, card_insert_of_notMem hj]
    have hPa : |∏ i ∈ s, a i| ≤ D ^ s.card := by
      rw [abs_prod, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => ha i (mem_insert_of_mem hi))
    have hPb : |∏ i ∈ s, b i| ≤ D ^ s.card := by
      rw [abs_prod, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => hb i (mem_insert_of_mem hi))
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |a j - b j| * |∏ i ∈ s, a i| ≤ |a j - b j| * D ^ s.card :=
      mul_le_mul_of_nonneg_left hPa (abs_nonneg _)
    have h2 : |b j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤
        D * (D ^ (s.card - 1) * ∑ i ∈ s, |a i - b i|) :=
      mul_le_mul (hb j (mem_insert_self _ _)) ih (abs_nonneg _) hD
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hc : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (card_pos.2 hne)
      have hp : D * D ^ (s.card - 1) = D ^ s.card := by rw [← pow_succ', hc]
      have hc' : s.card + 1 - 1 = s.card := by omega
      rw [hc']
      calc _ ≤ |a j - b j| * D ^ s.card + D * (D ^ (s.card - 1) * ∑ i ∈ s, |a i - b i|) :=
            add_le_add h1 h2
        _ = D ^ s.card * (|a j - b j| + ∑ i ∈ s, |a i - b i|) := by rw [← mul_assoc, hp]; ring

end Finset
