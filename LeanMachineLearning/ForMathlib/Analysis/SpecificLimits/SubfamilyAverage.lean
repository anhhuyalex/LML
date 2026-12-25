/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Averages over subfamilies of positive density

A nonnegative quantity whose average over a finite set tends to `0` also has a vanishing average
over every family of subsets of density bounded below. This is how a statement with high
probability survives conditioning on an event whose probability stays away from `0`.
-/

public section

open Finset Filter Topology

/-- If every `g x` is at most `a K` in absolute value, the average of `g / a` over a finite set is
at most `K`. -/
theorem Finset.abs_sum_div_card_mul_le {α : Type*} {s : Finset α} {g : α → ℝ} {a K : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (h : ∀ x ∈ s, |g x| ≤ a * K) :
    |(∑ x ∈ s, g x) / (#s * a)| ≤ K := by
  have hsa : 0 ≤ (#s : ℝ) * a := by positivity
  rw [abs_div, abs_of_nonneg hsa]
  refine div_le_of_le_mul₀ hsa hK ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ _ h).trans_eq ?_))
  rw [nsmul_eq_mul]
  ring

/-- **A vanishing average survives conditioning on an event of positive probability**: let `h ≥ 0`
on finite types `α i` and let the sets `s i` have at least the proportion `c > 0` of the elements.
If `∑_{α i} h / (|α i| a i) → 0`, then `∑_{s i} h / (|s i| a i) → 0`. -/
theorem tendsto_sum_div_card_mul_of_mul_card_le {I : Type*} {l : Filter I} {α : I → Type*}
    [∀ i, Fintype (α i)] {h : ∀ i, α i → ℝ} (h0 : ∀ i x, 0 ≤ h i x) {a : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) {s : ∀ i, Finset (α i)} {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ i in l, c * Fintype.card (α i) ≤ #(s i))
    (hlim : Tendsto (fun i => (∑ x, h i x) / (Fintype.card (α i) * a i)) l (𝓝 0)) :
    Tendsto (fun i => (∑ x ∈ s i, h i x) / (#(s i) * a i)) l (𝓝 0) := by
  have h' := hlim.const_mul c⁻¹
  rw [mul_zero] at h'
  refine squeeze_zero' (.of_forall fun i => div_nonneg (sum_nonneg fun x _ => h0 i x)
    (mul_nonneg (Nat.cast_nonneg _) (ha i))) ?_ h'
  filter_upwards [hs] with i hi
  have hsum : ∑ x ∈ s i, h i x ≤ ∑ x, h i x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => h0 i x
  have hS : 0 ≤ ∑ x, h i x := sum_nonneg fun x _ => h0 i x
  rcases (ha i).eq_or_lt with ha0 | ha0
  · simp [← ha0]
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (α i))).eq_or_lt with hN | hN
  · have : IsEmpty (α i) := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hN.symm)
    simp [Finset.eq_empty_of_isEmpty (s i)]
  rw [inv_mul_eq_div, div_div]
  refine div_le_div₀ hS hsum (mul_pos (mul_pos hN ha0) hc) ?_
  calc (Fintype.card (α i) : ℝ) * a i * c = c * Fintype.card (α i) * a i := by ring
    _ ≤ #(s i) * a i := mul_le_mul_of_nonneg_right hi ha0.le
