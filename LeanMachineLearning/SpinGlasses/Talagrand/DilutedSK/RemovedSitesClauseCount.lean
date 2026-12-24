/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Nat.ChooseDifference
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The clauses meeting the removed sites in exactly one site

In the per-clause representation of the diluted model, the clauses meeting the set `A` of removed
sites in exactly one given site `ℓ` are `{ℓ} ∪ J`, `J` a `q`-set of the other `N - |A|` sites, so
there are `C(N - |A|, q)` of them and the terms at `ℓ` form a Poisson count of rate
`γ' = lam C(N - |A|, q)`, which is within `2 |A| q γ / N` of the rate `γ = lam C(N - 1, q)` of one
site (Talagrand's (6.74)-(6.76)).

## Main declarations

* `SpinGlasses.card_filter_inter_eq_singleton`: the number of these clauses.
* `SpinGlasses.mul_choose_pred_sub_choose_le`: `N (C(N - 1, q) - C(N - k, q)) ≤ 2 k q C(N - 1, q)`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.74)-(6.76), Exercise 6.2.3.
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- A set of sites that meets `A` in `ℓ` alone consists of `ℓ` and its sites outside `A`. -/
private theorem insert_map_subtype_eq_of_inter_eq {A I : Finset ι} {ℓ : ι} (h : I ∩ A = {ℓ}) :
    insert ℓ ((I.subtype (· ∉ A)).map (Function.Embedding.subtype _)) = I := by
  ext x
  have hx : x ∈ I ∧ x ∈ A ↔ x = ℓ := by rw [← Finset.mem_inter, h, Finset.mem_singleton]
  by_cases hxA : x ∈ A <;> simp [hxA] at hx ⊢ <;> grind

omit [Fintype ι] in
/-- Adding a site `ℓ ∈ A` to a set `J` of sites outside `A` gives a set that meets `A` in `ℓ`
alone, and whose part outside `A` is `J`. -/
private theorem insert_map_subtype_inter {A : Finset ι} {ℓ : ι} (hℓ : ℓ ∈ A)
    (J : Finset {j // j ∉ A}) :
    insert ℓ (J.map (Function.Embedding.subtype _)) ∩ A = {ℓ} ∧
      (insert ℓ (J.map (Function.Embedding.subtype _))).subtype (· ∉ A) = J := by
  constructor
  · ext x
    simp
    grind
  · ext ⟨x, hx⟩
    simp
    grind

/-- **The clauses meeting `A` in exactly one site `ℓ`.** There are `C(N - |A|, q)` of them, one
for each `q`-set of sites outside `A`. -/
theorem card_filter_inter_eq_singleton (q : ℕ) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A) :
    (univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
      I.val.val ∩ A = {ℓ}).card = (Fintype.card {j // j ∉ A}).choose q := by
  have hcard (J : Finset {j // j ∉ A}) :
      (insert ℓ (J.map (Function.Embedding.subtype _))).card = J.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hℓ]), Finset.card_map]
  rw [← Finset.card_univ (α := {j // j ∉ A}), ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun I _ => I.val.val.subtype (· ∉ A))
    (fun J hJ => ⟨⟨insert ℓ (J.map (Function.Embedding.subtype _)),
      by rw [hcard, (Finset.mem_powersetCard.1 hJ).2]⟩,
      Finset.not_disjoint_iff.2 ⟨ℓ, Finset.mem_insert_self ℓ _, hℓ⟩⟩)
    (fun I hI => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩)
    (fun J _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (insert_map_subtype_inter hℓ J).1⟩)
    (fun I hI => Subtype.ext (Subtype.ext
      (insert_map_subtype_eq_of_inter_eq (Finset.mem_filter.1 hI).2)))
    (fun J _ => (insert_map_subtype_inter hℓ J).2)
  have h := hcard (I.val.val.subtype (· ∉ A))
  rw [insert_map_subtype_eq_of_inter_eq (Finset.mem_filter.1 hI).2, I.val.property] at h
  exact (Nat.succ.inj h).symm

/-- **(6.75) for the rate of the clauses meeting a removed site in exactly one site.** Removing
`k ≥ 1` of `N ≥ 2` sites lowers `C(N - 1, q)` to `C(N - k, q)`, and
`N (C(N - 1, q) - C(N - k, q)) ≤ 2 k q C(N - 1, q)`. -/
theorem mul_choose_pred_sub_choose_le {N q k : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    (N : ℝ) * (((N - 1).choose q : ℝ) - ((N - k).choose q : ℝ)) ≤
      2 * k * q * ((N - 1).choose q : ℝ) := by
  rcases q with _ | q
  · simp
  have h := Nat.mul_sub_le_mul_mul_of_choose (p := q + 2) (k := k - 1) zero_le_one (by omega) hN
  simp only [show N - (k - 1) - 1 = N - k by omega, show q + 2 - 1 = q + 1 by omega, one_mul,
    Nat.cast_sub hk] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkq : (0 : ℝ) ≤ k * q := by positivity
  push_cast
  linarith

end SpinGlasses
