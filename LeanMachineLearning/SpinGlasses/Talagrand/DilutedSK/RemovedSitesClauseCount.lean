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
import LeanMachineLearning.ForMathlib.Data.Finset.PowersetCardInter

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

/-- **The clauses meeting `A` in exactly one site `ℓ`.** There are `C(N - |A|, q)` of them, one
for each `q`-set of sites outside `A`. -/
theorem card_filter_inter_eq_singleton (q : ℕ) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A) :
    (univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
      I.val.val ∩ A = {ℓ}).card = (Fintype.card {j // j ∉ A}).choose q := by
  have h := card_filter_powersetCard_inter_eq (s := univ) (t := A) (a := {ℓ}) (n := q + 1)
    (by simpa using hℓ) (by simp)
  rw [card_singleton, Nat.add_sub_cancel, ← compl_eq_univ_sdiff, card_compl] at h
  rw [Fintype.card_subtype_compl, Fintype.card_coe, ← h]
  refine card_nbij (fun I => I.val.val) (fun I hI => ?_)
    (fun I _ J _ hIJ => Subtype.ext (Subtype.ext hIJ)) fun u hu => ?_
  · simpa [I.val.property] using hI
  · obtain ⟨hu, huA⟩ := mem_filter.1 hu
    exact ⟨⟨⟨u, (mem_powersetCard.1 hu).2⟩, not_disjoint_iff.2
      ⟨ℓ, mem_inter.1 (huA ▸ mem_singleton_self ℓ)⟩⟩, by simpa using huA, rfl⟩

/-- **(6.75) for the rate of the clauses meeting a removed site in exactly one site.** Removing
`k ≥ 1` of `N` sites lowers `C(N - 1, q)` to `C(N - k, q)`, and
`N (C(N - 1, q) - C(N - k, q)) ≤ 2 k q C(N - 1, q)`. -/
theorem mul_choose_pred_sub_choose_le {N q k : ℕ} (hk : 1 ≤ k) :
    (N : ℝ) * (((N - 1).choose q : ℝ) - ((N - k).choose q : ℝ)) ≤
      2 * k * q * ((N - 1).choose q : ℝ) := by
  rcases q with _ | q
  · simp
  have h := Nat.mul_sub_le_mul_mul_of_choose (N := N) (p := q + 2) (k := k - 1) (zero_le_one' ℝ)
  simp only [show N - (k - 1) - 1 = N - k by omega, show q + 2 - 1 = q + 1 by omega, one_mul,
    Nat.cast_sub hk] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkq : (0 : ℝ) ≤ k * q := by positivity
  push_cast
  linarith

end SpinGlasses
