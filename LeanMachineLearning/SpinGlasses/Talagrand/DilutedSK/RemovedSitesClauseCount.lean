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

/-- **The clauses meeting `A` in exactly one site `ℓ`.** There are `C(N - |A|, q)` of them, one
for each `q`-set of sites outside `A`. -/
theorem card_filter_inter_eq_singleton (q : ℕ) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A) :
    (univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
      I.val.val ∩ A = {ℓ}).card = (Fintype.card {j // j ∉ A}).choose q := by
  rw [← Finset.card_univ (α := {j // j ∉ A}), ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun I _ => I.val.val.subtype (· ∉ A))
    (fun J hJ => ⟨⟨insert ℓ (J.map (Function.Embedding.subtype _)), ?_⟩, ?_⟩) ?_ ?_ ?_ ?_
  · rw [Finset.mem_powersetCard] at hJ
    rw [Finset.card_insert_of_notMem, Finset.card_map, hJ.2]
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_map.1 h
    have hxℓ : x.val = ℓ := hx
    exact x.property (hxℓ ▸ hℓ)
  · intro h
    exact Finset.disjoint_left.1 h (Finset.mem_insert_self ℓ _) hℓ
  · intro I hI
    have hI' : I.val.val ∩ A = {ℓ} := (Finset.mem_filter.1 hI).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_subtype]
    have h1 := Finset.card_filter_add_card_filter_not (s := I.val.val) (fun x => x ∉ A)
    have h2 : (I.val.val.filter fun x => ¬ x ∉ A) = I.val.val ∩ A := by
      ext x; simp [Finset.mem_inter, and_comm]
    rw [h2, hI', Finset.card_singleton, I.val.property] at h1
    omega
  · intro J hJ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx | ⟨y, _, rfl⟩, hxA⟩
      · exact hx
      · exact (y.property hxA).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hℓ⟩
  · intro I hI
    have hI' : I.val.val ∩ A = {ℓ} := (Finset.mem_filter.1 hI).2
    have hℓI : ℓ ∈ I.val.val := (Finset.mem_inter.1 (hI' ▸ Finset.mem_singleton_self ℓ)).1
    refine Subtype.ext (Subtype.ext ?_)
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype,
      Function.Embedding.coe_subtype]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact hℓI
      · exact hy
    · intro hx
      by_cases hxA : x ∈ A
      · left
        have : x ∈ I.val.val ∩ A := Finset.mem_inter.2 ⟨hx, hxA⟩
        rw [hI'] at this
        exact Finset.mem_singleton.1 this
      · exact Or.inr ⟨⟨x, hxA⟩, hx, rfl⟩
  · intro J hJ
    ext y
    simp only [Finset.mem_subtype, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro (h | ⟨z, hz, hzy⟩)
      · exact (y.property (h ▸ hℓ)).elim
      · have : z = y := Subtype.ext hzy
        exact this ▸ hz
    · intro hy
      exact Or.inr ⟨y, hy, rfl⟩

/-- **(6.75) for the rate of the clauses meeting a removed site in exactly one site.** Removing
`k ≥ 1` of `N ≥ 2` sites lowers `C(N - 1, q)` to `C(N - k, q)`, and
`N (C(N - 1, q) - C(N - k, q)) ≤ 2 k q C(N - 1, q)`. -/
theorem mul_choose_pred_sub_choose_le {N q k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (hN : 2 ≤ N) :
    (N : ℝ) * (((N - 1).choose q : ℝ) - ((N - k).choose q : ℝ)) ≤
      2 * k * q * ((N - 1).choose q : ℝ) := by
  rcases q with _ | q
  · simp
  have h1 := Nat.choose_le_choose_sub_add_mul_choose (N - 1) (q + 1) (k - 1)
  have hsub : N - 1 - (k - 1) = N - k := by omega
  rw [hsub] at h1
  have h1' : ((N - 1).choose (q + 1) : ℝ) ≤ ((N - k).choose (q + 1) : ℝ) +
      ((k - 1 : ℕ) : ℝ) * ((N - 1 - 1).choose q : ℝ) := by exact_mod_cast h1
  have hid := Nat.add_one_mul_choose_eq (N - 1 - 1) q
  have e1 : N - 1 - 1 + 1 = N - 1 := by omega
  rw [e1] at hid
  have hid' : ((N - 1 : ℕ) : ℝ) * ((N - 1 - 1).choose q : ℝ) =
      ((N - 1).choose (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hid
  have hmono : ((N - k).choose (q + 1) : ℝ) ≤ ((N - 1).choose (q + 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose _ (by omega)
  have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
  have hq1 : ((q + 1 : ℕ) : ℝ) = q + 1 := by push_cast; rfl
  rw [hN1, hq1] at hid'
  rw [hk1] at h1'
  have hN1' : (0 : ℝ) ≤ N - 1 := by rw [← hN1]; exact Nat.cast_nonneg _
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hC0 : (0 : ℝ) ≤ ((N - 1).choose (q + 1) : ℝ) := Nat.cast_nonneg _
  have key : ((N : ℝ) - 1) * (((N - 1).choose (q + 1) : ℝ) - ((N - k).choose (q + 1) : ℝ)) ≤
      (k - 1) * (q + 1) * ((N - 1).choose (q + 1) : ℝ) := by
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h1') hN1'
    nlinarith
  have hd : 0 ≤ ((N - 1).choose (q + 1) : ℝ) - ((N - k).choose (q + 1) : ℝ) := by linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  push_cast
  have hk0 : (0 : ℝ) ≤ k := by linarith
  nlinarith [mul_nonneg hd (by linarith : (0 : ℝ) ≤ N - 2), mul_nonneg hC0 hq0,
    mul_nonneg hC0 hk0]

end SpinGlasses
