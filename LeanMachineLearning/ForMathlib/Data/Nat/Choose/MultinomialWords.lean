/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Multinomial coefficients count functions with prescribed fiber sizes

The functions `κ → β` whose fiber over `b` has `n b` elements, `∑ b, n b = |κ|`, are counted by the
multinomial coefficient `Nat.multinomial univ n`: the permutations of `κ` act transitively on them,
with stabilizers of order `∏ b, (n b)!`.

## Main results

* `Finset.card_filter_perm_comp_eq`: the permutations carrying one function to another;
* `Finset.card_filter_perm_mem_iff_mul_choose`: the permutations carrying one set onto another;
* `Finset.card_filter_card_fiber_eq_multinomial`: the count of functions with given fiber sizes;
* `Nat.multinomial_eq_card_words`: the same for words, counting letter multiplicities.
-/

@[expose] public section

open scoped Nat

namespace Finset

variable {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

/-- **The permutations carrying `y₀` to a function with the same fiber sizes** number
`∏ b, (size of the fiber of b)!`. -/
theorem card_filter_perm_comp_eq (y₀ y : κ → β) (h : ∀ b, #{c | y c = b} = #{c | y₀ c = b}) :
    #{g : Equiv.Perm κ | y₀ ∘ g = y} = ∏ b, (#{c | y₀ c = b})! := by
  have e (b : β) : {c // y c = b} ≃ {c // y₀ c = b} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  set g₀ : Equiv.Perm κ := Equiv.ofFiberEquiv e with hg₀
  have hg : y₀ ∘ g₀ = y := funext fun c => Equiv.ofFiberEquiv_map e c
  have hg' : y ∘ g₀.symm = y₀ := by
    rw [← hg, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hstab : #{g : Equiv.Perm κ | y₀ ∘ g = y} = #{g : Equiv.Perm κ | y₀ ∘ g = y₀} := by
    refine card_nbij' (fun g => g₀.symm.trans g) (fun g => g₀.trans g) (fun g hg₁ => ?_)
      (fun g hg₁ => ?_) (fun g _ => ?_) fun g _ => ?_
    · rw [mem_coe, mem_filter] at hg₁ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [Equiv.coe_trans, ← Function.comp_assoc, hg₁.2, hg']
    · rw [mem_coe, mem_filter] at hg₁ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [Equiv.coe_trans, ← Function.comp_assoc, hg₁.2, hg]
    · ext c
      simp
    · ext c
      simp
  rw [hstab, ← Fintype.card_subtype, DomMulAct.stabilizer_card]
  exact prod_congr rfl fun b _ => by rw [Fintype.card_subtype]

/-- **The permutations carrying `B` onto `A`**: if `#B = #A`, a fraction `1 / C(|κ|, #A)` of the
permutations `g` of `κ` satisfy `g c ∈ A ↔ c ∈ B` for all `c`. -/
theorem card_filter_perm_mem_iff_mul_choose {A B : Finset κ} (h : #B = #A) :
    #{g : Equiv.Perm κ | ∀ c, g c ∈ A ↔ c ∈ B} * (Fintype.card κ).choose #A =
      (Fintype.card κ)! := by
  set y₀ : κ → Bool := fun c => decide (c ∈ A) with hy₀
  set y : κ → Bool := fun c => decide (c ∈ B) with hy
  have hfib (C : Finset κ) (hC : #C = #A) (b : Bool) :
      #{c | decide (c ∈ C) = b} = if b then #A else Fintype.card κ - #A := by
    cases b
    · simp only [decide_eq_false_iff_not, filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff,
        card_compl, hC, Bool.false_eq_true, ite_false]
    · simp only [decide_eq_true_eq, filter_univ_mem, hC, ite_true]
  have hset : ({g : Equiv.Perm κ | ∀ c, g c ∈ A ↔ c ∈ B} : Finset (Equiv.Perm κ)) =
      ({g | y₀ ∘ g = y} : Finset (Equiv.Perm κ)) :=
    filter_congr fun g _ => by simp [funext_iff, hy₀, hy]
  rw [hset, card_filter_perm_comp_eq y₀ y fun b => by rw [hy₀, hy, hfib B h, hfib A rfl],
    Fintype.prod_bool]
  simp only [hy₀, hfib A rfl, ite_true, Bool.false_eq_true, ite_false]
  rw [mul_comm, ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial (card_le_univ A)

/-- **The functions with fiber sizes `n b`**, where `∑ b, n b = |κ|`, are counted by the
multinomial coefficient. -/
theorem card_filter_card_fiber_eq_multinomial {n : β → ℕ} (hn : ∑ b, n b = Fintype.card κ) :
    #{y : κ → β | ∀ b, #{c | y c = b} = n b} = Nat.multinomial univ n := by
  have e : κ ≃ Σ b, Fin (n b) := Fintype.equivOfCardEq (by simp [hn])
  set y₀ : κ → β := fun c => (e c).1 with hy₀
  have hfib (b : β) : #{c | y₀ c = b} = n b := by
    rw [← Fintype.card_subtype]
    refine (Fintype.card_congr ((e.subtypeEquiv (q := fun p => p.1 = b) fun c => Iff.rfl).trans
      (Equiv.sigmaSubtype b))).trans (Fintype.card_fin _)
  have hcomp (g : Equiv.Perm κ) (b : β) : #{c | y₀ (g c) = b} = n b := by
    rw [← hfib b]
    refine card_equiv g fun c => ?_
    simp
  have hsum : Fintype.card (Equiv.Perm κ) =
      ∑ y ∈ {y : κ → β | ∀ b, #{c | y c = b} = n b}, #{g : Equiv.Perm κ | y₀ ∘ g = y} :=
    card_eq_sum_card_fiberwise fun g _ => mem_filter.2 ⟨mem_univ _, hcomp g⟩
  have hfiber : ∀ y ∈ ({y : κ → β | ∀ b, #{c | y c = b} = n b} : Finset (κ → β)),
      #{g : Equiv.Perm κ | y₀ ∘ g = y} = ∏ b, (n b)! := fun y hy => by
    rw [card_filter_perm_comp_eq y₀ y fun b => ((mem_filter.1 hy).2 b).trans (hfib b).symm]
    simp only [hfib]
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, Fintype.card_perm, ← hn,
    ← Nat.multinomial_spec, mul_comm] at hsum
  exact (Nat.eq_of_mul_eq_mul_right (prod_pos fun b _ => Nat.factorial_pos _) hsum).symm

end Finset

/-- The number of finite words with prescribed letter multiplicities is the corresponding
multinomial coefficient. -/
theorem Nat.multinomial_eq_card_words {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    Nat.multinomial Finset.univ m =
      Fintype.card {x : Fin (∑ i, m i) → ι // ∀ i, (List.ofFn x).count i = m i} := by
  rw [Fintype.card_subtype,
    ← Finset.card_filter_card_fiber_eq_multinomial (κ := Fin (∑ i, m i)) (n := m) (by simp)]
  congr 1
  ext x
  simp [List.count_ofFn]

/-- If prescribed multiplicities have total zero, there is exactly one word with those
multiplicities. This is the base case for the finite categorical count law. -/
theorem Nat.multinomial_eq_card_words_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (hm : ∑ i, m i = 0) :
    Nat.multinomial Finset.univ m =
      Fintype.card {x : Fin 0 → ι // ∀ i, (List.ofFn x).count i = m i} := by
  have h := Nat.multinomial_eq_card_words m
  rwa [hm] at h

/-- The count of a letter in `List.ofFn x` is the number of positions carrying it, written as a
sum of indicators (Mathlib's `List.count_ofFn` gives it as a cardinality). -/
theorem List.count_ofFn_eq_sum {ι : Type*} [DecidableEq ι] (n : ℕ) (x : Fin n → ι) (i : ι) :
    (List.ofFn x).count i = ∑ j, if x j = i then 1 else 0 := by
  rw [List.count_ofFn, Finset.card_filter]
