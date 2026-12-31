/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Order.Sym2

/-!
# The high-temperature expansion of an Ising model in a uniform field

Expanding every bond weight as `exp (J σ σ) = cosh J (1 + σ σ tanh J)` writes the partition
function of a finite graph as a sum over sets of bonds `A`, each weighted by `tanh J` over its
bonds and by `tanh (h x)` over the sites `x` where `A` has odd degree. Their number is even and at
most `2 |A|`.

## Main results

* `Ising.sum_exp_eq_high_temperature`: the expansion.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, section 3.7.3.
-/

public section

open Finset Real

namespace Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A product of bond characters is the character of an even set of at most twice as many
sites. -/
private lemma exists_boundary [Finite V] (A : Finset (Sym2 V)) :
    ∃ B : Finset V, Even #B ∧ #B ≤ 2 * #A ∧ ∀ s : V → ℤˣ,
      ∏ e ∈ A, (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e).mul = ∏ x ∈ B, ((s x : ℤ) : ℝ) := by
  classical
  cases nonempty_fintype V
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, fun s ↦ by simp⟩
  | insert e A he ih =>
    obtain ⟨B, hB, hle, h⟩ := ih
    induction e using Sym2.ind with
    | _ u v =>
    have hsq (s : V → ℤˣ) (x : V) : ((s x : ℤ) : ℝ) * ((s x : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (s x) with hx | hx <;> simp [hx]
    rw [card_insert_of_notMem he]
    rcases eq_or_ne u v with rfl | huv
    · refine ⟨B, hB, by lia, fun s ↦ ?_⟩
      rw [prod_insert he, h s, Sym2.map_mk, Sym2.mul_mk, hsq, one_mul]
    refine ⟨symmDiff B {u, v}, ?_, ?_, fun s ↦ ?_⟩
    · have h1 : #(symmDiff B {u, v}) + 2 * #(B ∩ {u, v}) = #B + #({u, v} : Finset V) := by
        have h2 := card_union_add_card_inter B {u, v}
        have h3 : #(symmDiff B {u, v}) + #(B ∩ {u, v}) = #(B ∪ {u, v}) := by
          rw [← card_union_of_disjoint (disjoint_symmDiff_inf B {u, v})]
          exact congrArg card (symmDiff_sup_inf B {u, v})
        lia
      rw [card_pair huv] at h1
      rw [Nat.even_iff] at hB ⊢
      lia
    · have h1 := card_le_card (symmDiff_le_sup (a := B) (b := {u, v}))
      have h2 := card_union_le B {u, v}
      rw [card_pair huv] at h2
      lia
    · rw [prod_insert he, h s, Sym2.map_mk, Sym2.mul_mk]
      have hpair : ((s u : ℤ) : ℝ) * ((s v : ℤ) : ℝ) =
          ∏ x ∈ ({u, v} : Finset V), ((s x : ℤ) : ℝ) :=
        (prod_pair (f := fun x ↦ ((s x : ℤ) : ℝ)) huv).symm
      have hind (S : Finset V) : ∏ x ∈ S, ((s x : ℤ) : ℝ) =
          ∏ x, if x ∈ S then ((s x : ℤ) : ℝ) else 1 := (Fintype.prod_ite_mem S _).symm
      rw [hpair, hind, hind, hind, ← prod_mul_distrib]
      refine prod_congr rfl fun x _ ↦ ?_
      by_cases h1 : x ∈ ({u, v} : Finset V) <;> by_cases h2 : x ∈ B <;>
        simp only [mem_symmDiff, h1, h2, not_true, not_false_iff, and_true, and_false, or_self,
          or_true, or_false, ite_true, ite_false, one_mul, mul_one, hsq]

/-- **The high-temperature expansion** in arbitrary fields `h x`. The sets `B A` of sites of odd
degree depend on the graph only. -/
theorem exists_sum_exp_eq_high_temperature (E : Finset (Sym2 V)) :
    ∃ B : Finset (Sym2 V) → Finset V, (∀ A, Even #(B A) ∧ #(B A) ≤ 2 * #A) ∧
      ∀ (J : Sym2 V → ℝ) (h : V → ℝ),
      ∑ s : V → ℤˣ, exp (∑ e ∈ E, J e * (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e).mul +
        ∑ x, h x * ((s x : ℤ) : ℝ)) =
      (∏ e ∈ E, cosh (J e)) * (∏ x, 2 * cosh (h x)) *
        ∑ A ∈ E.powerset, (∏ e ∈ A, tanh (J e)) * ∏ x ∈ B A, tanh (h x) := by
  choose B hB hle hchar using fun A : Finset (Sym2 V) ↦ exists_boundary A
  refine ⟨B, fun A ↦ ⟨hB A, hle A⟩, fun J h ↦ ?_⟩
  have hexp (c x : ℝ) (hx : x = 1 ∨ x = -1) : exp (c * x) = cosh c * (1 + x * tanh c) := by
    have hc := (cosh_pos c).ne'
    rcases hx with rfl | rfl <;> rw [tanh_eq_sinh_div_cosh] <;> field_simp
    · rw [cosh_add_sinh]
    · rw [← sub_eq_add_neg, cosh_sub_sinh]
  have hspin (s : V → ℤˣ) (x : V) : ((s x : ℤ) : ℝ) = 1 ∨ ((s x : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or (s x) with hx | hx <;> simp [hx]
  have hbond (s : V → ℤˣ) (e : Sym2 V) : (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e).mul = 1 ∨
      (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e).mul = -1 := by
    induction e using Sym2.ind with
    | _ u v => rcases hspin s u with hu | hu <;> rcases hspin s v with hv | hv <;> simp [hu, hv]
  have hsite (A : Finset (Sym2 V)) : ∑ s : V → ℤˣ, (∏ x, (1 + ((s x : ℤ) : ℝ) * tanh (h x))) *
      ∏ x ∈ B A, ((s x : ℤ) : ℝ) = 2 ^ Fintype.card V * ∏ x ∈ B A, tanh (h x) := by
    have h1 (x : V) : ∑ u : ℤˣ, (1 + ((u : ℤ) : ℝ) * tanh (h x)) *
        (if x ∈ B A then ((u : ℤ) : ℝ) else 1) = 2 * if x ∈ B A then tanh (h x) else 1 := by
      rw [show (univ : Finset ℤˣ) = {1, -1} by decide, sum_pair (by decide)]
      split_ifs <;> push_cast <;> ring
    simp only [← Fintype.prod_ite_mem (B A), ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun (x : V) (u : ℤˣ) ↦ (1 + ((u : ℤ) : ℝ) * tanh (h x)) *
      (if x ∈ B A then ((u : ℤ) : ℝ) else 1)]
    simp only [h1, prod_mul_distrib, prod_const, card_univ, Fintype.prod_ite_mem]
  have hterm (s : V → ℤˣ) : exp (∑ e ∈ E, J e * (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e).mul +
      ∑ x, h x * ((s x : ℤ) : ℝ)) =
      (∏ e ∈ E, cosh (J e)) * (∏ x, cosh (h x)) *
        ∑ A ∈ E.powerset, (∏ e ∈ A, tanh (J e)) *
          ((∏ x, (1 + ((s x : ℤ) : ℝ) * tanh (h x))) * ∏ x ∈ B A, ((s x : ℤ) : ℝ)) := by
    rw [exp_add, exp_sum, exp_sum]
    simp only [hexp _ _ (hbond s _), hexp _ _ (hspin s _), prod_mul_distrib]
    have h1 : ∏ e ∈ E, (1 + (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e).mul * tanh (J e)) =
        ∑ A ∈ E.powerset, (∏ e ∈ A, tanh (J e)) * ∏ x ∈ B A, ((s x : ℤ) : ℝ) := by
      rw [prod_one_add]
      exact sum_congr rfl fun A _ ↦ by rw [prod_mul_distrib, hchar, mul_comm]
    rw [h1, mul_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun A _ ↦ by ring
  rw [sum_congr rfl fun s _ ↦ hterm s, ← mul_sum, sum_comm]
  simp only [← mul_sum, hsite]
  rw [prod_mul_distrib, prod_const, card_univ, mul_assoc, mul_assoc,
    mul_comm ((2 : ℝ) ^ Fintype.card V), mul_assoc (∏ x, cosh (h x)),
    mul_sum E.powerset _ ((2 : ℝ) ^ Fintype.card V)]
  congr 2
  exact sum_congr rfl fun A _ ↦ by ring

end Ising
