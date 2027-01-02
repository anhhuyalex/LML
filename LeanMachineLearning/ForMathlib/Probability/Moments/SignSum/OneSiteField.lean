/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Algebra.Ring.Int.Units

/-!
# A field on one sign

Let an involution of a finite set reverse a sign `ε`, as the flip of one spin does on the discrete
cube. Over a set stable under the involution, the sum of `exp (y ε)` is its cardinality times
`cosh y`. As a consequence, if a weight at most one is bounded below on many points of such a set,
then pairs under the weight with the field `y ε` are not much more concentrated than uniform pairs.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Lemma 9.3.9 and Proposition 9.3.10.
-/

public section

open Finset Real

variable {α : Type*} {g : α → α} {ε : α → ℤˣ}

/-- Let `g` be an involution that preserves `S` and `f` and changes the sign of `h`. Then the sum of
`f exp h` over `S` is the sum of `f cosh h`. -/
theorem sum_mul_exp_eq_sum_mul_cosh_of_involutive {S : Finset α} (hg : Function.Involutive g)
    (hS : ∀ a ∈ S, g a ∈ S) {f h : α → ℝ} (hf : ∀ a, f (g a) = f a) (hh : ∀ a, h (g a) = -h a) :
    ∑ a ∈ S, f a * exp (h a) = ∑ a ∈ S, f a * cosh (h a) := by
  have hflip : ∑ a ∈ S, f a * exp (-h a) = ∑ a ∈ S, f a * exp (h a) := by
    refine sum_bij' (fun a _ => g a) (fun a _ => g a) hS hS (fun a _ => hg a) (fun a _ => hg a)
      fun a _ => ?_
    rw [hf, hh]
  have h2 : ∑ a ∈ S, f a * cosh (h a) * 2 =
      ∑ a ∈ S, f a * exp (h a) + ∑ a ∈ S, f a * exp (-h a) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [cosh_eq]; ring
  rw [← sum_mul, hflip] at h2
  linarith

private theorem cosh_mul_units (y : ℝ) (u : ℤˣ) : cosh (y * ((u : ℤ) : ℝ)) = cosh y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The sum of `exp (y ε)` over a set stable under an involution that reverses the sign `ε`. -/
theorem sum_exp_mul_eq_card_mul_cosh {S : Finset α} (hg : Function.Involutive g)
    (hε : ∀ a, ε (g a) = -ε a) (hS : ∀ a ∈ S, g a ∈ S) (y : ℝ) :
    ∑ a ∈ S, exp (y * ((ε a : ℤ) : ℝ)) = S.card * cosh y := by
  simpa [cosh_mul_units] using sum_mul_exp_eq_sum_mul_cosh_of_involutive hg hS
    (f := fun _ => 1) (h := fun a => y * ((ε a : ℤ) : ℝ)) (fun _ => rfl) (by simp [hε])

/-- The two-sign form of `sum_exp_mul_eq_card_mul_cosh`, for a set of pairs. -/
theorem sum_exp_mul_exp_mul_eq_card_mul_cosh_sq {B : Finset (α × α)} (hg : Function.Involutive g)
    (hε : ∀ a, ε (g a) = -ε a) (hB₁ : ∀ p ∈ B, (g p.1, p.2) ∈ B)
    (hB₂ : ∀ p ∈ B, (p.1, g p.2) ∈ B) (y : ℝ) :
    ∑ p ∈ B, exp (y * ((ε p.1 : ℤ) : ℝ)) * exp (y * ((ε p.2 : ℤ) : ℝ)) =
      B.card * cosh y ^ 2 := by
  have h1 := sum_mul_exp_eq_sum_mul_cosh_of_involutive (g := Prod.map g id)
    (hg.prodMap fun _ => rfl) hB₁ (f := fun p => exp (y * ((ε p.2 : ℤ) : ℝ)))
    (h := fun p => y * ((ε p.1 : ℤ) : ℝ)) (fun _ => rfl) (by simp [hε])
  have h2 := sum_mul_exp_eq_sum_mul_cosh_of_involutive (g := Prod.map id g)
    (Function.Involutive.prodMap (fun _ => rfl) hg) hB₂ (f := fun _ => cosh y)
    (h := fun p => y * ((ε p.2 : ℤ) : ℝ)) (fun _ => rfl) (by simp [hε])
  simp only [cosh_mul_units] at h1 h2
  rw [sum_congr rfl fun p _ => mul_comm (exp _) (exp _), h1,
    sum_congr rfl fun p _ => mul_comm (exp _) (cosh y), h2, sum_const, nsmul_eq_mul, sq]

/-- **A weight with a field on one sign** (Talagrand, Volume II, Proposition 9.4.5). Let
`0 ≤ w ≤ 1` be at least `c` on `A`, and let `A` and `S` be stable under an involution that reverses
the sign `ε`. Then the mass of `S` for the weight `w exp (y ε)` is at most `|S| / (c |A|)`, for
every `y`. -/
theorem sum_mul_mul_card_le [Fintype α] {w : α → ℝ} {A S : Finset α} {c : ℝ}
    (hg : Function.Involutive g) (hε : ∀ a, ε (g a) = -ε a) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∀ a, w a ≤ 1) (hc : 0 ≤ c) (hwA : ∀ a ∈ A, c ≤ w a) (hA : ∀ a ∈ A, g a ∈ A)
    (hS : ∀ a ∈ S, g a ∈ S) (y : ℝ) :
    (∑ a ∈ S, w a * exp (y * ((ε a : ℤ) : ℝ))) * (c * A.card) ≤
      S.card * ∑ a, w a * exp (y * ((ε a : ℤ) : ℝ)) := by
  have hZ : c * A.card * cosh y ≤ ∑ a, w a * exp (y * ((ε a : ℤ) : ℝ)) := by
    rw [mul_assoc, ← sum_exp_mul_eq_card_mul_cosh hg hε hA, mul_sum]
    exact le_trans (sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hwA a ha) (exp_pos _).le)
      (sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hw0 a) (exp_pos _).le)
  have hnum : ∑ a ∈ S, w a * exp (y * ((ε a : ℤ) : ℝ)) ≤ S.card * cosh y := by
    rw [← sum_exp_mul_eq_card_mul_cosh hg hε hS]
    exact sum_le_sum fun a _ => mul_le_of_le_one_left (exp_pos _).le (hw1 _)
  refine (mul_le_mul_of_nonneg_right hnum (mul_nonneg hc (Nat.cast_nonneg _))).trans ?_
  rw [mul_assoc, mul_comm (cosh y)]
  exact mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)

/-- **Pairs under a weight with a field on one sign** (Talagrand, Volume II, Lemma 9.3.9 and
Proposition 9.3.10). Let `0 ≤ w ≤ 1` be at least `c` on `A`, let `A` be stable under an involution
that reverses the sign `ε`, and let `B` be a set of pairs stable under it in either member. Then
the mass of `B` for two independent samples of the weight `w exp (y ε)` is at most
`|B| / (c |A|)²`, for every `y`. -/
theorem sum_mul_mul_card_sq_le [Fintype α] {w : α → ℝ} {A : Finset α} {B : Finset (α × α)}
    {c : ℝ} (hg : Function.Involutive g) (hε : ∀ a, ε (g a) = -ε a) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∀ a, w a ≤ 1) (hc : 0 ≤ c) (hwA : ∀ a ∈ A, c ≤ w a) (hA : ∀ a ∈ A, g a ∈ A)
    (hB₁ : ∀ p ∈ B, (g p.1, p.2) ∈ B) (hB₂ : ∀ p ∈ B, (p.1, g p.2) ∈ B) (y : ℝ) :
    (∑ p ∈ B, (w p.1 * exp (y * ((ε p.1 : ℤ) : ℝ))) * (w p.2 * exp (y * ((ε p.2 : ℤ) : ℝ)))) *
        (c * A.card) ^ 2 ≤
      B.card * (∑ a, w a * exp (y * ((ε a : ℤ) : ℝ))) ^ 2 := by
  have hZ : c * A.card * cosh y ≤ ∑ a, w a * exp (y * ((ε a : ℤ) : ℝ)) := by
    rw [mul_assoc, ← sum_exp_mul_eq_card_mul_cosh hg hε hA, mul_sum]
    exact le_trans (sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hwA a ha) (exp_pos _).le)
      (sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hw0 a) (exp_pos _).le)
  have hnum : ∑ p ∈ B, (w p.1 * exp (y * ((ε p.1 : ℤ) : ℝ))) *
      (w p.2 * exp (y * ((ε p.2 : ℤ) : ℝ))) ≤ B.card * cosh y ^ 2 := by
    refine (sum_le_sum fun p _ => mul_le_mul
      (mul_le_of_le_one_left (exp_pos _).le (hw1 _)) (mul_le_of_le_one_left (exp_pos _).le (hw1 _))
      (mul_nonneg (hw0 _) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
    exact sum_exp_mul_exp_mul_eq_card_mul_cosh_sq hg hε hB₁ hB₂ y
  refine (mul_le_mul_of_nonneg_right hnum (sq_nonneg _)).trans ?_
  rw [mul_assoc, ← mul_pow, mul_comm (cosh y)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (cosh_pos y).le) hZ 2) (Nat.cast_nonneg _)
