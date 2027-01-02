/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Algebra.Ring.Int.Units

/-!
# A field at one site of the discrete cube

Let a set of configurations be stable under the flip of the spin at a site `i`. Then the sum of
`exp (y σ i)` over it is its cardinality times `cosh y`. As a consequence, if a weight at most one
equals one on many configurations that do not see the site `i`, then pairs of configurations under
the weight with the field `y` at `i` are not much more concentrated than uniform pairs.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Lemma 9.3.9 and Proposition 9.3.10.
-/

public section

open Finset Real

variable {ι : Type*} [DecidableEq ι]

/-- Let `g` be an involution that preserves `S` and `f` and changes the sign of `h`. Then the sum of
`f exp h` over `S` is the sum of `f cosh h`. -/
theorem sum_mul_exp_eq_sum_mul_cosh_of_involutive {α : Type*} {S : Finset α} {g : α → α}
    (hg : Function.Involutive g) (hS : ∀ a ∈ S, g a ∈ S) {f h : α → ℝ} (hf : ∀ a, f (g a) = f a)
    (hh : ∀ a, h (g a) = -h a) :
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

private theorem involutive_update_neg (i : ι) :
    Function.Involutive fun σ : ι → ℤˣ => Function.update σ i (-σ i) :=
  fun σ => by simp

private theorem cosh_mul_units (y : ℝ) (u : ℤˣ) : cosh (y * ((u : ℤ) : ℝ)) = cosh y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The sum of `exp (y σ i)` over a set that is stable under the flip of the spin at `i`. -/
theorem sum_exp_mul_eq_card_mul_cosh {S : Finset (ι → ℤˣ)} {i : ι}
    (hS : ∀ σ ∈ S, Function.update σ i (-σ i) ∈ S) (y : ℝ) :
    ∑ σ ∈ S, exp (y * ((σ i : ℤ) : ℝ)) = S.card * cosh y := by
  simpa [cosh_mul_units] using sum_mul_exp_eq_sum_mul_cosh_of_involutive (involutive_update_neg i)
    hS (f := fun _ => 1) (h := fun σ => y * ((σ i : ℤ) : ℝ)) (fun _ => rfl) (by simp)

/-- The two-site form of `sum_exp_mul_eq_card_mul_cosh`, for a set of pairs. -/
theorem sum_exp_mul_exp_mul_eq_card_mul_cosh_sq {B : Finset ((ι → ℤˣ) × (ι → ℤˣ))}
    {i : ι} (hB₁ : ∀ p ∈ B, (Function.update p.1 i (-p.1 i), p.2) ∈ B)
    (hB₂ : ∀ p ∈ B, (p.1, Function.update p.2 i (-p.2 i)) ∈ B) (y : ℝ) :
    ∑ p ∈ B, exp (y * ((p.1 i : ℤ) : ℝ)) * exp (y * ((p.2 i : ℤ) : ℝ)) = B.card * cosh y ^ 2 := by
  have h1 := sum_mul_exp_eq_sum_mul_cosh_of_involutive
    (g := Prod.map (fun σ : ι → ℤˣ => Function.update σ i (-σ i)) id)
    ((involutive_update_neg i).prodMap fun _ => rfl) hB₁
    (f := fun p => exp (y * ((p.2 i : ℤ) : ℝ))) (h := fun p => y * ((p.1 i : ℤ) : ℝ))
    (fun _ => rfl) (by simp)
  have h2 := sum_mul_exp_eq_sum_mul_cosh_of_involutive
    (g := Prod.map id (fun σ : ι → ℤˣ => Function.update σ i (-σ i)))
    (Function.Involutive.prodMap (fun _ => rfl) (involutive_update_neg i)) hB₂
    (f := fun _ => cosh y) (h := fun p => y * ((p.2 i : ℤ) : ℝ)) (fun _ => rfl) (by simp)
  simp only [cosh_mul_units] at h1 h2
  rw [sum_congr rfl fun p _ => mul_comm (exp _) (exp _), h1,
    sum_congr rfl fun p _ => mul_comm (exp _) (cosh y), h2, sum_const, nsmul_eq_mul, sq]

/-- **Pairs under a weight with a field at one site** (Talagrand, Volume II, Lemma 9.3.9 and
Proposition 9.3.10). Let `0 ≤ w ≤ 1` equal one on `A`, let `A` be stable under the flip of the spin
at `i`, and let `B` be a set of pairs stable under the flip of that spin in either member. Then the
mass of `B` for two independent samples of the weight `w σ exp (y σ i)` is at most
`|B| / |A|²`, for every `y`. -/
theorem sum_mul_mul_card_sq_le [Fintype ι] {w : (ι → ℤˣ) → ℝ} {A : Finset (ι → ℤˣ)}
    {B : Finset ((ι → ℤˣ) × (ι → ℤˣ))} {i : ι} (hw0 : ∀ σ, 0 ≤ w σ) (hw1 : ∀ σ, w σ ≤ 1)
    (hwA : ∀ σ ∈ A, w σ = 1) (hA : ∀ σ ∈ A, Function.update σ i (-σ i) ∈ A)
    (hB₁ : ∀ p ∈ B, (Function.update p.1 i (-p.1 i), p.2) ∈ B)
    (hB₂ : ∀ p ∈ B, (p.1, Function.update p.2 i (-p.2 i)) ∈ B) (y : ℝ) :
    (∑ p ∈ B, (w p.1 * exp (y * ((p.1 i : ℤ) : ℝ))) * (w p.2 * exp (y * ((p.2 i : ℤ) : ℝ)))) *
        (A.card : ℝ) ^ 2 ≤
      B.card * (∑ σ, w σ * exp (y * ((σ i : ℤ) : ℝ))) ^ 2 := by
  have hZ : (A.card : ℝ) * cosh y ≤ ∑ σ, w σ * exp (y * ((σ i : ℤ) : ℝ)) := by
    rw [← sum_exp_mul_eq_card_mul_cosh hA]
    refine le_trans (sum_le_sum fun σ hσ => ?_)
      (sum_le_univ_sum_of_nonneg fun σ => mul_nonneg (hw0 σ) (exp_pos _).le)
    rw [hwA σ hσ, one_mul]
  have hnum : ∑ p ∈ B, (w p.1 * exp (y * ((p.1 i : ℤ) : ℝ))) *
      (w p.2 * exp (y * ((p.2 i : ℤ) : ℝ))) ≤ B.card * cosh y ^ 2 := by
    refine (sum_le_sum fun p _ => mul_le_mul
      (mul_le_of_le_one_left (exp_pos _).le (hw1 _)) (mul_le_of_le_one_left (exp_pos _).le (hw1 _))
      (mul_nonneg (hw0 _) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
    exact sum_exp_mul_exp_mul_eq_card_mul_cosh_sq hB₁ hB₂ y
  refine (mul_le_mul_of_nonneg_right hnum (sq_nonneg _)).trans ?_
  rw [mul_assoc, ← mul_pow, mul_comm (cosh y)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (cosh_pos y).le) hZ 2) (Nat.cast_nonneg _)
