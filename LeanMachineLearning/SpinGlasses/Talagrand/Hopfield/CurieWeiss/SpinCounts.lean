/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Counting spin configurations by their number of plus spins

For a finite index type `ι` with `N` elements, the spin configurations `σ : ι → ℤˣ` with exactly `j`
plus spins number `N.choose j`, and the magnetization `∑ i, σ i` equals `2 j - N` in `ℤ`
(Talagrand, Section 4.1, (4.1)--(4.3)). The bijection with sets of plus sites is local to the proof.

* `sum_apply_card_plus_spins`: a sum over configurations of a function of the number of plus
  spins is a binomial-weighted sum over `j ≤ N`.
* `sum_apply_sum_spins`: the same for a function of the magnetization `2 j - N`, with no
  truncated subtraction.
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sum over configurations by the number of plus spins**: for any function `f` of the number of
plus spins, `∑_σ f (#{i | σ i = 1}) = ∑_{j ≤ N} C(N, j) f j`. -/
theorem sum_apply_card_plus_spins {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ σ : ι → ℤˣ, f (univ.filter fun i => σ i = 1).card =
      ∑ j ∈ range (Fintype.card ι + 1), (Fintype.card ι).choose j • f j := by
  rw [← card_univ (α := ι), ← sum_powerset_apply_card, powerset_univ]
  let e : (ι → ℤˣ) ≃ Finset ι :=
    { toFun := fun σ => univ.filter fun i => σ i = 1
      invFun := fun s i => if i ∈ s then 1 else -1
      left_inv := fun σ => by
        funext i
        rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
      right_inv := fun s => by
        ext i
        by_cases h : i ∈ s <;> simp [h] }
  exact Fintype.sum_equiv e _ _ fun σ => rfl

omit [DecidableEq ι] in
/-- The magnetization of a configuration with `j` plus spins is `2 j - N`, computed in `ℤ`. -/
theorem sum_spins_eq (σ : ι → ℤˣ) :
    ∑ i, ((σ i : ℤ)) =
      2 * ((univ.filter fun i => σ i = 1).card : ℤ) - Fintype.card ι := by
  have h : ∀ i, ((σ i : ℤˣ) : ℤ) = if σ i = 1 then 1 else -1 := fun i => by
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  simp_rw [h]
  rw [sum_ite]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => σ i = 1)
  rw [card_univ] at h2
  have h3 : (((univ.filter fun i => σ i = 1).card : ℕ) : ℤ) +
      ((univ.filter fun i => ¬σ i = 1).card : ℕ) = Fintype.card ι := by exact_mod_cast h2
  linarith

/-- **Sum over configurations by the magnetization**: for any `g : ℤ → M`,
`∑_σ g (∑ i, σ i) = ∑_{j ≤ N} C(N, j) g (2 j - N)`. -/
theorem sum_apply_sum_spins {M : Type*} [AddCommMonoid M] (g : ℤ → M) :
    ∑ σ : ι → ℤˣ, g (∑ i, ((σ i : ℤ))) =
      ∑ j ∈ range (Fintype.card ι + 1),
        (Fintype.card ι).choose j • g (2 * (j : ℤ) - Fintype.card ι) := by
  simp_rw [sum_spins_eq]
  exact sum_apply_card_plus_spins (fun j => g (2 * (j : ℤ) - Fintype.card ι))

/-- **Partition function grouped by magnetization** (Talagrand, Section 4.1, (4.2)): with
`k = 2 j - N`, `Z_N = ∑_{j ≤ N} C(N, j) exp (c k² + h k)` for any weights `c` and `h`. -/
theorem sum_exp_sq_add_eq_sum_choose (c h : ℝ) :
    ∑ σ : ι → ℤˣ, Real.exp (c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) =
      ∑ j ∈ range (Fintype.card ι + 1), ((Fintype.card ι).choose j : ℝ) *
        Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 +
          h * (2 * (j : ℝ) - Fintype.card ι)) := by
  have := sum_apply_sum_spins (ι := ι) fun k : ℤ => Real.exp (c * (k : ℝ) ^ 2 + h * (k : ℝ))
  simp only [Int.cast_sum, nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at this
  exact this

end SpinGlasses
