/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units

/-!
# The Hopfield Hamiltonian and the change of signs

For sites `ι`, patterns `κ`, a sign matrix `η : ι → κ → ℤˣ` and spins `σ : ι → ℤˣ`, the Hopfield
Hamiltonian (Talagrand, Section 4.1, (4.18) and (4.25)) is
`-(β / (2 N)) ∑ k (∑ i η i k σ i)² - ∑ i h i σ i` with `N = card ι`. The field `h : ι → ℝ` may
depend on the site; the book's uniform field is the constant function.

* `hopfieldHamiltonian`: the energy.
* `hopfieldHamiltonian_pattern_flip`: the change of signs behind (4.17): multiplying the spin at
  `i` and the row `i` of the pattern matrix by a sign `a i` preserves the interaction and
  multiplies the field by `a`.
* `neg_hopfieldHamiltonian_const_one`: one all-ones pattern gives the Curie--Weiss exponent.
* `sum_exp_neg_hopfieldHamiltonian_pattern_flip`: the corresponding identity between partition
  sums.
-/

@[expose] public section

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Hopfield Hamiltonian `-(β / (2 N)) ∑ k (∑ i η i k σ i)² - ∑ i h i σ i`, with `N` the number
of sites, sign pattern matrix `η` and site-dependent field `h`. -/
noncomputable def hopfieldHamiltonian (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) : ℝ :=
  -(β / (2 * Fintype.card ι)) *
      ∑ k, (∑ i, ((η i k : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 -
    ∑ i, h i * ((σ i : ℤ) : ℝ)

/-- The defining formula of `hopfieldHamiltonian`, for rewriting. -/
theorem hopfieldHamiltonian_def (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    hopfieldHamiltonian β h η σ = -(β / (2 * Fintype.card ι)) *
      ∑ k, (∑ i, ((η i k : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 - ∑ i, h i * ((σ i : ℤ) : ℝ) := rfl

/-- A sign squares to one, as a real number. -/
theorem intCast_units_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- The overlap `∑ i η i k σ i` of a spin configuration with a pattern is unchanged when the spins
and the pattern are multiplied by the same signs `a i`. -/
theorem sum_mul_spin_eq_of_pattern_flip (a : ι → ℤˣ) (η : ι → ℤˣ) (σ : ι → ℤˣ) :
    ∑ i, (((η i * a i : ℤˣ) : ℤ) : ℝ) * (((a i * σ i : ℤˣ) : ℤ) : ℝ) =
      ∑ i, ((η i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have := intCast_units_mul_self (a i)
  simp only [Units.val_mul, Int.cast_mul]
  linear_combination ((η i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) * this

/-- **Change of signs (4.17)**: multiplying the spins `σ i` and the rows `η i` by signs `a i`
leaves the interaction of the Hopfield Hamiltonian unchanged and replaces the field `h i` by
`h i * a i`. -/
theorem hopfieldHamiltonian_pattern_flip (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ) (a σ : ι → ℤˣ) :
    hopfieldHamiltonian β h (fun i k => η i k * a i) (fun i => a i * σ i) =
      hopfieldHamiltonian β (fun i => h i * ((a i : ℤ) : ℝ)) η σ := by
  rw [hopfieldHamiltonian_def, hopfieldHamiltonian_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_mul_spin_eq_of_pattern_flip a (fun i => η i k) σ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Units.val_mul, Int.cast_mul]
    ring

/-- With one pattern equal to one everywhere (the Curie--Weiss model) the negative Hamiltonian is
`β / (2 N) (∑ σ i)² + h ∑ σ i`, the exponent of the partition function of Lemma 4.1.2. -/
theorem neg_hopfieldHamiltonian_const_one (β h : ℝ) (σ : ι → ℤˣ) :
    -hopfieldHamiltonian β (fun _ => h) (fun _ (_ : Unit) => (1 : ℤˣ)) σ =
      β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ) := by
  simp only [hopfieldHamiltonian, Units.val_one, Int.cast_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton, neg_mul, neg_sub, ← Finset.mul_sum]
  ring

variable [DecidableEq ι]

/-- **Change of signs for partition sums**: the partition sum of the Hopfield Hamiltonian with
patterns `η i k * a i` and field `h` equals that with patterns `η` and field `h i * a i`. -/
theorem sum_exp_neg_hopfieldHamiltonian_pattern_flip (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ)
    (a : ι → ℤˣ) :
    ∑ σ : ι → ℤˣ, Real.exp (-hopfieldHamiltonian β h (fun i k => η i k * a i) σ) =
      ∑ σ : ι → ℤˣ, Real.exp
        (-hopfieldHamiltonian β (fun i => h i * ((a i : ℤ) : ℝ)) η σ) := by
  refine (Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun σ => ?_).symm
  rw [Equiv.coe_mulLeft, ← hopfieldHamiltonian_pattern_flip]
  rfl

end SpinGlasses
