/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Factorization of Products over the Hypercube `ι → ℤˣ`

This file proves the factorization identity for product functions over the hypercube `ι → ℤˣ`
(Michel Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, 2010, Section 1.2,
Eq. (1.30)):
$$\sum_{\sigma \in \iota \to \mathbb{Z}^\times} \prod_{i \in \iota} a_i(\sigma_i) =
  \prod_{i \in \iota} (a_i(1) + a_i(-1)).$$

The identity holds for an arbitrary finite index type `ι` and an arbitrary commutative semiring `R`.

## Main declarations

* `sum_units_int`: the sum of any function over `ℤˣ = {1, -1}` is `f 1 + f (-1)`.
* `Real.sum_units_int_exp_mul`: the one-spin partition function `∑ₛ exp (s x) = 2 cosh x`.
* `hypercube_sum_prod_eq_prod_add`: the hypercube sum-product factorization.
* `Real.sum_exp_sum_units_mul_eq_prod`, `Real.sum_exp_sum_units_mul_eq_exp_sum_log_cosh`: the
  partition function of independent signs in external fields.
* `Real.sum_prod_units_mul_exp_sum_eq`: the correlations of independent signs in external fields.
* `hypercube_sum_prod_erase_eq_prod_add`: singles out a coordinate `j : ι`.
* `prod_one_add_mul_eq`: `∏ᵢ (1 + xᵢ eᵢ) = 2^|ι|` if all signs agree and `0` otherwise, the
  Walsh expansion of the indicator of a point of the hypercube (in any commutative ring).
* `coeff_eq_and_const_eq_of_forall_signs`: an affine function of signs determines its coefficients
  and its constant term.

## References

* [M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Springer, 2010], §1.2.
-/

@[expose] public section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of a function over `ℤˣ = {1, -1}` equals `f 1 + f (-1)`. -/
theorem sum_units_int {M : Type*} [AddCommMonoid M] (f : ℤˣ → M) :
    ∑ s : ℤˣ, f s = f 1 + f (-1) := by
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]

/-- Summing an Ising sign against `exp (s x)` gives `2 cosh x`. -/
theorem Real.sum_units_int_exp_mul (x : ℝ) :
    (∑ s : ℤˣ, Real.exp ((s : ℝ) * x)) = 2 * Real.cosh x := by
  rw [sum_units_int, Real.cosh_eq]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
  ring

/-- **Hypercube Factorization Identity (Eq. 1.30):**
The sum over all spin configurations of a product of coordinate functions factors into
the product of coordinate sums. -/
theorem hypercube_sum_prod_eq_prod_add {R : Type*} [CommSemiring R] (a : ι → ℤˣ → R) :
    ∑ σ : ι → ℤˣ, ∏ i, a i (σ i) = ∏ i, (a i 1 + a i (-1)) := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  congr 1
  ext i
  exact sum_units_int (a i)

/-- **Decoupled Ising spins**: `∑_σ exp (∑ᵢ σᵢ cᵢ) = ∏ᵢ 2 cosh cᵢ`. -/
theorem Real.sum_exp_sum_units_mul_eq_prod (c : ι → ℝ) :
    ∑ σ : ι → ℤˣ, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * c i) = ∏ i, 2 * Real.cosh (c i) := by
  simp_rw [Real.exp_sum]
  rw [hypercube_sum_prod_eq_prod_add fun i (τ : ℤˣ) => Real.exp (((τ : ℤ) : ℝ) * c i)]
  simp_rw [← Real.sum_units_int_exp_mul, sum_units_int]

/-- **A sum over independent signs gives the terms `log cosh`:**
`∑_σ exp (∑ᵢ σᵢ cᵢ) = 2 ^ |ι| exp (∑ᵢ log cosh cᵢ)`. -/
theorem Real.sum_exp_sum_units_mul_eq_exp_sum_log_cosh (c : ι → ℝ) :
    ∑ σ : ι → ℤˣ, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * c i) =
      2 ^ Fintype.card ι * Real.exp (∑ i, Real.log (Real.cosh (c i))) := by
  rw [Real.sum_exp_sum_units_mul_eq_prod, Real.exp_sum]
  simp_rw [Real.exp_log (Real.cosh_pos _), Finset.prod_mul_distrib]
  simp

/-- **Correlations of independent signs in external fields**: the sum over the hypercube of
`(∏ i ∈ S, σ i) exp (∑ i, σ i x i)` is `∏ i ∈ S, tanh (x i)` times the partition function. -/
theorem Real.sum_prod_units_mul_exp_sum_eq (S : Finset ι) (x : ι → ℝ) :
    ∑ σ : ι → ℤˣ, (∏ i ∈ S, (σ i : ℝ)) * Real.exp (∑ i, (σ i : ℝ) * x i) =
      2 ^ Fintype.card ι * (∏ i ∈ S, Real.tanh (x i)) *
        Real.exp (∑ i, Real.log (Real.cosh (x i))) := by
  have h1 : ∀ σ : ι → ℤˣ, (∏ i ∈ S, (σ i : ℝ)) * Real.exp (∑ i, (σ i : ℝ) * x i) =
      ∏ i, (if i ∈ S then (σ i : ℝ) else 1) * Real.exp ((σ i : ℝ) * x i) := fun σ => by
    rw [Finset.prod_mul_distrib, Real.exp_sum, Finset.prod_ite_mem, Finset.univ_inter]
  have h2 : ∀ i, (if i ∈ S then ((1 : ℤˣ) : ℝ) else 1) * Real.exp (((1 : ℤˣ) : ℝ) * x i) +
      (if i ∈ S then ((-1 : ℤˣ) : ℝ) else 1) * Real.exp (((-1 : ℤˣ) : ℝ) * x i) =
      2 * (if i ∈ S then Real.tanh (x i) else 1) * Real.exp (Real.log (Real.cosh (x i))) :=
    fun i => by
      rw [Real.exp_log (Real.cosh_pos _)]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, Real.tanh_eq_sinh_div_cosh]
        rw [mul_assoc, div_mul_cancel₀ _ (Real.cosh_pos _).ne', Real.sinh_eq]
        simp
        ring
      · simp [hi, Real.cosh_eq]
        ring
  simp only [h1]
  rw [hypercube_sum_prod_eq_prod_add fun i s => (if i ∈ S then (s : ℝ) else 1) *
    Real.exp ((s : ℝ) * x i)]
  simp only [h2, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_ite_mem, Finset.univ_inter]
  simp

/-- Hypercube sum-product with a singled-out coordinate `j : ι`. -/
theorem hypercube_sum_prod_erase_eq_prod_add {R : Type*} [CommSemiring R]
    (a : ι → ℤˣ → R) (j : ι) :
    ∑ σ : ι → ℤˣ, ∏ i, a i (σ i) =
      (a j 1 + a j (-1)) * ∏ i ∈ Finset.univ.erase j, (a i 1 + a i (-1)) := by
  rw [hypercube_sum_prod_eq_prod_add, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]

omit [DecidableEq ι] in
/-- **Walsh expansion of a point of the hypercube.**  For signs `x, e : ι → R` (each `±1`) in any
commutative ring `R`, the product `∏ᵢ (1 + xᵢ eᵢ)` is `2 ^ |ι|` times the indicator that all
signs agree. -/
theorem prod_one_add_mul_eq {R : Type*} [CommRing R] {x e : ι → R}
    (hx : ∀ i, x i = 1 ∨ x i = -1)
    (he : ∀ i, e i = 1 ∨ e i = -1) [Decidable (∀ i, x i = e i)] :
    ∏ i, (1 + x i * e i) = 2 ^ Fintype.card ι * (if ∀ i, x i = e i then 1 else 0) := by
  classical
  -- if `1 = -1` then `2 = 0`, so both branches below agree
  have h2 : (1 : R) = -1 → (2 : R) = 0 := fun h => by
    rw [← one_add_one_eq_two]; nth_rewrite 2 [h]; exact add_neg_cancel 1
  have key : ∀ a b : R, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      1 + a * b = if a = b then 2 else 0 := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · rw [ite_eq_left rfl, mul_one, one_add_one_eq_two]
    · split_ifs with h
      · rw [h2 h, mul_neg, mul_one, add_neg_cancel]
      · rw [mul_neg, mul_one, add_neg_cancel]
    · split_ifs with h
      · rw [h2 h.symm, neg_mul, one_mul, add_neg_cancel]
      · rw [neg_mul, one_mul, add_neg_cancel]
    · rw [ite_eq_left rfl, neg_mul_neg, mul_one, one_add_one_eq_two]
  rw [Finset.prod_congr rfl fun i _ => key _ _ (hx i) (he i), Finset.prod_ite_zero]
  by_cases hall : ∀ i, x i = e i <;> simp [hall]

omit [DecidableEq ι] in
/-- **An affine function of signs determines its coefficients.** If two affine functions
`α ↦ ∑ l, α l • U l + u` of the signs `α : ι → {-1, 1}` agree everywhere, then they have the same
coefficients and the same constant term. The values lie in any abelian group without elements of
order two. -/
theorem coeff_eq_and_const_eq_of_forall_signs {M : Type*} [AddCommGroup M]
    (h2 : ∀ x : M, 2 • x = 0 → x = 0) {U V : ι → M} {u v : M}
    (h : ∀ α : ι → ℤˣ, ∑ l, α l • U l + u = ∑ l, α l • V l + v) : U = V ∧ u = v := by
  classical
  have hUV : U = V := funext fun j => by
    -- flip the sign `j`
    have hs (W : ι → M) : ∑ l, (1 : ι → ℤˣ) l • W l -
        ∑ l, Function.update (1 : ι → ℤˣ) j (-1) l • W l = 2 • W j := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp [two_nsmul]
      · intro l _ hl
        simp [hl]
      · simp
    have h0 := congrArg₂ (· - ·) (h 1) (h (Function.update 1 j (-1)))
    simp only [add_sub_add_right_eq_sub, hs] at h0
    exact sub_eq_zero.1 (h2 _ (by rw [smul_sub, h0, sub_self]))
  exact ⟨hUV, add_left_cancel (hUV ▸ h 1)⟩

omit [DecidableEq ι] in
/-- Two linear forms in signs that agree on every sign vector have the same coefficients. -/
theorem coeff_eq_of_forall_signs {M : Type*} [AddCommGroup M] (h2 : ∀ x : M, 2 • x = 0 → x = 0)
    {U V : ι → M} (h : ∀ α : ι → ℤˣ, ∑ l, α l • U l = ∑ l, α l • V l) : U = V :=
  (coeff_eq_and_const_eq_of_forall_signs h2 (u := 0) (v := 0) fun α => by rw [h α]).1
