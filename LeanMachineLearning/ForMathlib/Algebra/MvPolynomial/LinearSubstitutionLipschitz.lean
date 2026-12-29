/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.MonomialPerturbation
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Basic.Real.Basic

/-!
# Polynomials on a cube: Lipschitz bound and substitution of linear forms

A polynomial in the coordinates is Lipschitz for the `ℓ¹` distance on a cube
(`MvPolynomial.exists_abs_eval_sub_eval_le`), and the composition of a polynomial with finitely many
linear forms is again a polynomial (`MvPolynomial.exists_eval_comp_linear`).
-/

@[expose] public section

open MvPolynomial Finset

namespace MvPolynomial

variable {J : Type*} [Fintype J]

/-- **A polynomial is Lipschitz on a cube.** For every polynomial `P` in the coordinates of `J → ℝ`
and `C ≥ 0` there is `L ≥ 0` with `|P a - P b| ≤ L ∑_j |a_j - b_j|` whenever all `|a_j|, |b_j| ≤ C`
(by the elementary inequality (6.197) on each monomial). -/
theorem exists_abs_eval_sub_eval_le (P : MvPolynomial J ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : J → ℝ, (∀ j, |a j| ≤ C) → (∀ j, |b j| ≤ C) →
      |MvPolynomial.eval a P - MvPolynomial.eval b P| ≤ L * ∑ j, |a j - b j| := by
  refine ⟨∑ d ∈ P.support, |P.coeff d| * C ^ (∑ j, d j - 1) * (∑ j, (d j : ℝ)),
    Finset.sum_nonneg fun d _ => mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hC _))
      (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _),
    fun a b ha hb => ?_⟩
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [← mul_sub, abs_mul]
  have h := Finset.abs_prod_pow_sub_prod_pow_le ha hb (fun j => d j)
  calc |P.coeff d| * |∏ i, a i ^ d i - ∏ i, b i ^ d i|
      ≤ |P.coeff d| * (C ^ (∑ j, d j - 1) * ∑ j, (d j : ℝ) * |a j - b j|) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ ≤ |P.coeff d| * (C ^ (∑ j, d j - 1) * ((∑ j, (d j : ℝ)) * ∑ j, |a j - b j|)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (abs_nonneg _)
        calc ∑ j, (d j : ℝ) * |a j - b j| ≤ ∑ j, (∑ k, (d k : ℝ)) * |a j - b j| :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by
                exact Finset.single_le_sum (f := fun k => (d k : ℝ)) (fun k _ => by positivity)
                  (Finset.mem_univ j)) (abs_nonneg _)
          _ = _ := by rw [Finset.mul_sum]
    _ = _ := by ring

omit [Fintype J] in
/-- **A polynomial of linear forms is a polynomial.** For a polynomial `P` in the coordinates of
`J → ℝ` and linear forms `y ↦ ∑_k c j k * y k` there is a polynomial `P'` of `K → ℝ` with
`P' y = P (∑_k c j k * y k)_j`. -/
theorem exists_eval_comp_linear {K : Type*} [Fintype K] (P : MvPolynomial J ℝ) (c : J → K → ℝ) :
    ∃ P' : MvPolynomial K ℝ, ∀ y : K → ℝ,
      MvPolynomial.eval y P' = MvPolynomial.eval (fun j => ∑ k, c j k * y k) P := by
  refine ⟨MvPolynomial.aeval (fun j => ∑ k, MvPolynomial.C (c j k) * MvPolynomial.X k) P,
    fun y => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

end MvPolynomial
