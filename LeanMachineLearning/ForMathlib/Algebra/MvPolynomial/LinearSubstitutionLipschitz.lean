/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.MonomialPerturbation
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Polynomials on a cube: Lipschitz bound and substitution of linear forms

A polynomial in the coordinates is Lipschitz for the `ℓ¹` distance on a cube
(`MvPolynomial.exists_norm_eval_sub_eval_le`), and the composition of a polynomial with finitely
many linear forms is again a polynomial (`MvPolynomial.exists_eval_comp_linear`).
-/

@[expose] public section

open MvPolynomial Finset

namespace MvPolynomial

variable {J : Type*} [Fintype J]

/-- **A polynomial is Lipschitz on a cube.** For every polynomial `P` in the coordinates of `J → R`,
where `R` is a seminormed commutative ring, and every `C ≥ 0` there is `L ≥ 0` with
`‖P a - P b‖ ≤ L ∑_j ‖a_j - b_j‖` whenever all `‖a_j‖, ‖b_j‖ ≤ C` (by the elementary inequality
(6.197) on each monomial). -/
theorem exists_norm_eval_sub_eval_le {R : Type*} [SeminormedCommRing R] (P : MvPolynomial J R)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : J → R, (∀ j, ‖a j‖ ≤ C) → (∀ j, ‖b j‖ ≤ C) →
      ‖eval a P - eval b P‖ ≤ L * ∑ j, ‖a j - b j‖ := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖ * C ^ (∑ j, d j - 1) * (∑ j, (d j : ℝ)),
    sum_nonneg fun d _ => mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hC _))
      (sum_nonneg fun j _ => Nat.cast_nonneg _), fun a b ha hb => ?_⟩
  rw [eval_eq', eval_eq', ← sum_sub_distrib, sum_mul]
  refine norm_sum_le_of_le _ fun d _ => ?_
  rw [← mul_sub, mul_assoc, mul_assoc]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_prod_pow_sub_prod_pow_le ha hb d).trans ?_) (norm_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => ‖a j - b j‖) (fun _ _ => norm_nonneg _) (mem_univ j))
    (Nat.cast_nonneg _)

omit [Fintype J] in
/-- **A polynomial of linear forms is a polynomial.** For a polynomial `P` in the coordinates of
`J → R` and linear forms `y ↦ ∑_k c j k * y k` there is a polynomial `P'` of `K → R` with
`P' y = P (∑_k c j k * y k)_j`. -/
theorem exists_eval_comp_linear {K R : Type*} [Fintype K] [CommSemiring R] (P : MvPolynomial J R)
    (c : J → K → R) : ∃ P' : MvPolynomial K R, ∀ y : K → R,
      MvPolynomial.eval y P' = MvPolynomial.eval (fun j => ∑ k, c j k * y k) P := by
  refine ⟨MvPolynomial.aeval (fun j => ∑ k, MvPolynomial.C (c j k) * MvPolynomial.X k) P,
    fun y => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

end MvPolynomial
