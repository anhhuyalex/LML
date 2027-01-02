/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Mixed derivatives of a product of functions of separate variables

A mixed partial derivative of `y ↦ ∏ i, φ i (y i)` differentiates each factor as often as its
variable appears among the directions.
-/

public section

open Finset

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The mixed derivatives of a product of one-variable functions.** The derivative of order `k` of
`y ↦ ∏ i, φ i (y i)` in the coordinate directions `m 0, …, m (k - 1)` is the product of the
derivatives `φ i ^ (n i)`, where `n i` is the number of indices `j` with `m j = i`. -/
theorem iteratedFDeriv_prod_comp_apply_pi_single {φ : κ → ℝ → ℝ} {k : ℕ}
    (hφ : ∀ i, ContDiff ℝ k (φ i)) (m : Fin k → κ) (y : κ → ℝ) :
    iteratedFDeriv ℝ k (fun y => ∏ i, φ i (y i)) y (fun j => Pi.single (m j) 1) =
      ∏ i, iteratedDeriv (univ.filter fun j => m j = i).card (φ i) (y i) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hF : ContDiff ℝ (k + 1 : ℕ) fun y : κ → ℝ => ∏ i, φ i (y i) :=
      contDiff_prod fun i _ => (hφ i).comp (contDiff_pi.1 contDiff_id i)
    set c : κ → ℕ := fun i => (univ.filter fun j : Fin k => m j.succ = i).card with hc
    have hck (i) : c i ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)
    have hd (i) : Differentiable ℝ (iteratedDeriv (c i) (φ i)) :=
      (hφ i).differentiable_iteratedDeriv _ (by exact_mod_cast Nat.lt_succ_of_le (hck i))
    have hg : (fun z => iteratedFDeriv ℝ k (fun y => ∏ i, φ i (y i)) z
        (fun j => Pi.single (m j.succ) 1)) = fun z => ∏ i, iteratedDeriv (c i) (φ i) (z i) :=
      funext fun z => ih (fun i => (hφ i).of_le (by exact_mod_cast k.le_succ)) _ z
    have hcard (i) : (univ.filter fun j : Fin (k + 1) => m j = i).card =
        c i + if m 0 = i then 1 else 0 := by
      simp only [hc, card_filter, Fin.sum_univ_succ]
      rw [add_comm]
    have hfd : HasFDerivAt (fun z : κ → ℝ => ∏ i, iteratedDeriv (c i) (φ i) (z i))
        (∑ i, (∏ j ∈ univ.erase i, iteratedDeriv (c j) (φ j) (y j)) •
          (deriv (iteratedDeriv (c i) (φ i)) (y i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i)) y :=
      HasFDerivAt.finsetProd fun i _ =>
        HasDerivAt.comp_hasFDerivAt (f := fun z : κ → ℝ => z i) y (hd i (y i)).hasDerivAt
          (hasFDerivAt_apply i y)
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply
      (hF.differentiable_iteratedFDeriv (by exact_mod_cast k.lt_succ_self) y)]
    change fderiv ℝ (fun z => iteratedFDeriv ℝ k (fun y => ∏ i, φ i (y i)) z
      (fun j => Pi.single (m j.succ) 1)) y (Pi.single (m 0) 1) = _
    rw [hg, hfd.fderiv, ← mul_prod_erase univ _ (mem_univ (m 0)), hcard, ite_eq_left rfl,
      iteratedDeriv_succ]
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    rw [mul_comm]
    refine congrArg _ (prod_congr rfl fun i hi => ?_)
    rw [hcard, ite_eq_right (mem_erase.1 hi).1.symm, add_zero]
