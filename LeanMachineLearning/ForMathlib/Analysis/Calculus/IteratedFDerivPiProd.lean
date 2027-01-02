/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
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

/-- **Every choice of orders is a mixed derivative.** For orders `c i` there are `∑ i, c i`
coordinate directions in which the mixed derivative of `y ↦ ∏ i, φ i (y i)` is
`∏ i, φ i ^ (c i)`. -/
theorem exists_forall_iteratedFDeriv_prod_comp_apply_pi_single (c : κ → ℕ) :
    ∃ m : Fin (∑ i, c i) → κ, ∀ φ : κ → ℝ → ℝ, (∀ i, ContDiff ℝ (∑ i, c i : ℕ) (φ i)) → ∀ y,
      iteratedFDeriv ℝ (∑ i, c i) (fun y => ∏ i, φ i (y i)) y (fun j => Pi.single (m j) 1) =
        ∏ i, iteratedDeriv (c i) (φ i) (y i) := by
  have e : Fin (∑ i, c i) ≃ Σ i, Fin (c i) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun j => (e j).1, fun φ hφ y => ?_⟩
  rw [iteratedFDeriv_prod_comp_apply_pi_single hφ]
  refine prod_congr rfl fun i _ => ?_
  have hcard : (univ.filter fun j => (e j).1 = i).card = c i := by
    rw [← Fintype.card_subtype, Fintype.card_congr
      ((e.subtypeEquiv (q := fun s => s.1 = i) fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)),
      Fintype.card_fin]
  rw [hcard]

omit [DecidableEq κ] in
/-- A product of one-variable functions with bounded derivatives has bounded derivatives. -/
theorem exists_forall_norm_iteratedFDeriv_prod_comp_apply_le {φ : κ → ℝ → ℝ} {n : ℕ}
    (hφ : ∀ i, ContDiff ℝ n (φ i))
    (hb : ∀ i, ∀ j ≤ n, ∃ C, ∀ x, |iteratedDeriv j (φ i) x| ≤ C) {j : ℕ} (hj : j ≤ n) :
    ∃ C, ∀ y : κ → ℝ, ‖iteratedFDeriv ℝ j (fun y => ∏ i, φ i (y i)) y‖ ≤ C := by
  classical
  choose C hC using fun i (l : Fin (n + 1)) => hb i l (Nat.le_of_lt_succ l.isLt)
  set B : ℝ := ∑ i, ∑ l, |C i l| with hB
  have hstep (i : κ) (l : ℕ) (hl : l ≤ j) (y : κ → ℝ) :
      ‖iteratedFDeriv ℝ l (fun y : κ → ℝ => φ i (y i)) y‖ ≤ B := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i)
      |>.iteratedFDeriv_comp_right (hφ i) y (i := l) (by exact_mod_cast hl.trans hj)
    refine (le_of_eq (congrArg norm h)).trans ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ∏ _ : Fin l, ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
          simpa using norm_le_pi_norm z i
    refine (mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine ((hC i ⟨l, Nat.lt_succ_of_le (hl.trans hj)⟩ _).trans (le_abs_self _)).trans ?_
    refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun l _ => abs_nonneg (C i l))
      (mem_univ i))
    exact single_le_sum (f := fun l => |C i l|) (fun _ _ => abs_nonneg _) (mem_univ _)
  refine ⟨∑ p ∈ (univ : Finset κ).sym j, ((p : Multiset κ).countPerms : ℝ) * ∏ _i : κ, B,
    fun y => ?_⟩
  refine (norm_iteratedFDeriv_prod_le (u := univ) (f := fun i (y : κ → ℝ) => φ i (y i))
    (N := (n : WithTop ℕ∞)) (fun i _ => (hφ i).comp (contDiff_pi.1 contDiff_id i))
    (by exact_mod_cast hj)).trans (sum_le_sum fun p hp => ?_)
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    (Nat.cast_nonneg _)
  refine hstep i _ ?_ y
  exact (Multiset.count_le_card _ _).trans_eq p.property
