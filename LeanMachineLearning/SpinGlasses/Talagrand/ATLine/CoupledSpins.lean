/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.SpinGlasses.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The free energy of two coupled spins

`pairLogCosh lam x y` is the logarithm of the partition function of two spins `ε₁, ε₂ = ±1` in the
fields `x` and `y` with the coupling `lam`. It replaces `log 2 cosh` in the replica symmetry
breaking bounds for two copies of a mean field model whose overlap has a Lagrange multiplier `lam`.

## Main declarations

* `SpinGlasses.pairLogCosh`: the free energy, in a form with hyperbolic functions.
* `SpinGlasses.abs_pairLogCosh_sub_le`: it is 1-Lipschitz in each field.
* `SpinGlasses.sum_sum_exp_pair_field`: the sum over two coupled spin configurations is a product
  over the sites.
-/

@[expose] public section

open scoped NNReal

namespace SpinGlasses

/-- **The free energy of two coupled spins:** the logarithm of
`∑ exp (ε₁ x + ε₂ y + lam ε₁ ε₂)` over `ε₁, ε₂ = ±1`. -/
noncomputable def pairLogCosh (lam x y : ℝ) : ℝ :=
  Real.log (4 * (Real.cosh x * Real.cosh y * Real.cosh lam +
    Real.sinh x * Real.sinh y * Real.sinh lam))

/-- The defining formula of `pairLogCosh`, for rewriting. -/
theorem pairLogCosh_def (lam x y : ℝ) :
    pairLogCosh lam x y = Real.log (4 * (Real.cosh x * Real.cosh y * Real.cosh lam +
      Real.sinh x * Real.sinh y * Real.sinh lam)) := rfl

private theorem four_mul_eq (lam x y : ℝ) :
    4 * (Real.cosh x * Real.cosh y * Real.cosh lam + Real.sinh x * Real.sinh y * Real.sinh lam) =
      Real.exp (x + y + lam) + Real.exp (x - y - lam) + Real.exp (-x + y - lam) +
        Real.exp (-x - y + lam) := by
  simp only [Real.cosh_eq, Real.sinh_eq, sub_eq_add_neg, Real.exp_add]
  ring

/-- The exponential of `pairLogCosh` is the partition function. -/
theorem exp_pairLogCosh (lam x y : ℝ) :
    Real.exp (pairLogCosh lam x y) = 4 * (Real.cosh x * Real.cosh y * Real.cosh lam +
      Real.sinh x * Real.sinh y * Real.sinh lam) := by
  rw [pairLogCosh_def, Real.exp_log (by rw [four_mul_eq]; positivity)]

/-- The exponential of `pairLogCosh`, with the coupling separated. -/
theorem exp_pairLogCosh_eq_mul (lam x y : ℝ) :
    Real.exp (pairLogCosh lam x y) = Real.exp (pairLogCosh 0 x y) *
      (Real.cosh lam + Real.tanh x * Real.tanh y * Real.sinh lam) := by
  have hx := (Real.cosh_pos x).ne'
  have hy := (Real.cosh_pos y).ne'
  simp only [exp_pairLogCosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_zero, Real.sinh_zero]
  field_simp
  ring

/-- Without a coupling the free energies of the two spins are added. -/
theorem pairLogCosh_zero (x y : ℝ) :
    pairLogCosh 0 x y = 2 * Real.log 2 + Real.log (Real.cosh x) + Real.log (Real.cosh y) := by
  have hx := (Real.cosh_pos x).ne'
  have hy := (Real.cosh_pos y).ne'
  simp only [pairLogCosh_def, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, add_zero]
  rw [Real.log_mul (by norm_num) (mul_ne_zero hx hy), Real.log_mul hx hy,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- The free energy of two spins is nonnegative. -/
theorem pairLogCosh_nonneg (lam x y : ℝ) : 0 ≤ pairLogCosh lam x y := by
  refine Real.log_nonneg ?_
  rw [four_mul_eq]
  have h (t : ℝ) := Real.exp_pos t
  have h1 {t : ℝ} (ht : 0 ≤ t) := Real.one_le_exp ht
  rcases le_total 0 lam with hl | hl
  · rcases le_total 0 (x + y) with hx | hx
    · linarith [h1 (add_nonneg hx hl), h (x - y - lam), h (-x + y - lam), h (-x - y + lam)]
    · linarith [h1 (by linarith : 0 ≤ -x - y + lam), h (x + y + lam), h (x - y - lam),
        h (-x + y - lam)]
  · rcases le_total 0 (x - y) with hx | hx
    · linarith [h1 (by linarith : 0 ≤ x - y - lam), h (x + y + lam), h (-x + y - lam),
        h (-x - y + lam)]
    · linarith [h1 (by linarith : 0 ≤ -x + y - lam), h (x + y + lam), h (x - y - lam),
        h (-x - y + lam)]

/-- The free energy of two spins is 1-Lipschitz in each of the two fields. -/
theorem abs_pairLogCosh_sub_le (lam x y x' y' : ℝ) :
    |pairLogCosh lam x y - pairLogCosh lam x' y'| ≤ |x - x'| + |y - y'| := by
  have key (x y x' y' : ℝ) :
      pairLogCosh lam x y ≤ |x - x'| + |y - y'| + pairLogCosh lam x' y' := by
    rw [← Real.exp_le_exp, Real.exp_add]
    simp only [exp_pairLogCosh, four_mul_eq, mul_add (Real.exp _), ← Real.exp_add]
    have hx := abs_le.1 (le_refl |x - x'|)
    have hy := abs_le.1 (le_refl |y - y'|)
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_ <;>
      exact Real.exp_le_exp.2 (by linarith)
  rw [abs_sub_le_iff]
  have h := key x' y' x y
  rw [abs_sub_comm x', abs_sub_comm y'] at h
  constructor <;> linarith [key x y x' y']

/-- The free energy of two spins is Lipschitz along every line. -/
theorem lipschitzWith_pairLogCosh_add (lam x y e : ℝ) :
    LipschitzWith (1 + Real.nnabs e) fun g => pairLogCosh lam (x + g) (y + e * g) :=
  LipschitzWith.of_dist_le_mul fun g g' => by
    rw [Real.dist_eq, Real.dist_eq]
    refine (abs_pairLogCosh_sub_le _ _ _ _ _).trans_eq ?_
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    push_cast [Real.coe_nnabs]
    ring

/-- **The sum over two coupled spin configurations** is a product over the sites. -/
theorem sum_sum_exp_pair_field {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ℝ) (x y : ι → ℝ) :
    ∑ p : (ι → ℤˣ) × (ι → ℤˣ), Real.exp (∑ k, (((p.1 k : ℤ) : ℝ) * x k + ((p.2 k : ℤ) : ℝ) * y k +
        lam * (((p.1 k : ℤ) : ℝ) * ((p.2 k : ℤ) : ℝ)))) =
      Real.exp (∑ k, pairLogCosh lam (x k) (y k)) := by
  rw [Fintype.sum_prod_type]
  have h1 (σ : ι → ℤˣ) : ∑ τ : ι → ℤˣ, Real.exp (∑ k, (((σ k : ℤ) : ℝ) * x k +
      ((τ k : ℤ) : ℝ) * y k + lam * (((σ k : ℤ) : ℝ) * ((τ k : ℤ) : ℝ)))) =
      ∏ k, Real.exp (((σ k : ℤ) : ℝ) * x k) * (2 * Real.cosh (y k + lam * ((σ k : ℤ) : ℝ))) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.sum_exp_sum_units_mul_eq_prod,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Real.exp_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Real.exp_sum]
  refine (Fintype.prod_sum fun k (s : ℤˣ) => Real.exp (((s : ℤ) : ℝ) * x k) *
    (2 * Real.cosh (y k + lam * ((s : ℤ) : ℝ)))).symm.trans (Finset.prod_congr rfl fun k _ => ?_)
  rw [exp_pairLogCosh, four_mul_eq]
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    Real.cosh_eq]
  simp only [sub_eq_add_neg, neg_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, Real.exp_add]
  ring

end SpinGlasses
