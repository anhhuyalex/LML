/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The exponential of a matrix involution

If `F * F = 1` then `exp (t F) = cosh t + sinh t F`, and for commuting involutions the product of
these matrices is the exponential of `∑ b, t b • F b`. This turns a product of local Boltzmann
weights into the exponential of a Hamiltonian.

## Main results

* `Matrix.exp_smul_of_mul_self_eq_one`: the exponential of a multiple of an involution.
* `Matrix.prod_cosh_add_sinh_eq_exp_sum`: the product over a list of commuting involutions.
-/

public section

open NormedSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The exponential of a multiple of an involution.** -/
theorem exp_smul_of_mul_self_eq_one {F : Matrix n n ℝ} (hF : F * F = 1) (t : ℝ) :
    exp (t • F) = Real.cosh t • 1 + Real.sinh t • F := by
  refine ext_of_mulVec_single fun i ↦ ?_
  generalize (Pi.single i 1 : n → ℝ) = x
  have heig (s : ℝ) (hs : s * s = 1) :
      exp (t • F) *ᵥ (x + s • F *ᵥ x) = Real.exp (t * s) • (x + s • F *ᵥ x) := by
    rw [Real.exp_eq_exp_ℝ]
    refine exp_mulVec_of_mulVec_eq_smul ?_
    rw [smul_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, hF, one_mulVec, mul_smul, smul_add s,
      smul_smul s s, hs, one_smul, add_comm (s • x)]
  have h1 := heig 1 (one_mul 1)
  have h2 := heig (-1) (by norm_num)
  have hx : x = (2 : ℝ)⁻¹ • ((x + (1 : ℝ) • F *ᵥ x) + (x + (-1 : ℝ) • F *ᵥ x)) := by module
  conv_lhs => rw [hx]
  rw [mulVec_smul, mulVec_add, h1, h2, mul_one, mul_neg_one, add_mulVec, smul_mulVec,
    smul_mulVec, one_mulVec, Real.cosh_eq, Real.sinh_eq]
  module

/-- The product of the weights `cosh (t b) + sinh (t b) F b` of commuting involutions is the
exponential of `∑ b, t b • F b`. -/
theorem prod_cosh_add_sinh_eq_exp_sum {β : Type*} (t : β → ℝ) (F : β → Matrix n n ℝ)
    (hF : ∀ b, F b * F b = 1) (hc : ∀ a b, Commute (F a) (F b)) (l : List β) :
    (l.map fun b ↦ Real.cosh (t b) • (1 : Matrix n n ℝ) + Real.sinh (t b) • F b).prod =
      exp (l.map fun b ↦ t b • F b).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : Commute (t a • F a) (l.map fun b ↦ t b • F b).sum := by
      refine Commute.list_sum_right _ _ fun x hx ↦ ?_
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact ((hc a b).smul_left _).smul_right _
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, exp_add_of_commute _ _ h, ih,
      exp_smul_of_mul_self_eq_one (hF a)]

end Matrix
