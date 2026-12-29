/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Approximate integration by parts for a random sign

Talagrand, *Spin Glasses*, Section 4.6, (4.198)–(4.200). For a symmetric random sign `η` and a
function `v` with three derivatives on `[-1, 1]`, `E η v(η)` is the Gaussian-like main term
`E v'(η)` up to an error at most `sup ‖v'''‖ / 3`.

* `norm_sub_sub_smul_add_le_of_hasDerivWithinAt`: for `v : ℝ → E` with values in a real normed
  space, three one-sided derivatives on `[-a, a]` and `‖v'''‖ ≤ C` there,
  `‖v a - v (-a) - a • (v' a + v' (-a))‖ ≤ 2 C a³ / 3`; for `a = 1` this is (4.198) with the error
  bound (4.200).
* `norm_integral_units_smul_sub_integral_le`: (4.199)–(4.200), `‖E η v(η) - E v'(η)‖ ≤ C / 3`.

The proof avoids the book's integral formula: `φ x = v x - v (-x) - x • (v' x + v' (-x))` vanishes
at `0` and `‖φ' x‖ = x ‖v'' x - v'' (-x)‖ ≤ 2 C x²`, so `‖φ x‖ ≤ 2 C x³ / 3` by the fencing lemma
`image_norm_le_of_norm_deriv_right_le_deriv_boundary`.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Approximate integration by parts, deterministic form (Talagrand (4.198), (4.200)).** Let
`a ≥ 0` and let `v`, `v'`, `v''` have derivatives `v'`, `v''`, `v'''` within `[-a, a]` at every
point of `[-a, a]`, with `‖v'''‖ ≤ C` there. Then
`‖v a - v (-a) - a • (v' a + v' (-a))‖ ≤ 2 C a³ / 3`. -/
theorem norm_sub_sub_smul_add_le_of_hasDerivWithinAt {v v' v'' v''' : ℝ → E} {a C : ℝ}
    (ha : 0 ≤ a) (hv : ∀ x ∈ Icc (-a) a, HasDerivWithinAt v (v' x) (Icc (-a) a) x)
    (hv' : ∀ x ∈ Icc (-a) a, HasDerivWithinAt v' (v'' x) (Icc (-a) a) x)
    (hv'' : ∀ x ∈ Icc (-a) a, HasDerivWithinAt v'' (v''' x) (Icc (-a) a) x)
    (hC : ∀ x ∈ Icc (-a) a, ‖v''' x‖ ≤ C) :
    ‖v a - v (-a) - a • (v' a + v' (-a))‖ ≤ 2 * C * a ^ 3 / 3 := by
  have hpos : Icc 0 a ⊆ Icc (-a) a := Icc_subset_Icc (by linarith) le_rfl
  have hneg : MapsTo (fun y : ℝ => -y) (Icc 0 a) (Icc (-a) a) := fun y hy =>
    ⟨neg_le_neg hy.2, by linarith [hy.1]⟩
  -- `‖v'' x - v'' (-x)‖ ≤ 2 C x` by the mean value inequality on `[-x, x]`
  have hmv : ∀ x ∈ Icc 0 a, ‖v'' x - v'' (-x)‖ ≤ C * (x - -x) := fun x hx => by
    have hsub : Icc (-x) x ⊆ Icc (-a) a := Icc_subset_Icc (neg_le_neg hx.2) hx.2
    exact norm_image_sub_le_of_norm_deriv_le_segment' (fun y hy => (hv'' y (hsub hy)).mono hsub)
      (fun y hy => hC y (hsub (Ico_subset_Icc_self hy))) x ⟨by linarith [hx.1], le_rfl⟩
  -- the derivative of `φ x = v x - v (-x) - x • (v' x + v' (-x))`
  have hrefl : ∀ {w w' : ℝ → E}, (∀ x ∈ Icc (-a) a, HasDerivWithinAt w (w' x) (Icc (-a) a) x) →
      ∀ x ∈ Icc 0 a, HasDerivWithinAt (fun y => w (-y)) (-w' (-x)) (Icc 0 a) x :=
    fun hw x hx => by
      simpa [Function.comp_def] using
        (hw (-x) (hneg hx)).scomp x (hasDerivAt_neg x).hasDerivWithinAt hneg
  have hφ : ∀ x ∈ Icc 0 a, HasDerivWithinAt (fun x => v x - v (-x) - x • (v' x + v' (-x)))
      (-(x • (v'' x - v'' (-x)))) (Icc 0 a) x := fun x hx => by
    refine ((((hv x (hpos hx)).mono hpos).sub (hrefl hv x hx)).sub
      ((hasDerivWithinAt_id x _).smul (((hv' x (hpos hx)).mono hpos).add
        (hrefl hv' x hx)))).congr_deriv ?_
    simp only [id, one_smul, smul_add, smul_neg, smul_sub, Pi.add_apply]
    abel
  have hB : ∀ x : ℝ, HasDerivAt (fun x => 2 * C * x ^ 3 / 3) (2 * C * x ^ 2) x := fun x => by
    convert ((hasDerivAt_pow 3 x).const_mul (2 * C)).div_const 3 using 1
    push_cast
    ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := a)
    (fun x hx => (hφ x hx).continuousWithinAt)
    (fun x hx => (hφ x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) (by simp) hB (fun x hx => ?_) (right_mem_Icc.2 ha)
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hx.1]
  calc x * ‖v'' x - v'' (-x)‖ ≤ x * (C * (x - -x)) :=
        mul_le_mul_of_nonneg_left (hmv x (Ico_subset_Icc_self hx)) hx.1
    _ = 2 * C * x ^ 2 := by ring

/-- **Approximate integration by parts for a random sign (Talagrand (4.199)–(4.200)).** For a
uniform sign `η`, if `v`, `v'`, `v''` have derivatives `v'`, `v''`, `v'''` within `[-1, 1]` and
`‖v'''‖ ≤ C` there, then `‖E η v(η) - E v'(η)‖ ≤ C / 3`. -/
theorem norm_integral_units_smul_sub_integral_le [CompleteSpace E] {v v' v'' v''' : ℝ → E}
    {C : ℝ} (hv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt v (v' x) (Icc (-1) 1) x)
    (hv' : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt v' (v'' x) (Icc (-1) 1) x)
    (hv'' : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt v'' (v''' x) (Icc (-1) 1) x)
    (hC : ∀ x ∈ Icc (-1 : ℝ) 1, ‖v''' x‖ ≤ C) :
    ‖∫ u, ((u : ℤ) : ℝ) • v ((u : ℤ) : ℝ) ∂(uniformOn (univ : Set ℤˣ)) -
        ∫ u, v' ((u : ℤ) : ℝ) ∂(uniformOn (univ : Set ℤˣ))‖ ≤ C / 3 := by
  have h := norm_sub_sub_smul_add_le_of_hasDerivWithinAt zero_le_one hv hv' hv'' hC
  rw [integral_units_uniformOn_eq, integral_units_uniformOn_eq, ← smul_sub, norm_smul]
  push_cast
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
  rw [one_smul] at h
  norm_num at h ⊢
  linarith
