/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.LineDeriv
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional derivatives of the Hubbard--Stratonovitch exponent

Talagrand, Section 4.2, (4.36) and (4.42). For finitely many rows `η i` in a real inner product
space `E`, a field `h`, and constants `β` and `a`, put
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - a / 2 * ‖z‖ ^ 2`. In the Hopfield model `a = β N`.
No finite dimension, sign condition on `β`, or distribution of the rows is used.

* `SpinGlasses.hasDerivAt_sum_log_cosh_sub_sq_norm_line`: the first derivative along a line.
* `SpinGlasses.hasDerivAt_deriv_sum_log_cosh_sub_sq_norm_line`: the second derivative along a
  line, `∑ i, β ^ 2 ⟪η i, v⟫ ^ 2 (1 - tanh ^ 2 (β ⟪η i, z⟫ + h i)) - a ‖v‖ ^ 2`.
* `SpinGlasses.concaveOn_sum_log_cosh_sub_sq_norm`: `ψ` is concave on a convex set where the
  quadratic form `∑ i, β ^ 2 (1 - tanh ^ 2 (β ⟪η i, z⟫ + h i)) ⟪η i, v⟫ ^ 2` is at most
  `a ‖v‖ ^ 2`. Since `ψ + (D / 2) ‖z‖ ^ 2` is the same expression with `a - D`, this also gives
  concavity with a margin.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product with a line is affine in the parameter. -/
private theorem inner_add_smul_eq (η z v : E) (s : ℝ) :
    ⟪η, z + s • v⟫ = ⟪η, z⟫ + s * ⟪η, v⟫ := by
  rw [inner_add_right, inner_smul_right]

private theorem hasDerivAt_affine_line (η : E) (β : ℝ) (h : ℝ) (z v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => β * ⟪η, z + s • v⟫ + h) (β * ⟪η, v⟫) t := by
  simp only [inner_add_smul_eq]
  have := (((hasDerivAt_id t).mul_const ⟪η, v⟫).const_add ⟪η, z⟫).const_mul β |>.add_const h
  simpa using this

private theorem hasDerivAt_line (z v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

/-- **First derivative along a line.** -/
theorem hasDerivAt_sum_log_cosh_sub_sq_norm_line (η : ι → E) (β a : ℝ) (h : ι → ℝ) (z v : E)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i, Real.log (Real.cosh (β * ⟪η i, z + s • v⟫ + h i)) -
        a / 2 * ‖z + s • v‖ ^ 2)
      (∑ i, β * ⟪η i, v⟫ * Real.tanh (β * ⟪η i, z + t • v⟫ + h i) - a * ⟪z + t • v, v⟫) t := by
  have hlin := fun i => hasDerivAt_affine_line (η i) β (h i) z v t
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (Real.hasDerivAt_log_cosh (β * ⟪η i, z + t • v⟫ + h i)).comp t (hlin i)
  have hnorm := (hasDerivAt_line z v t).norm_sq
  convert hsum.sub (hnorm.const_mul (a / 2)) using 1
  · ext s; simp
  · rw [Finset.sum_congr rfl fun i _ => mul_comm (β * ⟪η i, v⟫) (Real.tanh _)]
    ring

/-- **Second derivative along a line.** The derivative of the first derivative of
`hasDerivAt_sum_log_cosh_sub_sq_norm_line`. -/
theorem hasDerivAt_deriv_sum_log_cosh_sub_sq_norm_line (η : ι → E) (β a : ℝ) (h : ι → ℝ)
    (z v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i, β * ⟪η i, v⟫ * Real.tanh (β * ⟪η i, z + s • v⟫ + h i) -
        a * ⟪z + s • v, v⟫)
      (∑ i, β ^ 2 * ⟪η i, v⟫ ^ 2 * (1 - Real.tanh (β * ⟪η i, z + t • v⟫ + h i) ^ 2) -
        a * ‖v‖ ^ 2) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((Real.hasDerivAt_tanh_one_sub_sq (β * ⟪η i, z + t • v⟫ + h i)).comp t
      (hasDerivAt_affine_line (η i) β (h i) z v t)).const_mul (β * ⟪η i, v⟫)
  have hinner := (HasDerivAt.inner ℝ (hasDerivAt_line z v t) (hasDerivAt_const t v)).const_mul a
  convert hsum.sub hinner using 1
  · ext s; simp
  · simp only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **Concavity of the exponent (4.36), (4.42).** The function
`z ↦ ∑ i, log cosh (β ⟪η i, z⟫ + h i) - a / 2 * ‖z‖ ^ 2` is concave on a convex set `C` as soon as
`∑ i, β ^ 2 ⟪η i, v⟫ ^ 2 (1 - tanh ^ 2 (β ⟪η i, z⟫ + h i)) ≤ a ‖v‖ ^ 2` for `z ∈ C` and all
directions `v`. -/
theorem concaveOn_sum_log_cosh_sub_sq_norm (η : ι → E) (β a : ℝ) (h : ι → ℝ) {C : Set E}
    (hC : Convex ℝ C)
    (hcurv : ∀ z ∈ C, ∀ v : E, ∑ i, β ^ 2 * ⟪η i, v⟫ ^ 2 *
      (1 - Real.tanh (β * ⟪η i, z⟫ + h i) ^ 2) ≤ a * ‖v‖ ^ 2) :
    ConcaveOn ℝ C fun z => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - a / 2 * ‖z‖ ^ 2 :=
  concaveOn_of_hasDerivAt_line_nonpos hC
    (d₁ := fun z v => ∑ i, β * ⟪η i, v⟫ * Real.tanh (β * ⟪η i, z⟫ + h i) - a * ⟪z, v⟫)
    (d₂ := fun z v => ∑ i, β ^ 2 * ⟪η i, v⟫ ^ 2 * (1 - Real.tanh (β * ⟪η i, z⟫ + h i) ^ 2) -
      a * ‖v‖ ^ 2)
    (fun z v t => hasDerivAt_sum_log_cosh_sub_sq_norm_line η β a h z v t)
    (fun z v t => hasDerivAt_deriv_sum_log_cosh_sub_sq_norm_line η β a h z v t)
    fun z hz v => sub_nonpos.2 (hcurv z hz v)

end SpinGlasses
