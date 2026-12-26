/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul

/-!
# Coefficient vectors of a weighted linear field with one shared Gaussian

The field `x ↦ ∑ i, w (inl i) (s i x i)` and the constant field `c w (inr ())` are written as
dot products `X x ⬝ᵥ w` and `Y ⬝ᵥ w` in a common Gaussian vector `w : ι ⊕ Unit → ℝ`. The two
coefficient vectors are orthogonal, which Gaussian integration by parts along a square-root
path uses.
-/

@[expose] public section

open scoped Matrix

/-- Coefficient vectors, their covariances, measurability and growth. -/
theorem exists_weighted_field_coefficients {ι : Type*} [Fintype ι] (s : ι → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hs : ∀ i, |s i| ≤ L) (c : ℝ) :
    ∃ (X : EuclideanSpace ℝ ι → ι ⊕ Unit → ℝ) (Y : ι ⊕ Unit → ℝ),
      (∀ x w, X x ⬝ᵥ w = ∑ i, w (Sum.inl i) * (s i * x i)) ∧
      (∀ w, Y ⬝ᵥ w = c * w (Sum.inr ())) ∧
      (∀ x, X x ⬝ᵥ Y = 0) ∧ Y ⬝ᵥ Y = c * c ∧
      (∀ x y, X x ⬝ᵥ X y = ∑ i, s i ^ 2 * (x i * y i)) ∧
      (∀ k, Measurable fun x => X x k) ∧ (∀ k x, |X x k| ≤ L * (1 + ‖x‖)) ∧
      X = (fun x => Sum.elim (fun i => s i * x i) (0 : Unit → ℝ)) ∧
      Y = Sum.elim (0 : ι → ℝ) (fun _ : Unit => c) := by
  refine ⟨fun x => Sum.elim (fun i => s i * x i) 0, Sum.elim 0 fun _ => c,
    fun x w => ?_, fun w => ?_, fun x => ?_, ?_, fun x y => ?_, fun k => ?_, fun k x => ?_,
    rfl, rfl⟩
  · simp [dotProduct, Fintype.sum_sum_type, mul_comm]
  · simp [dotProduct, Fintype.sum_sum_type]
  · simp [dotProduct, Fintype.sum_sum_type]
  · simp [dotProduct, Fintype.sum_sum_type]
  · simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  · cases k with
    | inl i =>
      exact ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable).const_mul _
    | inr _ => exact measurable_const
  · cases k with
    | inl i =>
      have h : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      simpa only [Sum.elim_inl] using
        abs_mul_le_mul_of_abs_le (hs i) (h.trans (le_add_of_nonneg_left zero_le_one))
    | inr _ =>
      simp only [Sum.elim_inr, Pi.zero_apply, abs_zero]
      positivity
