/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.MulTranspose
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Geometry of matrix overlaps for bounded vector spins

These deterministic bounds supply the dimension dependence in Talagrand Section 1.12: the full and
cavity overlap matrices satisfy Eq. (1.382), and the coordinates of spins in a ball are bounded.
The model-free Frobenius bounds they use are `Matrix.sum_sq_const_mul_sum_mul_le` and
`Matrix.abs_sum_sum_mul_mul_le` (`ForMathlib/LinearAlgebra/Matrix/MulTranspose.lean`).
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix
namespace SpinGlasses

/-- Full overlaps of spins in the radius-`sqrt d` ball satisfy Eq. (1.382).
The statement also covers an empty system, where the normalized overlap is zero. -/
theorem sum_sq_sk_vector_overlap_le (N d : ℕ) (σ τ : Fin N → Fin d → ℝ)
    (hσ : ∀ i, ∑ u, σ i u ^ 2 ≤ d) (hτ : ∀ i, ∑ u, τ i u ^ 2 ≤ d) :
    (∑ u, ∑ v, ((N : ℝ)⁻¹ * ∑ i, σ i u * τ i v) ^ 2) ≤ (d : ℝ) ^ 2 := by
  have hmass : (N : ℝ)⁻¹ * Fintype.card (Fin N) ≤ 1 := by
    simp only [Fintype.card_fin]
    by_cases hN : N = 0
    · simp [hN]
    · rw [inv_mul_cancel₀ (by exact_mod_cast hN)]
  have h := Matrix.sum_sq_const_mul_sum_mul_le σ τ (N : ℝ)⁻¹ (Nat.cast_nonneg _) hσ hτ
  refine h.trans ?_
  calc ((N : ℝ)⁻¹ * Fintype.card (Fin N)) ^ 2 * ((d : ℝ) * d)
      ≤ 1 ^ 2 * ((d : ℝ) * d) := by
        have : 0 ≤ (N : ℝ)⁻¹ * Fintype.card (Fin N) := by positivity
        gcongr
    _ = (d : ℝ) ^ 2 := by ring

/-- Cavity overlaps have the same Frobenius bound despite omitting the last spin. -/
theorem sum_sq_sk_vector_trunc_overlap_le (N d : ℕ) (σ τ : Fin N → Fin d → ℝ)
    (hσ : ∀ i, ∑ u, σ i u ^ 2 ≤ d) (hτ : ∀ i, ∑ u, τ i u ^ 2 ≤ d) :
    (∑ u, ∑ v, ((N + 1 : ℝ)⁻¹ * ∑ i, σ i u * τ i v) ^ 2) ≤ (d : ℝ) ^ 2 := by
  have hmass : (N + 1 : ℝ)⁻¹ * Fintype.card (Fin N) ≤ 1 := by
    rw [Fintype.card_fin, inv_mul_eq_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  have h := Matrix.sum_sq_const_mul_sum_mul_le σ τ (N + 1 : ℝ)⁻¹ (Nat.cast_nonneg _) hσ hτ
  refine h.trans ?_
  calc ((N + 1 : ℝ)⁻¹ * Fintype.card (Fin N)) ^ 2 * ((d : ℝ) * d)
      ≤ 1 ^ 2 * ((d : ℝ) * d) := by
        have : 0 ≤ (N + 1 : ℝ)⁻¹ * Fintype.card (Fin N) := by positivity
        gcongr
    _ = (d : ℝ) ^ 2 := by ring

section SpinBounds

variable {α D : Type*} [Fintype D] {r : ℝ} (ξ : α → D → ℝ)
  (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r)
include hbound

/-- Each coordinate of a spin of squared radius at most `r` is at most `√r` in absolute value. -/
theorem abs_spin_le (a : α) (u : D) : |ξ a u| ≤ Real.sqrt r := by
  refine Real.abs_le_sqrt ?_
  exact (Finset.single_le_sum (f := fun u => ξ a u ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ u)).trans (hbound a)

/-- The matrix `ξ a u ξ b v` of two spins of squared radius at most `r` has squared Frobenius norm
at most `r²`. -/
theorem sum_sum_sq_spin_mul_le (a b : α) : ∑ u, ∑ v, (ξ a u * ξ b v) ^ 2 ≤ r ^ 2 := by
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq r]
  exact mul_le_mul (hbound a) (hbound b) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hbound a))

/-- Products of coordinates of two spins of squared radius at most `r` are at most `r`. -/
theorem abs_spin_mul_le (a b : α) (u v : D) : |ξ a u * ξ b v| ≤ r := by
  rw [abs_mul]
  calc |ξ a u| * |ξ b v| ≤ Real.sqrt r * Real.sqrt r :=
        mul_le_mul (abs_spin_le ξ hbound a u) (abs_spin_le ξ hbound b v) (abs_nonneg _)
          (Real.sqrt_nonneg _)
    _ = r := Real.mul_self_sqrt ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hbound a))

/-- The scalar product of two spins of squared radius at most `r` is at most `r`. -/
theorem abs_sum_spin_mul_spin_le (a b : α) : |∑ u, ξ a u * ξ b u| ≤ r := by
  have hr : 0 ≤ r := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hbound a)
  refine abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) hr
  rw [sq r]
  exact mul_le_mul (hbound a) (hbound b) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hr

/-- **Cauchy--Schwarz in the spins**: the contraction of a matrix `Δ` against two spins of squared
radius at most `r` is at most `r ‖Δ‖_F`. -/
theorem abs_sum_sum_spin_mul_le_sqrt (a b : α) (Δ : D → D → ℝ) :
    |∑ u, ∑ v, ξ a u * ξ b v * Δ u v| ≤ r * √(∑ u, ∑ v, Δ u v ^ 2) := by
  have hr : 0 ≤ r := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hbound a)
  rw [← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg _), sq r]
  refine Real.abs_le_sqrt ((Matrix.sq_sum_mul_mul_le (ξ a) (ξ b) Δ).trans ?_)
  gcongr
  exacts [hbound a, hbound b]

/-- A double sum of spin products against a coefficient matrix `c` is at most `r ∑∑ |c|`. -/
theorem abs_double_sum_spin_mul_le (a b : α) (c : D → D → ℝ) :
    |∑ w, ∑ w', ξ a w * ξ b w' * c w w'| ≤ ∑ w, ∑ w', r * |c w w'| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w' _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_spin_mul_le ξ hbound a b w w') (abs_nonneg _)

omit hbound in
/-- A double sum of products of two spins against a coefficient matrix is measurable in the pair
of spins. -/
theorem measurable_double_sum_spin_mul [MeasurableSpace α]
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (c : D → D → ℝ) :
    Measurable (fun p : α × α => ∑ w, ∑ w', ξ p.1 w * ξ p.2 w' * c w w') :=
  Finset.measurable_sum _ fun w _ => Finset.measurable_sum _ fun w' _ =>
    (((hξ w).comp measurable_fst).mul ((hξ w').comp measurable_snd)).mul_const _

omit hbound in
/-- The bilinear form of a symmetric matrix `c Δ` in two spins is symmetric in the spins. -/
theorem mul_double_sum_spin_mul_comm {c : ℝ} {Δ : D → D → ℝ} (hΔ : ∀ u v, c * Δ u v = c * Δ v u)
    (a b : α) :
    c * ∑ u, ∑ v, ξ a u * ξ b v * Δ u v = c * ∑ u, ∑ v, ξ b u * ξ a v * Δ u v := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    linear_combination ξ a v * ξ b u * hΔ v u

omit hbound in
/-- The quadratic form of a matrix `Δ₁` in one spin is that of `Δ` plus the correction by
`Δ₁ - Δ`, written as one sum over the pairs of coordinates. -/
theorem mul_double_sum_spin_mul_eq_add (c : ℝ) (Δ Δ₁ : D → D → ℝ) (a : α) :
    c * ∑ u, ∑ v, ξ a u * ξ a v * Δ₁ u v = c * ∑ u, ∑ v, ξ a u * ξ a v * Δ u v +
      ∑ j : D × D, c * (Δ₁ j.1 j.2 - Δ j.1 j.2) * (ξ a j.1 * ξ a j.2) := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

end SpinBounds

end SpinGlasses
