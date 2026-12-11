/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductPerturbation

/-!
# Lipschitz constant of an overlap-type average

For `f_l` bounded by `D` and `D`-Lipschitz on `ℝ`, the average `R x = N⁻¹ ∑_i ∏_l f_l (x i l)`
of a product over replicas (Talagrand's (6.180)) is `D ^ n √(n / N)`-Lipschitz for the Euclidean
norm on `ℝ^{N × n}` (`abs_overlap_sub_le_mul_norm`; (6.183)), and `ℓ¹`-Lipschitz with constant
`N⁻¹ D ^ n` (`abs_overlap_sub_le`). The Euclidean estimate uses
`sum_abs_le_sqrt_card_mul_norm`: `‖x‖₁ ≤ √card ‖x‖₂`.
-/

@[expose] public section

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Lipschitz estimate for an overlap-type average** (Talagrand (6.183)). -/
theorem abs_overlap_sub_le (f : κ → ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ l x, |f l x| ≤ D) (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|) (x y : ι × κ → ℝ) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (x (i, l)) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (y (i, l))| ≤
      (Fintype.card ι : ℝ)⁻¹ * D ^ Fintype.card κ * ∑ z, |x z - y z| := by
  have hN : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hi : ∀ i : ι, |∏ l, f l (x (i, l)) - ∏ l, f l (y (i, l))| ≤
      D ^ Fintype.card κ * ∑ l, |x (i, l) - y (i, l)| := fun i => by
    refine (Finset.abs_prod_sub_prod_le_pow_mul_sum (fun l _ => hb l _)
      (fun l _ => hb l _)).trans ?_
    rw [card_univ]
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
      simp
    · have hp : D ^ (Fintype.card κ - 1) * D = D ^ Fintype.card κ := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      calc D ^ (Fintype.card κ - 1) * ∑ l, |f l (x (i, l)) - f l (y (i, l))|
          ≤ D ^ (Fintype.card κ - 1) * ∑ l, D * |x (i, l) - y (i, l)| :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => hL l _ _) (pow_nonneg hD _)
        _ = D ^ Fintype.card κ * ∑ l, |x (i, l) - y (i, l)| := by
            rw [← mul_sum, ← mul_assoc, hp]
  rw [← mul_sub, abs_mul, abs_of_nonneg hN, ← sum_sub_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hN
  calc ∑ i, |∏ l, f l (x (i, l)) - ∏ l, f l (y (i, l))|
      ≤ ∑ i, D ^ Fintype.card κ * ∑ l, |x (i, l) - y (i, l)| := sum_le_sum fun i _ => hi i
    _ = D ^ Fintype.card κ * ∑ z, |x z - y z| := by
        rw [← mul_sum, Fintype.sum_prod_type]

/-- The `ℓ¹` norm is at most `√(card)` times the Euclidean norm. -/
theorem sum_abs_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ∑ z, |x z| ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun z => |x z|
  simpa [sq_abs, card_univ, Real.norm_eq_abs] using h

/-- **Lipschitz constant of an overlap-type average for the Euclidean norm** (Talagrand (6.183)):
`R x = N⁻¹ ∑_i ∏_l f_l (x i l)` with `|f_l| ≤ D` and `f_l` `D`-Lipschitz is
`D ^ n √(n / N)`-Lipschitz on `ℝ^{N × n}`. -/
theorem abs_overlap_sub_le_mul_norm (f : κ → ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ l x, |f l x| ≤ D) (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|)
    (x y : EuclideanSpace ℝ (ι × κ)) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (x (i, l)) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (y (i, l))| ≤
      D ^ Fintype.card κ * Real.sqrt ((Fintype.card κ : ℝ) / Fintype.card ι) * ‖x - y‖ := by
  refine (abs_overlap_sub_le f hD hb hL x y).trans ?_
  have h := sum_abs_le_sqrt_card_mul_norm (x - y)
  simp only [PiLp.sub_apply] at h
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hpos
  have e : (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (Fintype.card (ι × κ)) =
      Real.sqrt ((Fintype.card κ : ℝ) / Fintype.card ι) := by
    set a : ℝ := Real.sqrt (Fintype.card ι) with ha
    have ha0 : 0 < a := Real.sqrt_pos.2 hN
    have ha2 : a ^ 2 = Fintype.card ι := Real.sq_sqrt hN.le
    rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul hN.le, Real.sqrt_div' _ hN.le, ← ha,
      ← ha2]
    field_simp
  calc (Fintype.card ι : ℝ)⁻¹ * D ^ Fintype.card κ * ∑ z, |x z - y z|
      ≤ (Fintype.card ι : ℝ)⁻¹ * D ^ Fintype.card κ *
        (Real.sqrt (Fintype.card (ι × κ)) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← e]; ring
