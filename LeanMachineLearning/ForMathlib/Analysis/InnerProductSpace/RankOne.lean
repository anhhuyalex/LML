/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Sums of centered rank-one operators

For rows `X i` of a real inner product space `E` and operators `C i`, write
`T_J = ∑ i ∈ J, (rankOne (X i) - C i)` with `rankOne x = (innerSL ℝ x).smulRight x`.

* `inner_apply_sum_rankOne_sub`: `⟪x, T_J x⟫ = ∑ i ∈ J, (⟪X i, x⟫ ^ 2 - ⟪x, C i x⟫)`;
* `inner_sum_rankOne_sub_symm`: `T_J` is symmetric when every `C i` is;
* `sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le`: with `C i = id`, `‖T_J‖ ≤ t` gives
  `∑ i ∈ J, ⟪X i, x⟫² ≤ (|J| + t) ‖x‖²` (and `2 |ι| ‖x‖²` for `t = |ι|`,
  `sum_sq_inner_le_two_mul_card_of_norm_sum_rankOne_sub_id_le`);
* `norm_sum_smul_sq_le_of_sum_sq_inner_le`: the dual bound: if `∑ ⟪X i, x⟫² ≤ A ‖x‖²` and
  `∑ c i² ≤ B`, then `‖∑ c i • X i‖² ≤ B A`.
-/

@[expose] public section

open Module

open scoped RealInnerProductSpace NNReal

/-- **Quadratic form of a sum of centered rank-one operators.** For rows `X i`, operators `C i`
and a finite set `J`,
`⟪x, (∑ i ∈ J, (rankOne (X i) - C i)) x⟫ = ∑ i ∈ J, (⟪X i, x⟫ ^ 2 - ⟪x, C i x⟫)`. -/
theorem inner_apply_sum_rankOne_sub {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (C : ι → E →L[ℝ] E) (J : Finset ι) (x : E) :
    ⟪x, (∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - C i)) x⟫ =
      ∑ i ∈ J, (⟪X i, x⟫ ^ 2 - ⟪x, C i x⟫) := by
  simp only [sum_apply, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sum, inner_sub_right, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm x (X i), sq]

/-- **Symmetry of a sum of centered rank-one operators.** If every `C i` is symmetric, so is
`∑ i ∈ J, (rankOne (X i) - C i)`. -/
theorem inner_sum_rankOne_sub_symm {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (C : ι → E →L[ℝ] E) (hC : ∀ i x y, ⟪x, C i y⟫ = ⟪C i x, y⟫) (J : Finset ι)
    (x y : E) :
    ⟪x, (∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - C i)) y⟫ =
      ⟪(∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - C i)) x, y⟫ := by
  simp only [sum_apply, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sum, sum_inner, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hC i x y]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm x (X i)]
  ring

/-- **Quadratic form bound from an operator-norm bound.** If
`‖∑ i ∈ J, (rankOne (X i) - id)‖ ≤ t`, then `∑ i ∈ J, ⟪X i, x⟫ ^ 2 ≤ (|J| + t) ‖x‖ ^ 2`. -/
theorem sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : ι → E) (J : Finset ι) {t : ℝ}
    (h : ‖∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - ContinuousLinearMap.id ℝ E)‖ ≤ t)
    (x : E) : ∑ i ∈ J, ⟪X i, x⟫ ^ 2 ≤ (J.card + t) * ‖x‖ ^ 2 := by
  set T : E →L[ℝ] E := ∑ i ∈ J, ((innerSL ℝ (X i)).smulRight (X i) - ContinuousLinearMap.id ℝ E)
    with hT
  have hq : ⟪x, T x⟫ = ∑ i ∈ J, ⟪X i, x⟫ ^ 2 - J.card * ‖x‖ ^ 2 := by
    rw [hT, inner_apply_sum_rankOne_sub]
    simp [Finset.sum_sub_distrib]
  have h1 : ⟪x, T x⟫ ≤ t * ‖x‖ ^ 2 :=
    calc ⟪x, T x⟫ ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
      _ ≤ ‖x‖ * (t * ‖x‖) := by gcongr
      _ = t * ‖x‖ ^ 2 := by ring
  nlinarith

/-- **The Gram form is at most `2 N ‖x‖²` once the operator norm is at most `N`.** Over all of a
finite index type `ι` with `N = |ι|`, `‖∑ i, (rankOne (X i) - id)‖ ≤ N` gives
`∑ i, ⟪X i, x⟫ ^ 2 ≤ 2 N ‖x‖ ^ 2`. -/
theorem sum_sq_inner_le_two_mul_card_of_norm_sum_rankOne_sub_id_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E)
    (h : ‖∑ i, ((innerSL ℝ (X i)).smulRight (X i) - ContinuousLinearMap.id ℝ E)‖ ≤
      Fintype.card ι) (x : E) :
    ∑ i, ⟪X i, x⟫ ^ 2 ≤ 2 * Fintype.card ι * ‖x‖ ^ 2 := by
  have := sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le X Finset.univ h x
  rw [Finset.card_univ] at this
  linarith

/-- **Norm bound for a linear combination of rows.** If `∑ i, c i ^ 2 ≤ B` and
`∑ i, ⟪X i, x⟫ ^ 2 ≤ A * ‖x‖ ^ 2` for all `x`, with `0 ≤ A`, then `‖∑ i, c i • X i‖ ^ 2 ≤ B * A`. -/
theorem norm_sum_smul_sq_le_of_sum_sq_inner_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : ι → E) (c : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hc : ∑ i, c i ^ 2 ≤ B) (hX : ∀ x : E, ∑ i, ⟪X i, x⟫ ^ 2 ≤ A * ‖x‖ ^ 2) :
    ‖∑ i, c i • X i‖ ^ 2 ≤ B * A := by
  set w : E := ∑ i, c i • X i with hw
  rcases (sq_nonneg ‖w‖).eq_or_lt with hw0 | hwpos
  · rw [← hw0]
    exact mul_nonneg ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hc) hA
  · have hinner : ‖w‖ ^ 2 = ∑ i, c i * ⟪X i, w⟫ := by
      calc ‖w‖ ^ 2 = ⟪w, w⟫ := (real_inner_self_eq_norm_sq w).symm
        _ = ∑ i, c i * ⟪X i, w⟫ := by
            rw [hw, sum_inner]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [real_inner_smul_left]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) c fun i => ⟪X i, w⟫
    have hsq : (‖w‖ ^ 2) ^ 2 ≤ B * (A * ‖w‖ ^ 2) := by
      rw [← hinner] at hcs
      exact hcs.trans (mul_le_mul hc (hX w) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hc))
    have hsq' : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ B * A * ‖w‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right hsq' hwpos
