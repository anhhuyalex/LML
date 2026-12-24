/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.RankOne
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The quadratic form of a bounded operator near a point

For a continuous linear map `T` on a real inner product space with `‖T‖ ≤ θ`, the quadratic form
`z ↦ ⟪z, T z⟫` moves away from its value at `c` by at most `θ (2 ‖c‖ ‖z - c‖ + ‖z - c‖²)`.

* `real_inner_apply_self_le_of_opNorm_le`: the upper bound.
* `sum_sq_inner_sub_le_of_opNorm_le`: the case `T = ∑ i, (rankOne (X i) - id)`, where the quadratic
  form is `∑ i, ⟪X i, z⟫² - |ι| ‖z‖²`.
* `ContinuousLinearMap.norm_adjoint_apply_le_of_opNorm_le_one`: the adjoint of a contraction is a
  contraction.
* `ContinuousLinearMap.adjoint_apply_eq_self_of_opNorm_le_one`: a fixed vector of a contraction is
  fixed by the adjoint.
* `sum_sq_inner_map_le`: a bound `∑ i, ⟪X i, v⟫² ≤ Λ ‖v‖²` passes to the vectors `A (X i)` for
  `‖A‖ ≤ 1`.
-/

@[expose] public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The quadratic form near a point.** If `‖T‖ ≤ θ`, then
`⟪z, T z⟫ ≤ ⟪c, T c⟫ + θ (2 ‖c‖ ‖z - c‖ + ‖z - c‖²)`, by expanding `z = c + (z - c)` and bounding
each cross term by `θ ‖x‖ ‖y‖`. -/
theorem real_inner_apply_self_le_of_opNorm_le (T : E →L[ℝ] E) {θ : ℝ} (hT : ‖T‖ ≤ θ) (c z : E) :
    ⟪z, T z⟫ ≤ ⟪c, T c⟫ + θ * (2 * ‖c‖ * ‖z - c‖ + ‖z - c‖ ^ 2) := by
  have hexp : ⟪z, T z⟫ = ⟪c, T c⟫ + ⟪c, T (z - c)⟫ + ⟪z - c, T c⟫ + ⟪z - c, T (z - c)⟫ := by
    conv_lhs => rw [show z = c + (z - c) by abel]
    simp only [map_add, inner_add_left, inner_add_right]
    ring
  have hb : ∀ x y : E, ⟪x, T y⟫ ≤ θ * (‖x‖ * ‖y‖) := fun x y =>
    (real_inner_le_norm _ _).trans <| by
      calc ‖x‖ * ‖T y‖ ≤ ‖x‖ * (θ * ‖y‖) := mul_le_mul_of_nonneg_left
            ((T.le_opNorm y).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)
        _ = θ * (‖x‖ * ‖y‖) := by ring
  rw [hexp]
  have h1 := hb c (z - c)
  have h2 := hb (z - c) c
  have h3 := hb (z - c) (z - c)
  nlinarith [h1, h2, h3]

/-- **The excess of the Gram form near a point.** Let `‖∑ i, (rankOne (X i) - id)‖ ≤ θ` and let `c`
be a point with `∑ i, ⟪X i, c⟫² ≤ |ι| ‖c‖²`. For `‖z - c‖ ≤ ρ`,
`∑ i, ⟪X i, z⟫² - |ι| ‖z‖² ≤ θ (2 ‖c‖ ρ + ρ²)`. -/
theorem sum_sq_inner_sub_le_of_opNorm_le {ι : Type*} [Fintype ι] (X : ι → E) {θ ρ : ℝ} {c z : E}
    (hX : ‖∑ i, ((innerSL ℝ (X i)).smulRight (X i) - ContinuousLinearMap.id ℝ E)‖ ≤ θ)
    (hc : ∑ i, ⟪X i, c⟫ ^ 2 ≤ Fintype.card ι * ‖c‖ ^ 2) (hz : ‖z - c‖ ≤ ρ) :
    ∑ i, ⟪X i, z⟫ ^ 2 - Fintype.card ι * ‖z‖ ^ 2 ≤ θ * (2 * ‖c‖ * ρ + ρ ^ 2) := by
  have hq : ∀ x : E, ⟪x, (∑ i, ((innerSL ℝ (X i)).smulRight (X i) -
      ContinuousLinearMap.id ℝ E)) x⟫ = ∑ i, ⟪X i, x⟫ ^ 2 - Fintype.card ι * ‖x‖ ^ 2 := fun x => by
    rw [inner_apply_sum_rankOne_sub X (fun _ => ContinuousLinearMap.id ℝ E)]
    simp [Finset.sum_sub_distrib]
  have h := real_inner_apply_self_le_of_opNorm_le _ hX c z
  rw [hq, hq] at h
  have h1 : 2 * ‖c‖ * ‖z - c‖ + ‖z - c‖ ^ 2 ≤ 2 * ‖c‖ * ρ + ρ ^ 2 := by gcongr
  linarith [mul_le_mul_of_nonneg_left h1 ((norm_nonneg _).trans hX)]

/-- **The adjoint of a contraction is a contraction.** -/
theorem ContinuousLinearMap.norm_adjoint_apply_le_of_opNorm_le_one {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [CompleteSpace F] {A : E →L[𝕜] F} (hA : ‖A‖ ≤ 1) (v : F) :
    ‖A.adjoint v‖ ≤ ‖v‖ :=
  (A.adjoint.le_of_opNorm_le (by rwa [LinearIsometryEquiv.norm_map]) v).trans_eq (one_mul _)

/-- **The Gram bound under a contraction.** If `∑ i, ⟪X i, v⟫² ≤ Λ ‖v‖²` for every `v`, with `Λ ≥
0`, and `‖A‖ ≤ 1`, the same bound holds for the vectors `A (X i)`. -/
theorem sum_sq_inner_map_le {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] {s : Finset ι} {X : ι → E} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hX : ∀ v, ∑ i ∈ s, ⟪X i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) (v : F) :
    ∑ i ∈ s, ⟪A (X i), v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2 := by
  simp only [← ContinuousLinearMap.adjoint_inner_right]
  refine (hX _).trans ?_
  gcongr
  exact ContinuousLinearMap.norm_adjoint_apply_le_of_opNorm_le_one hA v

/-- **A fixed vector of a contraction is fixed by the adjoint.** -/
theorem ContinuousLinearMap.adjoint_apply_eq_self_of_opNorm_le_one [CompleteSpace E]
    {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) {e : E} (he : A e = e) : A.adjoint e = e := by
  have h := norm_adjoint_apply_le_of_opNorm_le_one hA e
  have h1 : ‖A.adjoint e - e‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, A.adjoint_inner_left, he, real_inner_self_eq_norm_sq]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (h1.antisymm (sq_nonneg _))))
