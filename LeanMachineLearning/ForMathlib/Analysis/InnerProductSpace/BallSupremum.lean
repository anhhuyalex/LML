/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The supremum of a linear form over a ball

In a real inner product space, the supremum of `⟪a, x⟫` over the closed ball of radius `R` is
`R * ‖x‖`. For `R = 1` this is `TauCeti.norm_eq_iSup_real_inner`.

## Main results

* `iSup_real_inner_eq_mul_norm`: the supremum over the ball.
-/

public section

open scoped RealInnerProductSpace

/-- **The supremum of a linear form over a ball**: for `0 ≤ R`, the supremum of `⟪a, x⟫` over the
vectors `a` with `‖a‖ ≤ R` is `R * ‖x‖`. -/
theorem iSup_real_inner_eq_mul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ⨆ a : {a : E // ‖a‖ ≤ R}, ⟪a.val, x⟫ = R * ‖x‖ := by
  have hle (a : {a : E // ‖a‖ ≤ R}) : ⟪a.val, x⟫ ≤ R * ‖x‖ :=
    (real_inner_le_norm a.val x).trans (mul_le_mul_of_nonneg_right a.property (norm_nonneg x))
  have hmem : ‖(R * ‖x‖⁻¹) • x‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_right hR inv_mul_le_one
  have : Nonempty {a : E // ‖a‖ ≤ R} := ⟨⟨_, hmem⟩⟩
  refine le_antisymm (ciSup_le hle) ?_
  calc R * ‖x‖ = ⟪(R * ‖x‖⁻¹) • x, x⟫ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        rcases eq_or_ne ‖x‖ 0 with h | h
        · simp [h]
        · field_simp
    _ ≤ _ := le_ciSup (f := fun a : {a : E // ‖a‖ ≤ R} ↦ ⟪a.val, x⟫)
        ⟨R * ‖x‖, Set.forall_mem_range.2 hle⟩ ⟨_, hmem⟩
