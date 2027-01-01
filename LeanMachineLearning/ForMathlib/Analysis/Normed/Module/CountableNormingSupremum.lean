/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
import TauCeti.Analysis.Normed.Module.Dual.Norming

/-!
# The norm of a separable space as a supremum of countably many functionals

In a separable real normed space the norm is the supremum of countably many continuous linear
functionals of norm at most `1`, without absolute values. So a theorem on suprema of linear
functionals over a countable index set is a theorem on the norm.

## Main results

* `NormedSpace.exists_countable_isLUB_apply_eq_norm`: the supremum.
-/

public section

open Set TopologicalSpace

/-- **The norm as a supremum of countably many functionals**: in a separable real normed space there
is a countable nonempty set `D` of functionals of norm at most `1` such that `‖y‖` is the supremum
of `φ y` over `φ ∈ D`, for every `y`. -/
theorem NormedSpace.exists_countable_isLUB_apply_eq_norm (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeparableSpace E] :
    ∃ D : Set (StrongDual ℝ E), D.Countable ∧ D.Nonempty ∧ (∀ φ ∈ D, ‖φ‖ ≤ 1) ∧
      ∀ y, IsLUB (range fun φ : D ↦ φ.val y) ‖y‖ := by
  obtain ⟨D, hDc, hD, hlub⟩ :=
    (IsSeparable.of_separableSpace (univ : Set E)).exists_countable_dual_norming (𝕜 := ℝ)
  have hne : D.Nonempty := (hlub 0 (mem_univ _)).nonempty.of_image
  have hD' : ∀ φ ∈ D ∪ Neg.neg '' D, ‖φ‖ ≤ 1 := by
    rintro φ (hφ | ⟨φ, hφ, rfl⟩)
    · exact hD φ hφ
    · exact (norm_neg φ).trans_le (hD φ hφ)
  refine ⟨D ∪ Neg.neg '' D, hDc.union (hDc.image _), hne.mono subset_union_left, hD',
    fun y ↦ ⟨?_, fun r hr ↦ ?_⟩⟩
  · rintro _ ⟨φ, rfl⟩
    simpa using (Real.le_norm_self _).trans (φ.val.le_of_opNorm_le (hD' φ φ.property) y)
  · refine (hlub y (mem_univ _)).2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine abs_le'.2 ⟨hr ⟨⟨φ, .inl hφ⟩, rfl⟩, hr ⟨⟨-φ, .inr (mem_image_of_mem _ hφ)⟩, rfl⟩⟩
