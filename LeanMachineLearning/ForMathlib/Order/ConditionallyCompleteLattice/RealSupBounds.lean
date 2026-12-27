/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Bounds on absolute values of real suprema

## Main results

* `bddAbove_range_of_abs_le`: a family bounded in absolute value is bounded above.
* `abs_iSup_le`: a family bounded by `C` in absolute value has a supremum bounded by `C`.
* `abs_iSup_sub_iSup_le`: suprema are `1`-Lipschitz in the uniform distance.
-/

public section

open Set

/-- A uniformly bounded family of real numbers is bounded above. -/
theorem bddAbove_range_of_abs_le {α : Type*} {f : α → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) :
    BddAbove (Set.range f) :=
  ⟨C, Set.forall_mem_range.2 fun a => (le_abs_self _).trans (h a)⟩

/-- If `|f a| ≤ C` for all `a` in a nonempty type, then `|⨆ a, f a| ≤ C`. -/
theorem abs_iSup_le {α : Type*} [Nonempty α] {f : α → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) :
    |⨆ a, f a| ≤ C :=
  abs_le.2 ⟨(abs_le.1 (h (Classical.arbitrary α))).1.trans
    (le_ciSup ⟨C, forall_mem_range.2 fun a => (abs_le.1 (h a)).2⟩ _),
    ciSup_le fun a => (abs_le.1 (h a)).2⟩

/-- Two families of reals that differ by at most `ε` have suprema that differ by at most `ε`. No
bound is assumed: the suprema of unbounded families are both `0`. -/
theorem abs_iSup_sub_iSup_le {α : Type*} [Nonempty α] {f g : α → ℝ} {ε : ℝ}
    (h : ∀ a, |f a - g a| ≤ ε) : |(⨆ a, f a) - ⨆ a, g a| ≤ ε := by
  have key {f g : α → ℝ} (h : ∀ a, |f a - g a| ≤ ε) (hf : BddAbove (range f)) :
      (⨆ a, g a) ≤ (⨆ a, f a) + ε := ciSup_le fun a => by
    linarith [le_ciSup hf a, (abs_le.1 (h a)).1]
  have h' (a : α) : |g a - f a| ≤ ε := abs_sub_comm (f a) (g a) ▸ h a
  have hbdd {f g : α → ℝ} (h : ∀ a, |f a - g a| ≤ ε) : BddAbove (range f) → BddAbove (range g) :=
    fun ⟨M, hM⟩ => ⟨M + ε, forall_mem_range.2 fun a => by
      linarith [hM (mem_range_self a), (abs_le.1 (h a)).1]⟩
  by_cases hf : BddAbove (range f)
  · exact abs_le.2 ⟨by linarith [key h hf], by linarith [key h' (hbdd h hf)]⟩
  · rw [Real.iSup_of_not_bddAbove hf, Real.iSup_of_not_bddAbove fun hg => hf (hbdd h' hg), sub_zero,
      abs_zero]
    exact (abs_nonneg _).trans (h (Classical.arbitrary α))
