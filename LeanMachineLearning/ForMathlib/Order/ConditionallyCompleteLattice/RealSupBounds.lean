/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import TauCeti.Data.Real.Supremum

/-!
# Bounds on absolute values of real suprema and infima

The bounds for nonempty families follow from the bounds of `TauCeti.Data.Real.Supremum`, which are
for all families and assume that the bound is nonnegative.

## Main results

* `bddAbove_range_of_abs_le`: a family bounded in absolute value is bounded above.
* `abs_iSup_le`: a family bounded by `C` in absolute value has a supremum bounded by `C`.
* `abs_iSup_sub_iSup_le`, `abs_iInf_sub_iInf_le`: suprema and infima are `1`-Lipschitz in the
  uniform distance.
* `ciSup_bool_eq_sup`: a supremum over the two truth values.
-/

public section

open Set

/-- A supremum over the two truth values, in a conditionally complete lattice. For complete
lattices, this is `iSup_bool_eq`. -/
theorem ciSup_bool_eq_sup {α : Type*} [ConditionallyCompleteLattice α] (g : Bool → α) :
    ⨆ t, g t = g true ⊔ g false :=
  have hb : BddAbove (range g) := ⟨g true ⊔ g false, by rintro _ ⟨_ | _, rfl⟩ <;> simp⟩
  le_antisymm (ciSup_le fun t => by cases t <;> simp) (sup_le (le_ciSup hb _) (le_ciSup hb _))

/-- A uniformly bounded family of real numbers is bounded above. -/
theorem bddAbove_range_of_abs_le {α : Type*} {f : α → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) :
    BddAbove (Set.range f) :=
  ⟨C, Set.forall_mem_range.2 fun a => (le_abs_self _).trans (h a)⟩

/-- If `|f a| ≤ C` for all `a` in a nonempty type, then `|⨆ a, f a| ≤ C`. -/
theorem abs_iSup_le {α : Type*} [h0 : Nonempty α] {f : α → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) :
    |⨆ a, f a| ≤ C :=
  Real.abs_iSup_le_of_abs_le ((abs_nonneg _).trans (h h0.some)) h

/-- Two families of reals that differ by at most `ε` have suprema that differ by at most `ε`. No
bound is assumed: the suprema of unbounded families are both `0`. -/
theorem abs_iSup_sub_iSup_le {α : Type*} [h0 : Nonempty α] {f g : α → ℝ} {ε : ℝ}
    (h : ∀ a, |f a - g a| ≤ ε) : |(⨆ a, f a) - ⨆ a, g a| ≤ ε :=
  Real.abs_iSup_sub_iSup_le_of_abs_le ((abs_nonneg _).trans (h h0.some)) h

/-- Two families of reals that differ by at most `ε` have infima that differ by at most `ε`. No
bound is assumed: the infima of unbounded families are both `0`. -/
theorem abs_iInf_sub_iInf_le {α : Type*} [Nonempty α] {f g : α → ℝ} {ε : ℝ}
    (h : ∀ a, |f a - g a| ≤ ε) : |(⨅ a, f a) - ⨅ a, g a| ≤ ε := by
  have h1 := abs_iSup_sub_iSup_le (f := fun a => -f a) (g := fun a => -g a) (ε := ε) fun a => by
    rw [neg_sub_neg, abs_sub_comm]
    exact h a
  have e (u : α → ℝ) : ⨅ a, u a = -⨆ a, -u a := by simpa using Real.iInf_neg fun a => -u a
  rwa [e f, e g, neg_sub_neg, abs_sub_comm]
