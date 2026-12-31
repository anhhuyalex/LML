/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniformly bounded functions

The functions `f` with a bound `∃ B, ∀ x, |f x| ≤ B` are closed under sums, differences and
products. The bound is not named, so the lemmas can be combined to show that an expression built
from bounded functions is bounded. For a function on a finite type use Mathlib's `Finite.exists_le`,
and for a constant `⟨_, fun _ ↦ le_rfl⟩`.

## Main results

* `exists_abs_le_add`, `exists_abs_le_sub`, `exists_abs_le_mul`, `exists_abs_le_sum`.
-/

public section

variable {β G : Type*} {f g : β → G}

section Group

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The sum of two uniformly bounded functions is uniformly bounded. -/
theorem exists_abs_le_add (hf : ∃ B, ∀ x, |f x| ≤ B) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    ∃ B, ∀ x, |f x + g x| ≤ B := by
  obtain ⟨B₁, h₁⟩ := hf
  obtain ⟨B₂, h₂⟩ := hg
  exact ⟨B₁ + B₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

/-- The difference of two uniformly bounded functions is uniformly bounded. -/
theorem exists_abs_le_sub (hf : ∃ B, ∀ x, |f x| ≤ B) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    ∃ B, ∀ x, |f x - g x| ≤ B := by
  obtain ⟨B₁, h₁⟩ := hf
  obtain ⟨B₂, h₂⟩ := hg
  exact ⟨B₁ + B₂, fun x ↦ (abs_sub _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

/-- A finite sum of uniformly bounded functions is uniformly bounded. -/
theorem exists_abs_le_sum {ι : Type*} (s : Finset ι) {f : ι → β → G}
    (hf : ∀ i ∈ s, ∃ B, ∀ x, |f i x| ≤ B) : ∃ B, ∀ x, |∑ i ∈ s, f i x| ≤ B := by
  choose! B hB using hf
  exact ⟨∑ i ∈ s, B i, fun x ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi ↦ hB i hi x)⟩

end Group

/-- The product of two uniformly bounded functions is uniformly bounded. -/
theorem exists_abs_le_mul [Ring G] [LinearOrder G] [IsOrderedRing G]
    (hf : ∃ B, ∀ x, |f x| ≤ B) (hg : ∃ B, ∀ x, |g x| ≤ B) : ∃ B, ∀ x, |f x * g x| ≤ B := by
  obtain ⟨B₁, h₁⟩ := hf
  obtain ⟨B₂, h₂⟩ := hg
  exact ⟨B₁ * B₂, fun x ↦ abs_mul_le_mul_of_abs_le (h₁ x) (h₂ x)⟩
