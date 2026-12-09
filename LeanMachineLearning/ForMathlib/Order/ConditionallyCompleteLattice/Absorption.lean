/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Tactic.Linarith

/-!
# Absorbing a supremum into its own bound

A bounded family `a : ι → α` in a conditionally complete linearly ordered field (for example `ℝ`)
whose every member is at most a constant plus small multiples of itself and of the supremum is
bounded by that constant divided by the unused fraction.  This is the
last step of Talagrand's Theorem 5.4.3 (Eq. (5.64)–(5.66)), where `ι` is the real parameter `x`.

## Main statements

* `iSup_le_div_of_le_add_mul_add_mul_iSup`: if `a i ≤ c + θ₁ a i + θ₂ ⨆ j, a j` for all `i`, with
  `0 ≤ θ₁` and `θ₁ + θ₂ < 1`, then `⨆ i, a i ≤ c / (1 - θ₁ - θ₂)`.
-/

@[expose] public section

open Set

/-- **Absorption of a supremum.** If a bounded family in a conditionally complete linearly ordered
field satisfies `a i ≤ c + θ₁ a i + θ₂ ⨆ j, a j` for every `i`, where `0 ≤ θ₁` and
`θ₁ + θ₂ < 1`, then `⨆ i, a i ≤ c / (1 - θ₁ - θ₂)`.  Only boundedness above is used: there is no
sign condition on `θ₂` or `c` and no continuity. -/
theorem iSup_le_div_of_le_add_mul_add_mul_iSup {α ι : Type*} [Field α]
    [ConditionallyCompleteLinearOrder α] [IsStrictOrderedRing α] [Nonempty ι] {a : ι → α}
    (hb : BddAbove (range a)) {c θ₁ θ₂ : α} (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ + θ₂ < 1)
    (h : ∀ i, a i ≤ c + θ₁ * a i + θ₂ * ⨆ j, a j) : ⨆ i, a i ≤ c / (1 - θ₁ - θ₂) := by
  have hi (i : ι) : a i ≤ ⨆ j, a j := le_ciSup hb i
  have hS : ⨆ i, a i ≤ c + (θ₁ + θ₂) * ⨆ i, a i :=
    ciSup_le fun i => (h i).trans (by nlinarith [mul_le_mul_of_nonneg_left (hi i) hθ₁])
  rw [le_div_iff₀ (by linarith)]
  nlinarith
