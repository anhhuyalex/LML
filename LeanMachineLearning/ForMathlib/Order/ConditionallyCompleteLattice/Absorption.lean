/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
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
* `ciSup_le_of_le_sqrt_add_mul_ciSup`: the real form with Cauchy–Schwarz terms `√(a x + κ) √r`
  (Young's inequality with weight `1/8`, then the lemma above).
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

/-- **Absorption of a supremum, with square roots (end of the proof of Talagrand's
Theorem 5.4.3, (5.63)--(5.66)).** If every value of a bounded nonnegative real function `a`
satisfies `a x ≤ κ + C₂ p √(a x + κ) √r + C₃ p (a x + sup a + κ)` with `16 C₃ p ≤ 1`, then
`sup a ≤ 2 κ + 3 (C₂ p)² r`.  Young's inequality turns the square-root term into
`(a x + κ) / 8 + 2 (C₂ p)² r`, and `iSup_le_div_of_le_add_mul_add_mul_iSup` absorbs the supremum. -/
theorem ciSup_le_of_le_sqrt_add_mul_ciSup {ι : Type*} [Nonempty ι] {a : ι → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) (hab : BddAbove (range a)) {κ r p C₂ C₃ : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r)
    (hsmall : 16 * (C₃ * p) ≤ 1)
    (h : ∀ x, a x ≤ κ + C₂ * p * √(a x + κ) * √r + C₃ * p * (a x + (⨆ y, a y) + κ)) :
    ⨆ y, a y ≤ 2 * κ + 3 * (C₂ * p) ^ 2 * r := by
  have hS0 : 0 ≤ ⨆ y, a y := (ha0 (Classical.arbitrary ι)).trans (le_ciSup hab _)
  have hstep (x : ι) : a x ≤ ((19 / 13) * κ + (32 / 13) * (C₂ * p) ^ 2 * r) + 0 * a x +
      (1 / 13) * ⨆ y, a y := by
    have h1 := h x
    have hx := ha0 x
    have hsq : C₂ * p * √(a x + κ) * √r ≤ (a x + κ) / 8 + 2 * (C₂ * p) ^ 2 * r := by
      have h2 : (√(a x + κ)) ^ 2 = a x + κ := Real.sq_sqrt (by linarith)
      have h3 : (√r) ^ 2 = r := Real.sq_sqrt hr
      nlinarith [sq_nonneg (√(a x + κ) - 4 * (C₂ * p) * √r)]
    have hCp : C₃ * p * (a x + (⨆ y, a y) + κ) ≤ (a x + (⨆ y, a y) + κ) / 16 := by
      have : 0 ≤ a x + (⨆ y, a y) + κ := by linarith
      nlinarith [mul_nonneg this (sub_nonneg.2 hsmall)]
    nlinarith
  have hfin := iSup_le_div_of_le_add_mul_add_mul_iSup hab (le_refl 0) (by norm_num) hstep
  refine hfin.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (C₂ * p), mul_nonneg (sq_nonneg (C₂ * p)) hr]
