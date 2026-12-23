/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The square root of a concave function

## Main results

* `ConcaveOn.sqrt`: the square root of a nonnegative concave function is concave.
-/

public section

open Set

/-- **The square root of a nonnegative concave function is concave.** Mathlib's `ConcaveOn.comp`
does not give this directly, because the image of a convex set under a concave function need not be
convex. -/
theorem ConcaveOn.sqrt {E : Type*} [AddCommMonoid E] [SMul ℝ E] {s : Set E} {f : E → ℝ}
    (hf : ConcaveOn ℝ s f) (h0 : ∀ x ∈ s, 0 ≤ f x) : ConcaveOn ℝ s fun x => √(f x) :=
  ⟨hf.1, fun x hx y hy _ _ ha hb hab =>
    (Real.strictConcaveOn_sqrt.concaveOn.2 (h0 x hx) (h0 y hy) ha hb hab).trans
      (Real.sqrt_le_sqrt (hf.2 hx hy ha hb hab))⟩
