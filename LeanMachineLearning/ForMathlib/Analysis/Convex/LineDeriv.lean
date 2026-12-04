/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv

/-!
# Concavity from second directional derivatives

A function on a real vector space is concave on a convex set when its restriction to every line has
nonpositive second derivative at the points of the set. No topology on the space is needed: the
statement is a reduction to Mathlib's one-variable criterion on the segment between two points.

* `concaveOn_of_hasDerivAt_line_nonpos`: the reduction.
-/

@[expose] public section

open Set

/-- **Concavity along lines.** Let `C` be convex in a real vector space `E`. Suppose that along
every line `s ↦ z + s • v` the function `f` has derivative `d₁ (z + t • v) v` at `s = t`, that
`s ↦ d₁ (z + s • v) v` has derivative `d₂ (z + t • v) v` at `s = t`, and that `d₂ z v ≤ 0` for
`z ∈ C` and every direction `v`. Then `f` is concave on `C`. -/
theorem concaveOn_of_hasDerivAt_line_nonpos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} {d₁ d₂ : E → E → ℝ}
    (hf : ∀ z v t, HasDerivAt (fun s : ℝ => f (z + s • v)) (d₁ (z + t • v) v) t)
    (hd : ∀ z v t, HasDerivAt (fun s : ℝ => d₁ (z + s • v) v) (d₂ (z + t • v) v) t)
    (hd₂ : ∀ z ∈ C, ∀ v, d₂ z v ≤ 0) : ConcaveOn ℝ C f := by
  refine ⟨hC, fun x hx y hy a b ha hb hab => ?_⟩
  have hseg : ConcaveOn ℝ (Icc (0 : ℝ) 1) fun s : ℝ => f (x + s • (y - x)) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) (f' := fun s =>
      d₁ (x + s • (y - x)) (y - x)) (f'' := fun s => d₂ (x + s • (y - x)) (y - x))
      (fun s _ => (hf x (y - x) s).continuousAt.continuousWithinAt)
      (fun s _ => (hf x (y - x) s).hasDerivWithinAt)
      (fun s _ => (hd x (y - x) s).hasDerivWithinAt) fun s hs => hd₂ _ ?_ _
    rw [interior_Icc] at hs
    have := hC hx hy (sub_nonneg.2 hs.2.le) hs.1.le (by ring)
    convert this using 1
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have h := hseg.2 (x := 0) (mem_Icc.2 ⟨le_rfl, zero_le_one⟩) (y := 1)
    (mem_Icc.2 ⟨zero_le_one, le_rfl⟩) ha hb hab
  have hb' : a = 1 - b := by linarith
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, smul_eq_mul, mul_zero, zero_add,
    mul_one] at h
  convert h using 2
  rw [hb', sub_smul, one_smul, smul_sub]
  abel
