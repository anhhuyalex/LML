/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Convex.Deriv

/-!
# Concavity from second directional derivatives

A function on a real vector space is concave on a convex set when its restriction to every line has
nonpositive second derivative at the points of the set. No topology on the space is needed: the
statement is a reduction to Mathlib's one-variable criterion on the segment between two points.

* `ContDiff.hasDerivAt_comp_add_smul`: the first two derivatives of a `C²` function along a line.
* `concaveOn_of_hasDerivAt_line_nonpos`: the reduction.
-/

@[expose] public section

open Set

/-- **The first two derivatives of a `C²` function along a line.** -/
theorem ContDiff.hasDerivAt_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ 2 g) (z v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (z + s • v)) (fderiv ℝ g (z + t • v) v) t ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ g (z + s • v) v)
        (fderiv ℝ (fun y => fderiv ℝ g y v) (z + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hψ : Differentiable ℝ fun y => fderiv ℝ g y v :=
    (h1.differentiable (by norm_num)).clm_apply (differentiable_const v)
  exact ⟨(hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline,
    (hψ _).hasFDerivAt.comp_hasDerivAt t hline⟩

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
