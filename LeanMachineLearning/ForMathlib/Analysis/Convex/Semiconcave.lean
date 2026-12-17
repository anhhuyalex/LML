/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv

/-!
# Semiconcave functions of one variable

A function `f` is semiconcave if `f` minus a smooth function (usually a multiple of the square) is
concave. The infimum of a family of functions that are semiconcave with the same smooth function is
semiconcave, while the infimum of smooth functions is in general not differentiable. If such an
infimum is also convex, then it is differentiable.

## Main declarations

* `ConvexOn.differentiableAt_of_concaveOn_sub`: a convex function that is semiconcave is
  differentiable.
* `concaveOn_ciInf_sub`: the infimum of semiconcave functions is semiconcave.
-/

@[expose] public section

open Set Filter Topology

/-- **A convex function that is also semiconcave is differentiable.**  If `f` is convex on `S` and
`f - g` is concave on `S` for a function `g` that is differentiable at an interior point `x`, then
`f` is differentiable at `x`. -/
theorem ConvexOn.differentiableAt_of_concaveOn_sub {S : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ConvexOn ℝ S f) (hfg : ConcaveOn ℝ S (f - g)) (hg : DifferentiableAt ℝ g x)
    (hx : x ∈ interior S) : DifferentiableAt ℝ f x := by
  have hr := hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have hl := hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have hc := hfg.neg
  have h1 := hc.leftDeriv_le_rightDeriv_of_mem_interior hx
  rw [((hl.sub hg.hasDerivAt.hasDerivWithinAt).neg).derivWithin (uniqueDiffWithinAt_Iio x),
    ((hr.sub hg.hasDerivAt.hasDerivWithinAt).neg).derivWithin (uniqueDiffWithinAt_Ioi x)] at h1
  have h2 := hf.leftDeriv_le_rightDeriv_of_mem_interior hx
  have he : derivWithin f (Ioi x) x = derivWithin f (Iio x) x := by linarith
  rw [he] at hr
  have h := hl.Iic_of_Iio.union hr.Ici_of_Ioi
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
  exact h.differentiableAt

/-- **An infimum of semiconcave functions is semiconcave.**  If all functions `f i - g` are concave
on a convex set `S`, and the family `f` is bounded below at every point of `S`, then `⨅ i, f i`
minus `g` is concave on `S`. -/
theorem concaveOn_ciInf_sub {ι E : Type*} [Nonempty ι] [AddCommMonoid E] [SMul ℝ E] {S : Set E}
    {f : ι → E → ℝ} {g : E → ℝ} (hf : ∀ i, ConcaveOn ℝ S fun x => f i x - g x)
    (hb : ∀ x ∈ S, BddBelow (range fun i => f i x)) :
    ConcaveOn ℝ S fun x => (⨅ i, f i x) - g x := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb' hab => ?_⟩
  rw [le_sub_iff_add_le]
  refine le_ciInf fun i => ?_
  rw [← le_sub_iff_add_le]
  refine le_trans ?_ ((hf i).2 hx hy ha hb' hab)
  simp only [smul_eq_mul]
  gcongr
  · exact ciInf_le (hb x hx) i
  · exact ciInf_le (hb y hy) i
