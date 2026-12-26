/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quasiconvexity of functions that first decrease and then increase

* `quasiconvexOn_of_forall_antitoneOn_or_monotoneOn`: a function is quasiconvex on a convex set of a
  linearly ordered module if at every point it is antitone to the left or monotone to the right.
* `MonotoneOn.quasiconvexOn_of_hasDerivAt_mul`: a function of one variable whose derivative is a
  nonnegative weight times a monotone function is quasiconvex.
-/

public section

open Set

/-- **A function that first decreases and then increases is quasiconvex.** For every point `z` of
the convex set `S`, let `f` be antitone on the part of `S` up to `z`, or monotone on the part of `S`
from `z` on. Then `f` is quasiconvex on `S`. If `f` is antitone up to a point `c` and monotone from
`c` on, the first case holds for `z ≤ c` and the second for `c ≤ z`; but no turning point has to be
named, or to exist. -/
theorem quasiconvexOn_of_forall_antitoneOn_or_monotoneOn {𝕜 E β : Type*} [Semiring 𝕜]
    [PartialOrder 𝕜] [AddCommMonoid E] [LinearOrder E] [IsOrderedAddMonoid E] [Module 𝕜 E]
    [PosSMulMono 𝕜 E] [Preorder β] {S : Set E} {f : E → β} (hS : Convex 𝕜 S)
    (h : ∀ z ∈ S, AntitoneOn f (S ∩ Iic z) ∨ MonotoneOn f (S ∩ Ici z)) : QuasiconvexOn 𝕜 S f := by
  refine fun r => convex_iff_segment_subset.2 fun x hx y hy z hz => ?_
  have hzS := hS.segment_subset hx.1 hy.1 hz
  obtain ⟨h₁, h₂⟩ := segment_subset_uIcc x y hz
  refine ⟨hzS, ?_⟩
  rcases h z hzS with h | h
  · have hm : min x y ∈ {v ∈ S | f v ≤ r} := by rcases min_choice x y with e | e <;> rwa [e]
    exact (h ⟨hm.1, h₁⟩ ⟨hzS, le_rfl⟩ h₁).trans hm.2
  · have hm : max x y ∈ {v ∈ S | f v ≤ r} := by rcases max_choice x y with e | e <;> rwa [e]
    exact (h ⟨hzS, le_rfl⟩ ⟨hm.1, h₂⟩ h₂).trans hm.2

/-- **A function whose derivative is a nonnegative weight times a monotone function is
quasiconvex:** the derivative changes its sign at most once, from negative to positive. -/
theorem MonotoneOn.quasiconvexOn_of_hasDerivAt_mul {S : Set ℝ} {f w k : ℝ → ℝ}
    (hk : MonotoneOn k S) (hS : Convex ℝ S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hd : ∀ x ∈ S, HasDerivAt f (w x * k x) x) : QuasiconvexOn ℝ S f := by
  refine quasiconvexOn_of_forall_antitoneOn_or_monotoneOn hS fun z hz => ?_
  rcases le_total (k z) 0 with h | h
  · have hC : Convex ℝ (S ∩ Iic z) := hS.inter (convex_Iic z)
    exact .inl (antitoneOn_of_hasDerivWithinAt_nonpos hC
      (fun v hv => (hd v hv.1).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv).1).hasDerivWithinAt)
      fun v hv => mul_nonpos_of_nonneg_of_nonpos (hw v (interior_subset hv).1)
        ((hk (interior_subset hv).1 hz (interior_subset hv).2).trans h))
  · have hC : Convex ℝ (S ∩ Ici z) := hS.inter (convex_Ici z)
    exact .inr (monotoneOn_of_hasDerivWithinAt_nonneg hC
      (fun v hv => (hd v hv.1).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv).1).hasDerivWithinAt)
      fun v hv => mul_nonneg (hw v (interior_subset hv).1)
        (h.trans (hk hz (interior_subset hv).1 (interior_subset hv).2)))
