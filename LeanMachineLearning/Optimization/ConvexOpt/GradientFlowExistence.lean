/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
import LeanMachineLearning.ForMathlib.Analysis.ODE.ForwardExistenceOfCompact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Global existence of gradient flows on open domains

The gradient flow of a function which is defined only on an open set `D`, such as a log-barrier
objective, exists for all forward times as soon as the sublevel set of its starting point is
compact: the value decreases along the flow, so the trajectory cannot leave that compact set.

## Main results

* `ConvexOpt.exists_forwardGFTrajectory_of_isCompact`: existence of a forward gradient flow staying
  in the sublevel set. All gradients may be assumed to lie in a closed subspace `V`; the trajectory
  then stays in `w₀ + V`, and only that slice of the sublevel set has to be compact.

This is `exists_forall_nonneg_hasDerivAt_of_isCompact` with the value of `f` and the class of
`w - w₀` in `E ⧸ V` as conserved quantities.
-/

@[expose] public section

open Set

namespace ConvexOpt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The value of `f` does not increase along a curve solving `w' = -∇f(w)` on a convex set of
times. -/
theorem antitoneOn_of_hasDerivAt_neg_gradient {f : E → ℝ} {w : ℝ → E} {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ t ∈ s, DifferentiableAt ℝ f (w t))
    (hw : ∀ t ∈ s, HasDerivAt w (-gradient f (w t)) t) : AntitoneOn (fun t => f (w t)) s := by
  have hd : ∀ t ∈ s, HasDerivAt (fun t => f (w t)) (-‖gradient f (w t)‖ ^ 2) t := fun t ht =>
    hasDerivAt_comp_of_neg_gradient (hf t ht) (hw t ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hs
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    fun t _ => neg_nonpos.2 (sq_nonneg _)

/-- **Global existence of a gradient flow.** Let `f` be differentiable on an open set `D` with a
locally Lipschitz gradient there, all gradients lying in a closed subspace `V`. If the points of
`w₀ + V` in `D` with `f x ≤ f w₀` form a compact set, then there is a forward gradient flow from
`w₀` which stays in that set for all `t ≥ 0`. -/
theorem exists_forwardGFTrajectory_of_isCompact {f : E → ℝ} {D : Set E} (hD : IsOpen D)
    (hf : ∀ x ∈ D, DifferentiableAt ℝ f x) (hL : LocallyLipschitzOn D (gradient f))
    (V : Submodule ℝ E) [IsClosed (V : Set E)] (hV : ∀ x ∈ D, gradient f x ∈ V)
    {w₀ : E} (hw₀ : w₀ ∈ D) (hK : IsCompact {x | x ∈ D ∧ x - w₀ ∈ V ∧ f x ≤ f w₀}) :
    ∃ w : ℝ → E, ForwardGFTrajectory f w₀ w ∧
      ∀ t, 0 ≤ t → w t ∈ {x | x ∈ D ∧ x - w₀ ∈ V ∧ f x ≤ f w₀} := by
  obtain ⟨w, hw0, hw⟩ := exists_forall_nonneg_hasDerivAt_of_isCompact
    (F := fun x => -gradient f x) (K := {x | x ∈ D ∧ x - w₀ ∈ V ∧ f x ≤ f w₀}) hD
    (fun x hx => by
      obtain ⟨C, t, ht, h⟩ := hL hx
      exact ⟨C, t, ht, fun a ha b hb => by simpa only [edist_neg_neg] using h ha hb⟩)
    hK (fun x hx => hx.1) hw₀ fun u t ht0 hu0 hu => by
      have htt : t ∈ Icc 0 t := ⟨ht0, le_rfl⟩
      have hcont : ContinuousOn u (Icc 0 t) := HasDerivAt.continuousOn fun s hs => (hu s hs).2
      refine ⟨(hu t htt).1, ?_, ?_⟩
      · have h := constant_of_has_deriv_right_zero (f := fun s => V.mkQL (u s))
          (V.mkQL.continuous.comp_continuousOn hcont) (fun s hs => by
            have hs' := hu s (Ico_subset_Icc_self hs)
            have h0 : V.mkQL (-gradient f (u s)) = 0 :=
              (Submodule.Quotient.mk_eq_zero V).2 (V.neg_mem (hV _ hs'.1))
            exact (h0 ▸ V.mkQL.hasFDerivAt.comp_hasDerivAt s hs'.2).hasDerivWithinAt) t htt
        rw [hu0] at h
        exact (Submodule.Quotient.eq V).1 h
      · have h := antitoneOn_of_hasDerivAt_neg_gradient (convex_Icc 0 t)
          (fun s hs => hf _ (hu s hs).1) (fun s hs => (hu s hs).2) ⟨le_rfl, ht0⟩ htt ht0
        simpa [hu0] using h
  exact ⟨w, ⟨hw0, HasDerivAt.continuousOn fun t ht => (hw t ht).2, fun t ht => (hw t ht.le).2⟩,
    fun t ht => (hw t ht).1⟩

end ConvexOpt
