/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import TauCeti.Analysis.ODE.Maximal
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

The maximal solution of the ODE and its escape from compact sets are Tau Ceti's
`TauCeti.odeMaximalSolution`.
-/

@[expose] public section

open Set Filter Topology TauCeti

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
  set F : ℝ × E → E := fun p => -gradient f p.2 with hF
  set U : Set (ℝ × E) := univ ×ˢ D with hU
  have hUo : IsOpen U := isOpen_univ.prod hD
  have hFc : ContinuousOn F U :=
    (hL.continuousOn.comp continuousOn_snd fun _ hp => (mem_prod.1 hp).2).neg
  have hFL : ∀ p ∈ U, ∃ (K : NNReal) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x => F (r, x)) {x | (r, x) ∈ s} := by
    intro p hp
    have hp2 := (mem_prod.1 hp).2
    obtain ⟨K, t, ht, hlip⟩ := hL hp2
    rw [hD.nhdsWithin_eq hp2] at ht
    refine ⟨K, univ ×ˢ t, prod_mem_nhds univ_mem ht, fun r => ?_⟩
    exact fun x hx y hy => hlip.neg (mem_prod.1 hx).2 (mem_prod.1 hy).2
  set u := odeMaximalSolution F U 0 w₀ with hu
  set J := odeMaximalInterval F U 0 w₀ with hJ
  have h0U : ((0 : ℝ), w₀) ∈ U := ⟨mem_univ _, hw₀⟩
  have h0J : (0 : ℝ) ∈ J := (self_mem_odeMaximalInterval_iff hUo hFc hFL).2 h0U
  have hu0 : u 0 = w₀ := odeMaximalSolution_self
  have hmem : ∀ t ∈ J, u t ∈ D := fun t ht =>
    (prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval ht).2
  have hder : ∀ t ∈ J, HasDerivAt u (-gradient f (u t)) t := fun t ht =>
    hasDerivAt_odeMaximalSolution hFL ht
  have hstay : ∀ t ∈ J, 0 ≤ t → u t ∈ {x | x ∈ D ∧ x - w₀ ∈ V ∧ f x ≤ f w₀} := by
    intro t ht ht0
    have hsub : Icc 0 t ⊆ J := (ordConnected_odeMaximalInterval).out h0J ht
    have hcont : ContinuousOn u (Icc 0 t) := HasDerivAt.continuousOn fun s hs => hder s (hsub hs)
    have htt : t ∈ Icc 0 t := ⟨ht0, le_rfl⟩
    refine ⟨hmem t ht, ?_, ?_⟩
    · have h := constant_of_has_deriv_right_zero (f := fun s => V.mkQL (u s))
        (V.mkQL.continuous.comp_continuousOn hcont) (fun s hs => by
          have hsJ := hsub (Ico_subset_Icc_self hs)
          have h0 : V.mkQL (-gradient f (u s)) = 0 :=
            (Submodule.Quotient.mk_eq_zero V).2 (V.neg_mem (hV _ (hmem s hsJ)))
          exact (h0 ▸ V.mkQL.hasFDerivAt.comp_hasDerivAt s (hder s hsJ)).hasDerivWithinAt) t htt
      rw [hu0] at h
      exact (Submodule.Quotient.eq V).1 h
    · have h := antitoneOn_of_hasDerivAt_neg_gradient (convex_Icc 0 t)
        (fun s hs => hf _ (hmem s (hsub hs))) (fun s hs => hder s (hsub hs)) ⟨le_rfl, ht0⟩ htt ht0
      simpa [hu0] using h
  have hall : ∀ b, 0 ≤ b → b ∈ J := fun b hb => by
    refine mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico hFL hUo hFc h0U hb
      (isCompact_Icc.prod hK : IsCompact (Icc 0 b ×ˢ _))
      (fun p hp => ⟨mem_univ _, hp.2.1⟩) fun t ht => ?_
    exact ⟨⟨ht.2.1, ht.2.2.le⟩, hstay t ht.1 ht.2.1⟩
  exact ⟨u, ⟨hu0, fun t ht => (hder t (hall t ht)).continuousAt.continuousWithinAt,
    fun t ht => hder t (hall t ht.le)⟩, fun t ht => hstay t (hall t ht) ht⟩

end ConvexOpt
