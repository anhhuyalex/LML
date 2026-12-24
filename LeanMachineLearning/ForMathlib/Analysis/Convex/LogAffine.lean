/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Concavity of nonnegative combinations of logarithms of affine functions

This covers log-likelihoods of Poisson observations with affine intensity and log-densities of Gamma
priors with shape at least one.

## Main results

* `concaveOn_sum_mul_log_affineMap_add`: `x ↦ ∑ i, w i * log (ℓ i x) + b x` is concave on the set
  where every affine `ℓ i` is positive, for weights `w i ≥ 0` and `b` affine.
-/

@[expose] public section

open Set Real

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- **A nonnegative combination of logarithms of affine functions, plus an affine function, is
concave** where all the arguments are positive. -/
theorem concaveOn_sum_mul_log_affineMap_add (s : Finset ι) (ℓ : ι → E →ᵃ[ℝ] ℝ) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (b : E →ᵃ[ℝ] ℝ) :
    ConcaveOn ℝ {x | ∀ i ∈ s, 0 < ℓ i x} fun x => ∑ i ∈ s, w i * log (ℓ i x) + b x := by
  have hD : Convex ℝ {x | ∀ i ∈ s, 0 < ℓ i x} := by
    simp only [ofPred_forall]
    exact convex_iInter₂ fun i _ => (convex_Ioi (0 : ℝ)).affine_preimage (ℓ i)
  refine (ConcaveOn.sum hD s fun i hi => ?_).add ?_
  · have h := strictConcaveOn_log_Ioi.concaveOn.comp_affineMap (ℓ i)
    exact (h.subset (fun x hx => (show ∀ j ∈ s, 0 < ℓ j x from hx) i hi) hD).smul (hw i hi)
  · refine ⟨hD, fun x _ y _ p q _ _ hpq => le_of_eq ?_⟩
    exact (Convex.combo_affine_apply hpq).symm
