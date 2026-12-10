/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate

/-!
# Derivative of a function along a path that is affine in one coordinate

If a path `F : ℝ → K → ℝ` of vectors equals `update S₀ k (A + b τ)` for every `τ` (only the
coordinate `k` moves, affinely), then a function `W` with partial derivative `W'` in the coordinate
`k` has derivative `b W'(F τ)` along the path. This is the form in which the interpolated fields of
Talagrand's Chapter 5 move along the Gaussian coordinates of the disorder.
-/

@[expose] public section

open Function

/-- **Chain rule along a path that is affine in one coordinate.** If `F τ = update S₀ k (A + b τ)`
for all `τ` and `W` has the partial derivative `W'` in the coordinate `k`, then
`τ ↦ W (F τ)` has derivative `b W' (F r)` at `r`. -/
theorem hasDerivAt_comp_of_eq_update {K : Type*} [DecidableEq K] {W W' : (K → ℝ) → ℝ} {k : K}
    (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r)
    {F : ℝ → K → ℝ} {S₀ : K → ℝ} {A b : ℝ} (hF : ∀ τ, F τ = update S₀ k (A + b * τ)) (r : ℝ) :
    HasDerivAt (fun τ => W (F τ)) (b * W' (F r)) r := by
  simp only [hF]
  exact hasDerivAt_comp_update_const_add_mul hW S₀ A b r
