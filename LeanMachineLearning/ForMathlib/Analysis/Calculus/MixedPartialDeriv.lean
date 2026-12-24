/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exchanging the two partial derivatives on the plane

For a function `V` which is `C²` near a point of `ℝ × ℝ`, the derivative in the first variable of
the partial derivative in the second variable is the derivative in the second variable of the
partial derivative in the first. This is the form in which an equation `∂ₜ V = g` is differentiated
in the space variable.

## Main results

* `ContDiffAt.hasDerivAt_fderiv_apply_snd`: if `∂ₜ V (t, y) = g y` for `y` near `x`, then
  `∂ₜ ∂ₓ V (t, x) = g' x`.
-/

public section

open Filter
open scoped Topology

/-- **Differentiating `∂ₜ V = g` in the space variable**: if `V` is `C²` at `(t, x)` and the
derivative in the first variable at `t` equals `g y` for `y` near `x`, then the derivative in the
first variable of the partial derivative in the second variable is the derivative of `g`. -/
theorem ContDiffAt.hasDerivAt_fderiv_apply_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : ℝ × ℝ → F} {g : ℝ → F} {g' : F} {t x : ℝ} (hV : ContDiffAt ℝ 2 V (t, x))
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => V (r, y)) (g y) t) (hg' : HasDerivAt g g' x) :
    HasDerivAt (fun r => fderiv ℝ V (r, x) (0, 1)) g' t := by
  have hl (r y : ℝ) : HasDerivAt (fun z : ℝ => (r, z)) ((0, 1) : ℝ × ℝ) y := by
    simpa using ((hasFDerivAt_const r y).prodMk (hasFDerivAt_id y)).hasDerivAt
  have hr (r y : ℝ) : HasDerivAt (fun z : ℝ => (z, y)) ((1, 0) : ℝ × ℝ) r := by
    simpa using ((hasFDerivAt_id r).prodMk (hasFDerivAt_const y r)).hasDerivAt
  have hd : DifferentiableAt ℝ (fderiv ℝ V) (t, x) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun r => fderiv ℝ V (r, x) (0, 1))
      (fderiv ℝ (fderiv ℝ V) (t, x) (1, 0) (0, 1)) t := by
    refine ((hd.hasFDerivAt.comp_hasDerivAt t (hr t x)).clm_apply
      (hasDerivAt_const t ((0, 1) : ℝ × ℝ))).congr_deriv ?_
    rw [map_zero, add_zero]
  have h2 : HasDerivAt (fun y => fderiv ℝ V (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ V) (t, x) (0, 1) (1, 0)) x := by
    refine ((hd.hasFDerivAt.comp_hasDerivAt x (hl t x)).clm_apply
      (hasDerivAt_const x ((1, 0) : ℝ × ℝ))).congr_deriv ?_
    rw [map_zero, add_zero]
  have h3 : g =ᶠ[𝓝 x] fun y => fderiv ℝ V (t, y) (1, 0) := by
    have h4 : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ V p :=
      (hV.eventually (by simp)).mono fun p hp => hp.differentiableAt two_ne_zero
    filter_upwards [(Continuous.prodMk_right t).tendsto x |>.eventually h4, hg] with y hy hgy
    exact hgy.unique (hy.hasFDerivAt.comp_hasDerivAt t (hr t y))
  have hsym := hV.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  exact h1.congr_deriv (hsym.trans ((h2.congr_of_eventuallyEq h3).unique hg'))
