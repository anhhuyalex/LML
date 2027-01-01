/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# A continuous selection of subgradients is the derivative

If a real function has a subgradient at every point of a neighbourhood of `x`, and the subgradients
can be chosen so that the choice is continuous at `x`, then the function is differentiable at `x`
and the subgradient at `x` is the derivative.

## Main results

* `hasFDerivWithinAt_of_continuousWithinAt_hasSubgradientWithinAt`: on a subset of a normed space.
* `hasFDerivAt_of_continuousAt_hasSubgradientWithinAt`: in the interior of the set.
* `hasDerivWithinAt_of_continuousWithinAt_of_le`, `hasDerivAt_of_continuousAt_of_le`: on the real
  line, with an explicit inequality.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 25.
-/

@[expose] public section

open Filter Topology

/-- If `g y` is a subgradient of `f` on `s` at `y` for all `y ∈ s`, and `g` is continuous at `x ∈ s`
within `s`, then `g x` is the derivative of `f` at `x` within `s`. -/
theorem hasFDerivWithinAt_of_continuousWithinAt_hasSubgradientWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {g : E → E →L[ℝ] ℝ} {s : Set E} {x : E}
    (hx : x ∈ s) (hsub : ∀ y ∈ s, HasSubgradientWithinAt f (g y) s y)
    (hg : ContinuousWithinAt g s x) : HasFDerivWithinAt f (g x) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [self_mem_nhdsWithin, hg.eventually (Metric.closedBall_mem_nhds _ hc)]
    with y hy hyc
  have h1 := hasSubgradientWithinAt_iff_le.1 (hsub x hx) y hy
  have h2 := hasSubgradientWithinAt_iff_le.1 (hsub y hy) x hx
  have h3 : g y (y - x) - g x (y - x) ≤ c * ‖y - x‖ :=
    (le_abs_self _).trans ((g y - g x).le_of_opNorm_le (by simpa [dist_eq_norm] using hyc) (y - x))
  rw [← neg_sub y x, map_neg] at h2
  rw [Real.norm_of_nonneg (by linarith only [h1])]
  linarith only [h2, h3]

/-- If `g y` is a subgradient of `f` at `y` for all `y` in a neighbourhood of `x`, and `g` is
continuous at `x`, then `g x` is the derivative of `f` at `x`. -/
theorem hasFDerivAt_of_continuousAt_hasSubgradientWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {g : E → E →L[ℝ] ℝ} {s : Set E} {x : E} (hs : s ∈ 𝓝 x)
    (hsub : ∀ y ∈ s, HasSubgradientWithinAt f (g y) s y) (hg : ContinuousAt g x) :
    HasFDerivAt f (g x) x :=
  (hasFDerivWithinAt_of_continuousWithinAt_hasSubgradientWithinAt (mem_of_mem_nhds hs) hsub
    hg.continuousWithinAt).hasFDerivAt hs

/-- If `f z ≥ f y + g y (z - y)` for all `y, z ∈ s`, and `g` is continuous at `x ∈ s` within `s`,
then `g x` is the derivative of `f` at `x` within `s`. -/
theorem hasDerivWithinAt_of_continuousWithinAt_of_le {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ s) (hsub : ∀ y ∈ s, ∀ z ∈ s, f y + g y * (z - y) ≤ f z)
    (hg : ContinuousWithinAt g s x) : HasDerivWithinAt f (g x) s x := by
  have h := hasFDerivWithinAt_of_continuousWithinAt_hasSubgradientWithinAt (f := f)
    (g := fun y => ContinuousLinearMap.toSpanSingleton ℝ (g y)) hx
    (fun y hy => hasSubgradientWithinAt_iff_le.2 fun z hz => by
      simpa [mul_comm] using hsub y hy z hz)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
      (E := ℝ)).continuous.continuousAt.comp_continuousWithinAt hg)
  simpa using h.hasDerivWithinAt

/-- If `f z ≥ f y + g y (z - y)` for all `y, z` in a neighbourhood of `x`, and `g` is continuous at
`x`, then `g x` is the derivative of `f` at `x`. -/
theorem hasDerivAt_of_continuousAt_of_le {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hs : s ∈ 𝓝 x)
    (hsub : ∀ y ∈ s, ∀ z ∈ s, f y + g y * (z - y) ≤ f z) (hg : ContinuousAt g x) :
    HasDerivAt f (g x) x :=
  (hasDerivWithinAt_of_continuousWithinAt_of_le (mem_of_mem_nhds hs) hsub
    hg.continuousWithinAt).hasDerivAt hs
