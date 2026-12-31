/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Convergence of bounded operators on a set with a dense span

A bounded family of continuous linear maps converges pointwise to a given map if it converges on a
set with a dense span. Tau Ceti has this statement for a dense set
(`ContinuousLinearMap.tendsto_apply_of_dense`), and for a dense span with an unknown limit and a
complete target space (`ContinuousLinearMap.exists_tendsto_apply_of_dense_span`). Here the limit is
given, and the target space need not be complete.

## Main declarations

* `ContinuousLinearMap.tendsto_apply_of_dense_span`.
-/

@[expose] public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ X Y : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]

/-- **Pointwise convergence from a dense span.** If the continuous semilinear maps `f i` are
eventually bounded by `C`, and `f i x → g x` for every `x` in a set `D` with a dense span, then
`f i x → g x` for every `x`. -/
theorem tendsto_apply_of_dense_span {ι : Type*} {l : Filter ι} {D : Set X}
    (hD : Dense (Submodule.span 𝕜 D : Set X)) {f : ι → X →SL[σ₁₂] Y} {g : X →SL[σ₁₂] Y} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖f i‖ ≤ C) (h : ∀ x ∈ D, Tendsto (fun i => f i x) l (𝓝 (g x))) (x : X) :
    Tendsto (fun i => f i x) l (𝓝 (g x)) := by
  refine tendsto_apply_of_dense hD hC (fun y hy => ?_) x
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp [tendsto_const_nhds]
  | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
  | smul c y _ hy => simpa only [map_smulₛₗ] using hy.const_smul (σ₁₂ c)

end ContinuousLinearMap
