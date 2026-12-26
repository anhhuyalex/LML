/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Difference quotients along two rays

For `f` differentiable at `x`, the quotient `(f (x + s δ) - f (x + r δ)) / δ` tends to
`(s - r) f'(x)` as `δ → 0⁺`. Strict differentiability is not needed, since both points move on
prescribed rays.

## Main results

* `HasDerivAt.tendsto_inv_smul_sub_two_points`
-/

public section

open Filter
open scoped Topology

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : 𝕜 → F} {f' : F} {x : 𝕜}

/-- **Difference quotient along two rays**: `(f (x + s δ) - f (x + r δ)) / δ → (s - r) • f'`. -/
theorem HasDerivAt.tendsto_inv_smul_sub_two_points (hf : HasDerivAt f f' x) (s r : 𝕜)
    {l : Filter 𝕜} (hl : l ≤ 𝓝[≠] 0) :
    Tendsto (fun δ => δ⁻¹ • (f (x + s * δ) - f (x + r * δ))) l (𝓝 ((s - r) • f')) := by
  have h (a : 𝕜) : Tendsto (fun δ => δ⁻¹ • (f (x + a * δ) - f x)) l (𝓝 (a • f')) := by
    have h1 : HasDerivAt (fun δ : 𝕜 => x + a * δ) a 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).const_mul a).const_add x
    have h2 : HasDerivAt (fun δ => f (x + a * δ)) (a • f') 0 :=
      HasDerivAt.scomp (g₁ := f) 0 (by simpa using hf) h1
    simpa using h2.tendsto_slope_zero.mono_left hl
  rw [sub_smul]
  refine ((h s).sub (h r)).congr fun δ => ?_
  rw [← smul_sub, sub_sub_sub_cancel_right]
