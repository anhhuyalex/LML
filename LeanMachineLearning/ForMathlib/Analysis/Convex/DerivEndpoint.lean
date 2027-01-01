/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv

/-!
# The derivative of a convex function at an endpoint

If a convex function on `[a, b)` is differentiable in the interior and has a right derivative at
`a`, then its derivative converges to the right derivative. So the function is continuously
differentiable up to the endpoint.

## Main results

* `ConvexOn.tendsto_deriv_nhdsGT`.
-/

public section

open Filter Set Topology

/-- **The derivative of a convex function is continuous at the left endpoint** of its domain, if the
right derivative exists there. The derivative at `x` lies between the slopes of the chords over
`[a, x]` and `[x, 2 x - a]`, and both converge to the right derivative. -/
theorem ConvexOn.tendsto_deriv_nhdsGT {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Ico a b) f) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hm : HasDerivWithinAt f m (Ici a) a) : Tendsto (deriv f) (𝓝[>] a) (𝓝 m) := by
  have hs : Tendsto (slope f a) (𝓝[>] a) (𝓝 m) := by
    simpa only [Ici_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.1 hm
  have h2 : Tendsto (fun x ↦ a + 2 * (x - a)) (𝓝[>] a) (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun x ↦ a + 2 * (x - a) := by fun_prop
      simpa using (h.tendsto a).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hu : Tendsto (fun x ↦ 2 * slope f a (a + 2 * (x - a)) - slope f a x) (𝓝[>] a) (𝓝 m) := by
    simpa [two_mul] using ((hs.comp h2).const_mul 2).sub hs
  have hmid : a < (a + b) / 2 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hu ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT hmid] with x hx
  · exact hf.slope_le_deriv ⟨le_rfl, hab⟩ ⟨hx.1.le, by linarith [hx.2]⟩ hx.1
      (hd.differentiableAt (Ioo_mem_nhds hx.1 (by linarith [hx.2])))
  · have hx0 : 0 < x - a := sub_pos.2 hx.1
    refine (hf.deriv_le_slope (y := a + 2 * (x - a)) ⟨hx.1.le, by linarith [hx.2]⟩
      ⟨by linarith, by linarith [hx.2]⟩ (by linarith)
      (hd.differentiableAt (Ioo_mem_nhds hx.1 (by linarith [hx.2])))).trans_eq ?_
    simp only [slope_def_field]
    have h3 : a + 2 * (x - a) - x = x - a := by ring
    have h4 : a + 2 * (x - a) - a = 2 * (x - a) := by ring
    rw [h3, h4]
    field_simp
    ring
