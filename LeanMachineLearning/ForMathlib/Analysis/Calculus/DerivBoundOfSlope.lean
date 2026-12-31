/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Bounds of a derivative from bounds of the slopes along a filter

Let `G` have the derivative `d` at `c` within a set `s`, and let the points `x i ∈ s` tend to `c`.
If the slope of `G` between `c` and `x i` is at most `ρ i`, and `ρ i → r`, then `d ≤ r`. The bound
of the slope is written without a division, so its direction depends on the side of `c`.

The last result is for points `x i = m ρ` with a strictly increasing function `m`. If
`G (m ρ) - G (m r) ≤ ρ (m ρ - m r)` for all `ρ` near `r`, then the derivative of `G` at `m r` is
`r`. This is the equation for a minimizer of `F - G` if `F` is a function whose slopes satisfy
`F (m ρ) - F (m r) ≤ ρ (m ρ - m r)`, for example a convex function with the derivative `m⁻¹`. The
function `F` need not be differentiable.

## Main results

* `HasDerivWithinAt.le_of_tendsto_of_sub_le_mul`: an upper bound from points on the right.
* `HasDerivWithinAt.ge_of_tendsto_of_sub_le_mul`: a lower bound from points on the left.
* `HasDerivWithinAt.le_and_ge_of_strictMonoOn_of_sub_le_mul`: the two bounds for a strictly
  increasing function.
-/

@[expose] public section

open Filter Set Topology

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {G : 𝕜 → 𝕜} {c d r : 𝕜} {s : Set 𝕜} {l : Filter ι} [l.NeBot] {x ρ : ι → 𝕜}

/-- **An upper bound of a derivative from points on the right.** If `x i ∈ s` tends to `c`, if
`x i > c` and `G (x i) - G c ≤ ρ i (x i - c)`, and if `ρ i → r`, then the derivative of `G` at `c`
within `s` is at most `r`. -/
theorem HasDerivWithinAt.le_of_tendsto_of_sub_le_mul [OrderClosedTopology 𝕜]
    (hG : HasDerivWithinAt G d s c) (hx : Tendsto x l (𝓝 c)) (hρ : Tendsto ρ l (𝓝 r))
    (h : ∀ᶠ i in l, x i ∈ s ∧ c < x i ∧ G (x i) - G c ≤ ρ i * (x i - c)) : d ≤ r := by
  refine le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 hG).comp
    (tendsto_nhdsWithin_iff.2 ⟨hx, h.mono fun i hi => ⟨hi.1, hi.2.1.ne'⟩⟩)) hρ
      (h.mono fun i hi => ?_)
  rw [Function.comp_apply, slope_def_field, div_le_iff₀ (sub_pos.2 hi.2.1)]
  exact hi.2.2

/-- **A lower bound of a derivative from points on the left.** If `x i ∈ s` tends to `c`, if
`x i < c` and `G (x i) - G c ≤ ρ i (x i - c)`, and if `ρ i → r`, then the derivative of `G` at `c`
within `s` is at least `r`. -/
theorem HasDerivWithinAt.ge_of_tendsto_of_sub_le_mul [OrderClosedTopology 𝕜]
    (hG : HasDerivWithinAt G d s c) (hx : Tendsto x l (𝓝 c)) (hρ : Tendsto ρ l (𝓝 r))
    (h : ∀ᶠ i in l, x i ∈ s ∧ x i < c ∧ G (x i) - G c ≤ ρ i * (x i - c)) : r ≤ d := by
  refine le_of_tendsto_of_tendsto hρ ((hasDerivWithinAt_iff_tendsto_slope.1 hG).comp
    (tendsto_nhdsWithin_iff.2 ⟨hx, h.mono fun i hi => ⟨hi.1, hi.2.1.ne⟩⟩)) (h.mono fun i hi => ?_)
  rw [Function.comp_apply, slope_def_field, le_div_iff_of_neg (sub_neg.2 hi.2.1)]
  exact hi.2.2

/-- **The derivative at a value of a strictly increasing function.** Let `m` be strictly increasing
on `t` and continuous at `r ∈ t` within `t`, with values in `s`, and suppose that
`G (m ρ) - G (m r) ≤ ρ (m ρ - m r)` for all `ρ ∈ t` near `r`. If `t` has points on the right of `r`
that accumulate at `r`, then the derivative of `G` at `m r` within `s` is at most `r`. If it has
such points on the left, then the derivative is at least `r`. -/
theorem HasDerivWithinAt.le_and_ge_of_strictMonoOn_of_sub_le_mul [OrderClosedTopology 𝕜]
    {m : 𝕜 → 𝕜} {t : Set 𝕜} (hG : HasDerivWithinAt G d s (m r)) (hm : StrictMonoOn m t)
    (hmc : ContinuousWithinAt m t r) (hr : r ∈ t) (hs : MapsTo m t s)
    (h : ∀ᶠ ρ in 𝓝[t] r, G (m ρ) - G (m r) ≤ ρ * (m ρ - m r)) :
    ((𝓝[t ∩ Ioi r] r).NeBot → d ≤ r) ∧ ((𝓝[t ∩ Iio r] r).NeBot → r ≤ d) := by
  refine ⟨fun _ => hG.le_of_tendsto_of_sub_le_mul (l := 𝓝[t ∩ Ioi r] r)
      (hmc.mono inter_subset_left) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_,
    fun _ => hG.ge_of_tendsto_of_sub_le_mul (l := 𝓝[t ∩ Iio r] r)
      (hmc.mono inter_subset_left) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_⟩ <;>
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono r inter_subset_left h] with ρ hρ h
  · exact ⟨hs hρ.1, hm hr hρ.1 hρ.2, h⟩
  · exact ⟨hs hρ.1, hm hρ.1 hr hρ.2, h⟩
