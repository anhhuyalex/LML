/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral over a set where a function is large

If `f` is integrable, then the integral of `f` over the set `{r < c}` tends to `0` for `r → ∞`, for
every measurable function `c`.

## Main results

* `MeasureTheory.Integrable.tendsto_integral_indicator_lt_atTop`
-/

public section

open Filter Topology

namespace MeasureTheory

/-- The integral of an integrable function over the set where `c` is larger than `r` tends to `0`
for `r → ∞`. -/
theorem Integrable.tendsto_integral_indicator_lt_atTop {X E R : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder R]
    [(atTop : Filter R).IsCountablyGenerated] {f : X → E} {c : X → R}
    (hf : Integrable f μ) (hc : ∀ r, MeasurableSet {x | r < c x}) :
    Tendsto (fun r => ∫ x, {x | r < c x}.indicator f x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun r => {x | r < c x}.indicator f) (f := fun _ => 0) (fun x => ‖f x‖)
    (.of_forall fun r => hf.aestronglyMeasurable.indicator (hc r))
    (.of_forall fun r => ae_of_all _ fun x => norm_indicator_le_norm_self f x) hf.norm
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop (c x)).mono fun r hr =>
      (Set.indicator_of_notMem (s := {x | r < c x}) (fun h => (h.trans_le hr).false) f).symm))
  rwa [integral_zero] at h

end MeasureTheory
