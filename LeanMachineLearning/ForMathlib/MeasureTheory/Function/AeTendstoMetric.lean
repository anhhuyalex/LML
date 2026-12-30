/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Almost everywhere convergence in a metric space

## Main results

* `MeasureTheory.ae_tendsto_iff_forall_ae_eventually_dist_lt`: almost everywhere convergence can be
  shown separately for every `ε > 0`, with an exceptional null set that depends on `ε`.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- **Almost everywhere convergence, one `ε` at a time.** The functions `f i` converge to `g` almost
everywhere if and only if for every `ε > 0`, almost everywhere, `dist (f i x) (g x) < ε` holds
eventually. The filter need not be countably generated. -/
theorem ae_tendsto_iff_forall_ae_eventually_dist_lt {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [PseudoMetricSpace E] {l : Filter ι} {f : ι → Ω → E} {g : Ω → E} :
    (∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x))) ↔
      ∀ ε > 0, ∀ᵐ x ∂μ, ∀ᶠ i in l, dist (f i x) (g x) < ε := by
  refine ⟨fun h ε hε => h.mono fun x hx => Metric.tendsto_nhds.1 hx ε hε, fun h => ?_⟩
  filter_upwards [ae_all_iff.2 fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)] with x hx
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hx n).mono fun i hi => hi.trans hn

end MeasureTheory
