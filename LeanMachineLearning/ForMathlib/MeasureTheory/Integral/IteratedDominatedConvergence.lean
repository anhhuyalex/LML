/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dominated convergence for iterated integrals

`MeasureTheory.tendsto_integral_integral_of_dominated_convergence` is the dominated convergence
theorem for `∫ a, ∫ b, F i (a, b)` along a countably generated filter. The functions `F i` have to
be jointly measurable with a common integrable bound; nothing is assumed about the measurability of
the limit.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

variable {α β ι E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

/-- **Dominated convergence for iterated integrals.** The functions are jointly measurable and have
an integrable bound on the product, and they converge at almost every point of the product. The
limit need not be assumed measurable. -/
theorem tendsto_integral_integral_of_dominated_convergence {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α × β → E} {f : α × β → E} (bound : α × β → ℝ)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) (μ.prod ν))
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ.prod ν, ‖F i x‖ ≤ bound x) (hbi : Integrable bound (μ.prod ν))
    (hlim : ∀ᵐ x ∂μ.prod ν, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ a, ∫ b, F i (a, b) ∂ν ∂μ) l (𝓝 (∫ a, ∫ b, f (a, b) ∂ν ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨x, hx, hx'⟩ := exists_seq_forall_of_frequently (hF.and hb).frequently
  have hfi : Integrable f (μ.prod ν) := by
    refine hbi.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hx' n).1)
      (hlim.mono fun y hy => hy.comp hx)) ?_
    filter_upwards [hlim, ae_all_iff.2 fun n => (hx' n).2] with y hy h2
    exact le_of_tendsto (hy.comp hx).norm (.of_forall h2)
  rw [← integral_prod _ hfi]
  refine (tendsto_integral_filter_of_dominated_convergence bound hF hb hbi hlim).congr' ?_
  filter_upwards [hF, hb] with i h1 h2
  exact integral_prod _ (hbi.mono' h1 h2)

end MeasureTheory
