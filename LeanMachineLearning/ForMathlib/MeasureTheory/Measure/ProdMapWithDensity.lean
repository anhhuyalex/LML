/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Images of a product measure under a map that rescales the first factor

Let the maps `x ↦ a (x, t)` multiply the measure `μ` by a constant `w t` that depends on `t`. Then
the map `(x, t) ↦ (a (x, t), Φ t)` sends `μ ⊗ τ` to the product of `μ` with the image under `Φ` of
the measure with density `w` with respect to `τ`. For example, `μ` can be a homogeneous measure on
`(0, ∞)` and `a (x, t) = x * X t` for a positive function `X`.

## Main statements

* `MeasureTheory.Measure.prod_map_eq_prod_map_withDensity`
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- If `x ↦ a (x, t)` maps `μ` to `w t • μ` for `τ`-almost every `t`, then
`(x, t) ↦ (a (x, t), Φ t)` maps `μ ⊗ τ` to `μ ⊗ Φ_* (w τ)`. -/
theorem Measure.prod_map_eq_prod_map_withDensity {E T S : Type*} [MeasurableSpace E]
    [MeasurableSpace T] [MeasurableSpace S] (μ : Measure E) [SFinite μ] (τ : Measure T) [SFinite τ]
    {a : E × T → E} (ha : Measurable a) {w : T → ℝ≥0∞} (hw : Measurable w)
    (hact : ∀ᵐ t ∂τ, μ.map (fun x => a (x, t)) = w t • μ) {Φ : T → S} (hΦ : Measurable Φ) :
    (μ.prod τ).map (fun p => (a p, Φ p.2)) = μ.prod ((τ.withDensity w).map Φ) := by
  ext A hA
  have hg : Measurable fun p : E × T => (a p, Φ p.2) := ha.prodMk (hΦ.comp measurable_snd)
  rw [Measure.map_apply hg hA, Measure.prod_apply_symm (hg hA), Measure.prod_apply_symm hA,
    lintegral_map (measurable_measure_prodMk_right hA) hΦ,
    lintegral_withDensity_eq_lintegral_mul _ hw
      (g := fun t => μ ((fun x => (x, Φ t)) ⁻¹' A)) ((measurable_measure_prodMk_right hA).comp hΦ)]
  refine lintegral_congr_ae (hact.mono fun t ht => ?_)
  have h := congrArg (fun m : Measure E => m ((fun x => (x, Φ t)) ⁻¹' A)) ht
  have hat : Measurable fun x => a (x, t) := ha.comp measurable_prodMk_right
  rwa [Measure.map_apply hat (hA.preimage measurable_prodMk_right)] at h

end MeasureTheory
