/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpectedTiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Change of coordinates in a quenched replica average

`integral_integral_tilted_comp_of_map_eq` transports a quenched Gibbs average along measurable
maps of the disorder and of the base space. The replica version below applies it to the product
space of `R` replicas, whose Gibbs law is the tilt of the product law by the summed energy.

* `MeasureTheory.integral_integral_pi_tilted_comp_of_map_eq`: the replica statement.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Change of coordinates in a quenched replica average.** If `Tz`, `Tξ` push the disorder law
`ρ` and the base law `ν` to `ρ₀` and `ν₀`, then the `ρ`-average of the `R`-replica average of
`h (Tz z) (Tξ ∘ τ)` for the Gibbs law with energy `γ (Tz z) (Tξ ξ)` equals the same average computed
on the coordinate spaces. This is `integral_integral_tilted_comp_of_map_eq` for `R` replicas. -/
theorem integral_integral_pi_tilted_comp_of_map_eq {Z Ξ Z₀ Ξ₀ R : Type*} [MeasurableSpace Z]
    [MeasurableSpace Ξ] [MeasurableSpace Z₀] [MeasurableSpace Ξ₀] [Fintype R] {ρ : Measure Z}
    {ν : Measure Ξ} {ρ₀ : Measure Z₀} {ν₀ : Measure Ξ₀} [SigmaFinite ν] [SigmaFinite ν₀]
    {Tz : Z → Z₀} {Tξ : Ξ → Ξ₀} (hTz : Measurable Tz) (hTξ : Measurable Tξ)
    (hρ : ρ.map Tz = ρ₀) (hν : ν.map Tξ = ν₀) {h : Z₀ → (R → Ξ₀) → ℝ} {γ : Z₀ → Ξ₀ → ℝ}
    (hh : Measurable fun p : Z₀ × (R → Ξ₀) => h p.1 p.2)
    (hγ : Measurable fun p : Z₀ × Ξ₀ => γ p.1 p.2) :
    ∫ z, ∫ τ, h (Tz z) (fun r => Tξ (τ r))
        ∂(Measure.pi fun _ : R => ν.tilted fun ξ => γ (Tz z) (Tξ ξ)) ∂ρ =
      ∫ z, ∫ τ, h z τ ∂(Measure.pi fun _ : R => ν₀.tilted (γ z)) ∂ρ₀ := by
  have hpi : (Measure.pi fun _ : R => ν).map (fun τ r => Tξ (τ r)) =
      Measure.pi fun _ : R => ν₀ := by
    have : SigmaFinite (ν.map Tξ) := hν ▸ inferInstance
    rw [Measure.pi_map_pi (fun _ => hTξ.aemeasurable), hν]
  have hTξ' : Measurable fun (τ : R → Ξ) (r : R) => Tξ (τ r) :=
    measurable_pi_iff.2 fun r => hTξ.comp (measurable_pi_apply r)
  have hγ' : Measurable fun p : Z₀ × (R → Ξ₀) => ∑ r, γ p.1 (p.2 r) :=
    Finset.measurable_sum _ fun r _ =>
      hγ.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
  have h1 := integral_integral_tilted_comp_of_map_eq (ρ := ρ) (ν := Measure.pi fun _ : R => ν)
    (ρ₀ := ρ₀) (ν₀ := Measure.pi fun _ : R => ν₀) (Tz := Tz)
    (Tξ := fun (τ : R → Ξ) (r : R) => Tξ (τ r)) hTz hTξ' hρ hpi (h := h)
    (γ := fun z₀ σ => ∑ r, γ z₀ (σ r)) hh hγ'
  simp only [pi_tilted_eq_tilted_pi]
  exact h1

end MeasureTheory
