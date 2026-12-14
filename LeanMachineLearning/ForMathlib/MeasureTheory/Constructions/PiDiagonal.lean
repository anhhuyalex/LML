/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The diagonal of independent copies has the product of the marginals as its law

If `τ k`, `k ∈ ι`, are independent copies of a random configuration `σ : ι → X` of law `G`, then
the diagonal `(τ k k)_k` has the law of independent coordinates with the marginals of `G`:
`Measure.pi fun _ => G` pushed forward by `τ ↦ (τ k k)_k` is `Measure.pi fun k => G.map (eval k)`.
This identifies the "product measure with the means of `G`" of Talagrand's (6.42) (replica `k` read
at site `k`) with the product of the marginals.

* `MeasureTheory.map_diag_pi`: the law of the diagonal.
* `MeasureTheory.integral_diag_pi`: the corresponding change of variables.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- The law of the diagonal `(τ k k)_k` of independent copies `τ k ~ G` is the product of the
marginals of `G`. -/
theorem map_diag_pi (G : Measure (ι → X)) [IsFiniteMeasure G] :
    (Measure.pi fun _ : ι => G).map (fun τ : ι → ι → X => fun k => τ k k) =
      Measure.pi fun k : ι => G.map (fun σ : ι → X => σ k) :=
  Measure.pi_map_pi (μ := fun _ : ι => G) (f := fun (k : ι) (σ : ι → X) => σ k)
    fun k => (measurable_pi_apply k).aemeasurable

/-- **The diagonal of independent copies.** For a strongly measurable `Φ`,
`∫ Φ(τ k k) d(⊗ G) = ∫ Φ d(⊗_k G.map (eval k))`. -/
theorem integral_diag_pi (G : Measure (ι → X)) [IsFiniteMeasure G] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : (ι → X) → E} (hΦ : StronglyMeasurable Φ) :
    ∫ τ : ι → ι → X, Φ (fun k => τ k k) ∂(Measure.pi fun _ : ι => G) =
      ∫ ρ, Φ ρ ∂Measure.pi fun k : ι => G.map (fun σ : ι → X => σ k) := by
  have hd : Measurable fun τ : ι → ι → X => fun k => τ k k :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply k).comp (measurable_pi_apply k)
  rw [← map_diag_pi G]
  exact (integral_map (μ := Measure.pi fun _ : ι => G) hd.aemeasurable
    hΦ.aestronglyMeasurable).symm

end MeasureTheory
