/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Convolution of a finite atomic measure with a measure with density

The convolution of `∑ ω, c ω • δ_{x ω}` with `μ.withDensity g` has density
`z ↦ ∑ ω, c ω * g (z - x ω)` with respect to a left-invariant `μ`: each atom translates the density.

* `MeasureTheory.Measure.sum_smul_dirac_conv_withDensity`.
-/

@[expose] public section

open MeasureTheory Measure
open scoped ENNReal

namespace MeasureTheory.Measure

/-- **Finite mixture of translated densities.** For a finite family of atoms `x ω` with weights
`c ω`, `(∑ ω, c ω • δ_{x ω}) ∗ μ.withDensity g = μ.withDensity (z ↦ ∑ ω, c ω * g (z - x ω))`, for
a translation-invariant `μ` on a commutative group. -/
theorem sum_smul_dirac_conv_withDensity {G Ω : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] [Fintype Ω] (x : Ω → G) (c : Ω → ℝ≥0∞) {g : G → ℝ≥0∞}
    (hg : Measurable g) :
    (∑ ω, c ω • dirac (x ω)) ∗ μ.withDensity g =
      μ.withDensity fun z => ∑ ω, c ω * g (z - x ω) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have inner : ∀ a : G, ∫⁻ y, φ (a + y) ∂μ.withDensity g = ∫⁻ z, g (z - a) * φ z ∂μ := fun a => by
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (by fun_prop),
      ← lintegral_add_left_eq_self (fun z => g (z - a) * φ z) a]
    simp
  rw [lintegral_conv hφ, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hφ]
  simp_rw [inner]
  rw [lintegral_finsetSum_measure]
  have hF : Measurable fun a : G => ∫⁻ z, g (z - a) * φ z ∂μ :=
    ((hg.comp (measurable_snd.sub measurable_fst)).mul
      (hφ.comp measurable_snd)).lintegral_prod_right'
  simp only [lintegral_smul_measure, lintegral_dirac' _ hF]
  simp only [Pi.mul_apply, Finset.sum_mul]
  rw [lintegral_finsetSum _ (fun ω _ => by fun_prop)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_eq_mul, ← lintegral_const_mul _ (by fun_prop)]
  simp [mul_assoc]

end MeasureTheory.Measure
