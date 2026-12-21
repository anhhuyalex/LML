/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Measurability of exponential tilts

The measurability proofs are adapted from TauCeti's
`TauCeti/MeasureTheory/Measure/Tilted.lean`. The integral theorem uses the resulting measurable
family as a finite kernel.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A jointly measurable potential tilts an s-finite kernel into a measurable family of
measures. Adapted from TauCeti's `TauCeti.measurable_tilted`. -/
theorem ProbabilityTheory.Kernel.measurable_tilted (κ : Kernel Ω α) [IsSFiniteKernel κ]
    {e : Ω → α → ℝ} (he : Measurable (Function.uncurry e)) :
    Measurable fun ω => (κ ω).tilted (e ω) := by
  have hZ : Measurable fun ω => ∫ a, Real.exp (e ω a) ∂κ ω :=
    (he.exp.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  let w (ω : Ω) (a : α) := ENNReal.ofReal (Real.exp (e ω a) / ∫ b, Real.exp (e ω b) ∂κ ω)
  have hw : Measurable (Function.uncurry w) :=
    (he.exp.div (hZ.comp measurable_fst)).ennreal_ofReal
  have h (ω : Ω) : (κ ω).tilted (e ω) = Kernel.withDensity κ w ω := by
    rw [Kernel.withDensity_apply κ hw]
    rfl
  simpa only [h] using (Kernel.withDensity κ w).measurable


/-- **Integrals against tilted kernels.** A jointly strongly measurable observable has
strongly measurable integrals against the tilts `(η ω).tilted (e ω)` of an s-finite kernel by a
jointly measurable potential. The tilts form a kernel of mass at most one
(`Kernel.measurable_tilted`). -/
theorem ProbabilityTheory.Kernel.stronglyMeasurable_integral_tilted {β V : Type*}
    [MeasurableSpace β] [NormedAddCommGroup V] [NormedSpace ℝ V] (η : Kernel Ω β)
    [IsSFiniteKernel η] {e : Ω → β → ℝ} {Y : Ω → β → V}
    (hE : Measurable fun p : Ω × β => e p.1 p.2)
    (hY : StronglyMeasurable fun p : Ω × β => Y p.1 p.2) :
    StronglyMeasurable fun ω => ∫ b, Y ω b ∂((η ω).tilted (e ω)) := by
  let κ : Kernel Ω β := ⟨fun ω => (η ω).tilted (e ω), η.measurable_tilted hE⟩
  have : IsFiniteKernel κ :=
    ⟨1, ENNReal.one_lt_top, fun ω => prob_le_one (μ := (η ω).tilted (e ω))⟩
  exact hY.integral_kernel_prod_right' (κ := κ)

/-- A jointly strongly measurable observable has strongly measurable tilted integrals: the case
of a constant kernel in `Kernel.stronglyMeasurable_integral_tilted`, for a measure that need not
be s-finite. -/
theorem MeasureTheory.stronglyMeasurable_integral_tilted_dep {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {μ : Measure α} {e : Ω → α → ℝ} {Y : Ω → α → V}
    (hE : Measurable fun p : Ω × α => e p.1 p.2)
    (hY : StronglyMeasurable fun p : Ω × α => Y p.1 p.2) :
    StronglyMeasurable fun ω => ∫ a, Y ω a ∂(μ.tilted (e ω)) := by
  let κ : Kernel Ω α := ⟨fun ω => μ.tilted (e ω), μ.measurable_tilted hE⟩
  have : IsFiniteKernel κ :=
    ⟨1, ENNReal.one_lt_top, fun ω => prob_le_one (μ := μ.tilted (e ω))⟩
  exact hY.integral_kernel_prod_right' (κ := κ)
