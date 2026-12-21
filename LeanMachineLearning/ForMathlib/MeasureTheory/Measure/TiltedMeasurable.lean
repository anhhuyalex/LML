/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Measurability of integrals against exponential tilts

Integrals of a jointly measurable observable against the tilts `(η ω).tilted (e ω)` are measurable
in `ω`. The proof uses the measurable family of tilts `TauCeti.measurable_tilted` as a finite
kernel.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Integrals against tilted kernels.** A jointly strongly measurable observable has
strongly measurable integrals against the tilts `(η ω).tilted (e ω)` of an s-finite kernel by a
jointly measurable potential. The tilts form a kernel of mass at most one
(`TauCeti.measurable_tilted`). -/
theorem ProbabilityTheory.Kernel.stronglyMeasurable_integral_tilted {β V : Type*}
    [MeasurableSpace β] [NormedAddCommGroup V] [NormedSpace ℝ V] (η : Kernel Ω β)
    [IsSFiniteKernel η] {e : Ω → β → ℝ} {Y : Ω → β → V}
    (hE : Measurable fun p : Ω × β => e p.1 p.2)
    (hY : StronglyMeasurable fun p : Ω × β => Y p.1 p.2) :
    StronglyMeasurable fun ω => ∫ b, Y ω b ∂((η ω).tilted (e ω)) := by
  let κ : Kernel Ω β := ⟨fun ω => (η ω).tilted (e ω), TauCeti.measurable_tilted η hE⟩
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
