/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurability of kernel averages with a parameter

Mathlib shows that `a ↦ ∫ c, f a c ∂κ a` is measurable for a kernel `κ`. Here the function depends
on a second variable `b` that the kernel does not see, and the kernel average is inserted in a
nonlinear function before it is averaged over `b`. An example is the mean free energy
`𝔼 log ∫ exp (g s) dG(s)` as a function of the measure `G`.

## Main declarations

* `MeasureTheory.StronglyMeasurable.integral_of_measurable`: the same for a measurable family of
  measures, without a bundled kernel.
* `Measurable.measure_prod`: the product of two measurable families of finite measures.
* `MeasureTheory.StronglyMeasurable.integral_kernel_param`.
* `MeasureTheory.StronglyMeasurable.integral_comp_integral_kernel`.
-/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory

variable {α β γ E F : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Kernel α γ} [IsSFiniteKernel κ]

/-- The integral of `f a` with respect to a random probability measure `m a` is a measurable
function of `a`. -/
theorem StronglyMeasurable.integral_of_measurable {m : α → Measure β}
    [∀ a, IsZeroOrProbabilityMeasure (m a)] (hm : Measurable m) {f : α → β → E}
    (hf : StronglyMeasurable f.uncurry) : StronglyMeasurable fun a => ∫ b, f a b ∂m a := by
  let κ : Kernel α β := ⟨m, hm⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun _ => prob_le_one⟩
  exact hf.integral_kernel_prod_right (κ := κ)

/-- The product of two finite measures that depend measurably on `a` depends measurably on `a`. -/
theorem _root_.Measurable.measure_prod {μ : α → Measure β} {ν : α → Measure γ}
    [∀ a, IsFiniteMeasure (μ a)] [∀ a, IsFiniteMeasure (ν a)] (hμ : Measurable μ)
    (hν : Measurable ν) : Measurable fun a => (μ a).prod (ν a) :=
  have hμ' : Measurable fun a => (⟨μ a, inferInstance⟩ : FiniteMeasure β) := hμ.subtype_mk
  have hν' : Measurable fun a => (⟨ν a, inferInstance⟩ : FiniteMeasure γ) := hν.subtype_mk
  FiniteMeasure.measurable_fun_prod.comp (hμ'.prodMk hν')

/-- The integral of a function of `(a, b, c)` in the variable `c`, with respect to a kernel that
depends on `a`, is jointly measurable in `(a, b)`. -/
theorem StronglyMeasurable.integral_kernel_param {f : α → β → γ → E}
    (hf : StronglyMeasurable fun p : (α × β) × γ => f p.1.1 p.1.2 p.2) :
    StronglyMeasurable fun p : α × β => ∫ c, f p.1 p.2 c ∂κ p.1 := by
  simpa only [Kernel.prodMkRight_apply] using
    hf.integral_kernel_prod_right' (κ := Kernel.prodMkRight β κ)

/-- A function of a kernel average, averaged over a second variable `b`, is measurable in the
parameter of the kernel. -/
theorem StronglyMeasurable.integral_comp_integral_kernel [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure β} [SFinite P] {ψ : E → F}
    (hψ : StronglyMeasurable ψ) {f : α → β → γ → E}
    (hf : StronglyMeasurable fun p : (α × β) × γ => f p.1.1 p.1.2 p.2) :
    StronglyMeasurable fun a => ∫ b, ψ (∫ c, f a b c ∂κ a) ∂P :=
  (hψ.comp_measurable (hf.integral_kernel_param (κ := κ)).measurable).integral_prod_right'

end MeasureTheory
