/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The joint law of a parameter and conditionally independent observations

Let the parameter `r` have the density `a` with respect to `μ`. Given `r`, let the observations
`x j` be independent with densities `q j r` with respect to `ρ j`. Then the pair `(r, x)` has the
density `a r * ∏ j, q j r (x j)` with respect to the product measure.

## Main results

* `ProbabilityTheory.compProd_pi_withDensity_eq`: this formula, for a kernel whose values are the
  product measures.
* `ProbabilityTheory.exists_kernel_pi_withDensity`: such a kernel exists.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {R J : Type*} [MeasurableSpace R] [Fintype J] {S : J → Type*}
  [∀ j, MeasurableSpace (S j)]

private theorem measurable_prod_density {q : ∀ j, R → S j → ℝ≥0∞}
    (hq : ∀ j, Measurable (Function.uncurry (q j))) :
    Measurable (Function.uncurry fun r (x : ∀ j, S j) => ∏ j, q j r (x j)) :=
  Finset.measurable_prod _ fun j _ => (hq j).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- The product of the measures with densities `q j r` as a value of a kernel with a density. -/
private theorem pi_withDensity_eq_kernel (ρ : ∀ j, Measure (S j)) [∀ j, SigmaFinite (ρ j)]
    {q : ∀ j, R → S j → ℝ≥0∞} (hq : ∀ j, Measurable (Function.uncurry (q j)))
    [∀ j r, SigmaFinite ((ρ j).withDensity (q j r))] (r : R) :
    (Measure.pi fun j => (ρ j).withDensity (q j r)) =
      (Kernel.const R (Measure.pi ρ)).withDensity (fun r x => ∏ j, q j r (x j)) r := by
  rw [Kernel.withDensity_apply _ (measurable_prod_density hq), Kernel.const_apply]
  exact TauCeti.pi_withDensity ρ fun j => (hq j).of_uncurry_left

/-- **Products of measures with measurable densities form a kernel**, if the densities `q j r` are
jointly measurable in the parameter `r` and the coordinate. -/
theorem exists_kernel_pi_withDensity (ρ : ∀ j, Measure (S j)) [∀ j, SigmaFinite (ρ j)]
    {q : ∀ j, R → S j → ℝ≥0∞} (hq : ∀ j, Measurable (Function.uncurry (q j)))
    [∀ j r, SigmaFinite ((ρ j).withDensity (q j r))] :
    ∃ κ : Kernel R (∀ j, S j), ∀ r, κ r = Measure.pi fun j => (ρ j).withDensity (q j r) :=
  ⟨_, fun r => (pi_withDensity_eq_kernel ρ hq r).symm⟩

/-- **The density of a parameter with conditionally independent observations.** The parameter has
the density `a` with respect to `μ`. The values of the kernel `κ` are the products of the measures
with densities `q j r` with respect to `ρ j`. Then the joint law has the density
`a r * ∏ j, q j r (x j)`. -/
theorem compProd_pi_withDensity_eq {μ : Measure R} [SFinite μ] {ρ : ∀ j, Measure (S j)}
    [∀ j, SigmaFinite (ρ j)] {a : R → ℝ≥0∞} (ha : Measurable a) {q : ∀ j, R → S j → ℝ≥0∞}
    (hq : ∀ j, Measurable (Function.uncurry (q j)))
    [∀ j r, SigmaFinite ((ρ j).withDensity (q j r))] {κ : Kernel R (∀ j, S j)} [IsSFiniteKernel κ]
    (hκ : ∀ r, κ r = Measure.pi fun j => (ρ j).withDensity (q j r)) :
    μ.withDensity a ⊗ₘ κ =
      (μ.prod (Measure.pi ρ)).withDensity fun p => a p.1 * ∏ j, q j p.1 (p.2 j) := by
  have h : κ = (Kernel.const R (Measure.pi ρ)).withDensity fun r x => ∏ j, q j r (x j) :=
    Kernel.ext fun r => (hκ r).trans (pi_withDensity_eq_kernel ρ hq r)
  have : IsSFiniteKernel ((Kernel.const R (Measure.pi ρ)).withDensity
      fun r x => ∏ j, q j r (x j)) := h ▸ inferInstance
  rw [h, Measure.withDensity_compProd_withDensity ha (measurable_prod_density hq),
    Measure.compProd_const]

end ProbabilityTheory
