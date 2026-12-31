/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedZeroTemperature
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The logarithmic Laplace principle on a general measure space

For a function `f` on a measure space `(X, μ)` whose essential supremum is `s₀`, the exponential
growth rate of `∫ exp (n f)` is `s₀`:
`n⁻¹ log ∫ exp (n f) ∂μ → s₀`. This is the `β → ∞` limit of the free entropy of the Boltzmann
measure with energy `-f` (`tendsto_inv_mul_log_integral_exp_neg_mul_atTop`), written in the
maximization form used for Laplace's method.

## Main declarations

* `tendsto_inv_mul_log_integral_exp_mul_atTop`: the limit for a real parameter `β → ∞`.
* `tendsto_inv_mul_log_integral_exp_natCast_mul`: the same along `n : ℕ`.
* `tendsto_inv_mul_log_integral_exp_mul_of_continuousAt`: if `f ≤ f x₀` almost everywhere, `f` is
  continuous at `x₀` and `x₀` belongs to the support of `μ`, the limit is `f x₀`;
  `tendsto_inv_mul_log_integral_exp_mul_of_continuousWithinAt` asks only continuity within a set
  carrying `μ` (for example an endpoint of an interval).

There is no compactness, no finiteness of `μ`, no uniqueness of the maximizer, and no smoothness
of `f` in these statements; those are needed only for the ratio limit
`∫ g e^{n f} / ∫ e^{n f} → g x₀` and for the sharp prefactor of Laplace's method.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {s₀ β₀ : ℝ}

/-- Negating a superlevel set condition, for functions valued in any ordered additive
commutative group. -/
theorem setOf_lt_neg_add_eq_setOf_sub_lt {Y G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {f : Y → G} {s₀ : G} (ε : G) :
    {x | -f x < -s₀ + ε} = {x | s₀ - ε < f x} := by
  ext x
  simp only [mem_ofPred_eq, neg_add_eq_sub, ← neg_sub s₀ ε, neg_lt_neg_iff]

/-- **Logarithmic Laplace principle.** Let `f` be measurable with `f ≤ s₀` almost everywhere, such
that every set `{s₀ - ε < f}` has positive measure (so `s₀` is the essential supremum of `f`) and
`∫ exp (β₀ f) < ∞` for some `β₀`. Then `β⁻¹ log ∫ exp (β f) → s₀` as `β → ∞`. -/
theorem tendsto_inv_mul_log_integral_exp_mul_atTop (hfm : Measurable f) (hf : ∀ᵐ x ∂μ, f x ≤ s₀)
    (hint : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | s₀ - ε < f x}) :
    Tendsto (fun β : ℝ => β⁻¹ * Real.log (∫ x, Real.exp (β * f x) ∂μ)) atTop (𝓝 s₀) := by
  have h := tendsto_inv_mul_log_integral_exp_neg_mul_atTop (μ := μ) (E := fun x => -f x)
    (e₀ := -s₀) (β₀ := β₀) hfm.neg (by filter_upwards [hf] with x hx; linarith)
    (by simpa using hint)
    (fun ε hε => by rw [setOf_lt_neg_add_eq_setOf_sub_lt]; exact hlow ε hε)
  simpa using h

/-- The logarithmic Laplace principle along a sequence `n : ℕ`. -/
theorem tendsto_inv_mul_log_integral_exp_natCast_mul (hfm : Measurable f)
    (hf : ∀ᵐ x ∂μ, f x ≤ s₀) (hint : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | s₀ - ε < f x}) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (∫ x, Real.exp (n * f x) ∂μ)) atTop (𝓝 s₀) :=
  (tendsto_inv_mul_log_integral_exp_mul_atTop hfm hf hint hlow).comp tendsto_natCast_atTop_atTop

section Topological

variable [TopologicalSpace X] {x₀ : X}

/-- **Logarithmic Laplace principle at a point of the support, within a set.** If `μ` is carried
by a set `s`, `f ≤ f x₀` almost everywhere, `f` is continuous within `s` at `x₀`, `x₀` lies in the
support of `μ` and `∫ exp (β₀ f) < ∞` for some `β₀`, then `β⁻¹ log ∫ exp (β f) → f x₀` as
`β → ∞`. The point `x₀` may lie on the boundary of `s` (an endpoint of an interval). -/
theorem tendsto_inv_mul_log_integral_exp_mul_of_continuousWithinAt {s : Set X} (hfm : Measurable f)
    (hf : ∀ᵐ x ∂μ, f x ≤ f x₀) (hs : ∀ᵐ x ∂μ, x ∈ s) (hcont : ContinuousWithinAt f s x₀)
    (hx₀ : x₀ ∈ μ.support) (hint : Integrable (fun x => Real.exp (β₀ * f x)) μ) :
    Tendsto (fun β : ℝ => β⁻¹ * Real.log (∫ x, Real.exp (β * f x) ∂μ)) atTop (𝓝 (f x₀)) := by
  refine tendsto_inv_mul_log_integral_exp_mul_atTop hfm hf hint fun ε hε => ?_
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hcont.eventually (lt_mem_nhds (by linarith : f x₀ - ε < f x₀)))
  refine ((Measure.mem_support_iff_forall x₀).1 hx₀ U hU).trans_le (measure_mono_ae ?_)
  filter_upwards [hs] with x hxs hxU using hUs ⟨hxU, hxs⟩

/-- **Logarithmic Laplace principle at a point of the support.** If `f ≤ f x₀` almost everywhere,
`f` is continuous at `x₀`, `x₀` lies in the support of `μ` and `∫ exp (β₀ f) < ∞` for some `β₀`,
then `β⁻¹ log ∫ exp (β f) → f x₀` as `β → ∞`. -/
theorem tendsto_inv_mul_log_integral_exp_mul_of_continuousAt (hfm : Measurable f)
    (hf : ∀ᵐ x ∂μ, f x ≤ f x₀) (hcont : ContinuousAt f x₀) (hx₀ : x₀ ∈ μ.support)
    (hint : Integrable (fun x => Real.exp (β₀ * f x)) μ) :
    Tendsto (fun β : ℝ => β⁻¹ * Real.log (∫ x, Real.exp (β * f x) ∂μ)) atTop (𝓝 (f x₀)) :=
  tendsto_inv_mul_log_integral_exp_mul_of_continuousWithinAt hfm hf
    (ae_of_all _ fun x => mem_univ x) hcont.continuousWithinAt hx₀ hint

end Topological

end MeasureTheory
