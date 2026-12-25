/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Adding a convergent deterministic sequence to a sequence converging in distribution

Mathlib's Slutsky theorem asks for all the random variables to live on one probability space.
For a deterministic shift this is not needed, as for the rows of a triangular array. The
statement is for sequences, which is what Lévy's continuity theorem in Mathlib covers.

## Main results

* `MeasureTheory.TendstoInDistribution.add_tendsto_const`.
-/

public section

open Filter Complex
open scoped Topology RealInnerProductSpace

namespace MeasureTheory

variable {E Ω' : Type*} {Ω : ℕ → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {X : (i : ℕ) → Ω i → E} {Z : Ω' → E}

omit [FiniteDimensional ℝ E] in
private lemma charFun_map_add_right {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    {Y : Ω₀ → E} (hY : AEMeasurable Y ν) (b u : E) :
    charFun (ν.map fun ω => Y ω + b) u = charFun (ν.map Y) u * cexp (⟪b, u⟫ * I) := by
  rw [← charFun_map_add_const, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY]
  rfl

/-- If `Xᵢ → Z` in distribution and `aᵢ → c`, then `Xᵢ + aᵢ → Z + c` in distribution. -/
theorem TendstoInDistribution.add_tendsto_const (h : TendstoInDistribution X atTop Z μ μ')
    {a : ℕ → E} {c : E} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInDistribution (fun i ω => X i ω + a i) atTop (fun ω => Z ω + c) μ μ' where
  forall_aemeasurable i := (h.forall_aemeasurable i).add_const _
  aemeasurable_limit := h.aemeasurable_limit.add_const _
  tendsto := by
    have h' := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h.tendsto
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun u => ?_
    simp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk] at h' ⊢
    rw [charFun_map_add_right h.aemeasurable_limit]
    simp only [fun i => charFun_map_add_right (h.forall_aemeasurable i)]
    refine (h' u).mul ?_
    have hc : Continuous fun b : E => cexp (⟪b, u⟫ * I) := by fun_prop
    exact (hc.tendsto c).comp ha

end MeasureTheory
