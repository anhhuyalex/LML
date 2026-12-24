/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Lévy's convergence theorem on a finite product

Mathlib states the theorem for a finite-dimensional inner product space. A finite product
`∀ i, E i` carries the sup norm, so the characteristic function is taken after the map
`WithLp.toLp 2` into the Hilbert product `PiLp 2 E`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

/-- Lévy's convergence theorem for sequences; `tendsto_pi_iff_tendsto_charFun` is more general. -/
private theorem tendsto_atTop_pi_iff_tendsto_charFun {μ : ℕ → ProbabilityMeasure (∀ i, E i)}
    {μ₀ : ProbabilityMeasure (∀ i, E i)} :
    Tendsto μ atTop (𝓝 μ₀) ↔ ∀ t : PiLp 2 E, Tendsto
      (fun n => charFun ((μ n : Measure (∀ i, E i)).map (WithLp.toLp 2)) t) atTop
      (𝓝 (charFun ((μ₀ : Measure (∀ i, E i)).map (WithLp.toLp 2)) t)) := by
  have h : Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n => (μ n).map (WithLp.toLp 2 : (∀ i, E i) → PiLp 2 E)) atTop
        (𝓝 (μ₀.map (WithLp.toLp 2))) := by
    refine ⟨fun h => tendsto_map_of_tendsto_of_continuous _ _ h (PiLp.continuous_toLp 2 E),
      fun h => ?_⟩
    have hback (ν : ProbabilityMeasure (∀ i, E i)) :
        (ν.map (WithLp.toLp 2 : (∀ i, E i) → PiLp 2 E)).map WithLp.ofLp = ν := by
      refine Subtype.ext ?_
      change ((ν : Measure (∀ i, E i)).map _).map _ = _
      rw [Measure.map_map (PiLp.continuous_ofLp 2 E).measurable
        (PiLp.continuous_toLp 2 E).measurable]
      exact Measure.map_id
    simpa only [hback] using
      tendsto_map_of_tendsto_of_continuous _ _ h (PiLp.continuous_ofLp 2 E)
  rw [h, tendsto_iff_tendsto_charFun]
  rfl

/-- **Lévy's convergence theorem** on a finite product of finite-dimensional inner product
spaces, along a countably generated filter. -/
theorem tendsto_pi_iff_tendsto_charFun {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {μ : I → ProbabilityMeasure (∀ i, E i)} {μ₀ : ProbabilityMeasure (∀ i, E i)} :
    Tendsto μ l (𝓝 μ₀) ↔ ∀ t : PiLp 2 E, Tendsto
      (fun n => charFun ((μ n : Measure (∀ i, E i)).map (WithLp.toLp 2)) t) l
      (𝓝 (charFun ((μ₀ : Measure (∀ i, E i)).map (WithLp.toLp 2)) t)) := by
  simp only [tendsto_iff_seq_tendsto (k := l)]
  exact ⟨fun h t u hu => tendsto_atTop_pi_iff_tendsto_charFun.1 (h u hu) t,
    fun h u hu => tendsto_atTop_pi_iff_tendsto_charFun.2 fun t => h t u hu⟩

end MeasureTheory.ProbabilityMeasure
