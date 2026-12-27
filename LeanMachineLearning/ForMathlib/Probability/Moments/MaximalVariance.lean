/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The maximal variance of a continuous linear functional

Let `μ` be a finite measure with finite second moment on a normed space `E`. The variances of the
continuous linear functionals of norm at most `1` are bounded. If `E` is separable, then the
largest variance is attained, since the variance is sequentially continuous for the weak-* topology
on bounded sets.

## Main results

* `ProbabilityTheory.tendsto_variance_strongDual`: weak-* sequential continuity of the variance.
* `ProbabilityTheory.exists_forall_variance_strongDual_le`: the maximal variance is attained.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.18 (d).
-/

open Filter MeasureTheory Metric Set
open scoped Topology

public section

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasure μ]

/-- The variance of a continuous linear functional is sequentially continuous for the pointwise
convergence on bounded sets of the dual space. -/
theorem tendsto_variance_strongDual (hμ : MemLp id 2 μ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {φ : ι → StrongDual ℝ E} {ψ : StrongDual ℝ E} {C : ℝ}
    (hC : ∀ i, ‖φ i‖ ≤ C) (h : ∀ x, Tendsto (fun i ↦ φ i x) l (𝓝 (ψ x))) :
    Tendsto (fun i ↦ Var[φ i; μ]) l (𝓝 Var[ψ; μ]) := by
  have hm (θ : StrongDual ℝ E) : AEStronglyMeasurable θ μ :=
    θ.continuous.comp_aestronglyMeasurable hμ.aestronglyMeasurable
  have h1 : Integrable (fun x : E ↦ C * ‖x‖) μ :=
    ((hμ.integrable one_le_two).norm).const_mul C
  have hle (i : ι) (x : E) : ‖φ i x‖ ≤ C * ‖x‖ := (φ i).le_of_opNorm_le (hC i) x
  have hmean : Tendsto (fun i ↦ μ[φ i]) l (𝓝 μ[ψ]) :=
    tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun i ↦ hm _)
      (.of_forall fun i ↦ ae_of_all _ (hle i)) h1 (ae_of_all _ h)
  simp only [variance_eq_integral (hm _).aemeasurable]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ (C * ‖x‖ + ∫ y, C * ‖y‖ ∂μ) ^ 2)
    (.of_forall fun i ↦ ((hm _).sub aestronglyMeasurable_const).pow 2)
    (.of_forall fun i ↦ ae_of_all _ fun x ↦ ?_) ?_
    (ae_of_all _ fun x ↦ ((h x).sub hmean).pow 2)
  · rw [norm_pow]
    gcongr
    exact (norm_sub_le _ _).trans <| add_le_add (hle i x) <|
      norm_integral_le_of_norm_le h1 (ae_of_all _ (hle i))
  · exact ((hμ.norm.const_mul C).add (memLp_const _)).integrable_sq

/-- **The maximal variance is attained:** on a separable normed space, some functional of norm at
most `1` has the largest variance in the unit ball of the dual space. -/
theorem exists_forall_variance_strongDual_le [TopologicalSpace.SeparableSpace E]
    (hμ : MemLp id 2 μ) :
    ∃ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 ∧ ∀ ψ : StrongDual ℝ E, ‖ψ‖ ≤ 1 → Var[ψ; μ] ≤ Var[φ; μ] := by
  set Q : StrongDual ℝ E → ℝ := fun φ ↦ Var[φ; μ]
  -- Every sequence in the unit ball has a subsequence along which `Q` converges to a value of `Q`.
  have hcomp : IsSeqCompact (Q '' closedBall 0 1) := by
    intro u hu
    choose φ hφ hφu using hu
    obtain ⟨ψ, hψ, k, hk, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 1
      (x := fun n ↦ StrongDual.toWeakDual (φ n)) hφ
    refine ⟨_, mem_image_of_mem Q hψ, k, hk, ?_⟩
    refine (tendsto_variance_strongDual hμ (φ := φ ∘ k) (ψ := WeakDual.toStrongDual ψ)
      (fun n ↦ mem_closedBall_zero_iff.1 (hφ (k n)))
      fun x ↦ ((WeakDual.continuous_eval continuous_id x).tendsto ψ).comp hlim).congr fun n ↦ ?_
    exact hφu (k n)
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hmax⟩ := hcomp.isCompact.exists_isGreatest
    ((nonempty_closedBall.2 zero_le_one).image Q)
  exact ⟨φ, mem_closedBall_zero_iff.1 hφ, fun ψ hψ ↦
    hmax (mem_image_of_mem Q (mem_closedBall_zero_iff.2 hψ))⟩

end ProbabilityTheory
