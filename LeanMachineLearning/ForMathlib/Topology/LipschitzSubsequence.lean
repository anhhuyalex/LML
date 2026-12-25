/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# A convergent subsequence of equi-Lipschitz functions

Every sequence of `K`-Lipschitz functions between proper spaces whose values at one point are
bounded has a subsequence that converges locally uniformly to a `K`-Lipschitz function
(Arzelà-Ascoli).
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal

/-- **Arzelà-Ascoli for equi-Lipschitz functions bounded at one point:** if every `f n` is
`K`-Lipschitz and `f n x₀` stays in a ball, a subsequence converges locally uniformly, and the limit
is `K`-Lipschitz. -/
theorem LipschitzWith.exists_subseq_tendstoLocallyUniformly {X Y : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [PseudoMetricSpace Y] [ProperSpace Y] {K : ℝ≥0} {f : ℕ → X → Y}
    (hf : ∀ n, LipschitzWith K (f n)) {x₀ : X} {y₀ : Y} {C : ℝ} (h0 : ∀ n, dist (f n x₀) y₀ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → Y, LipschitzWith K g ∧
      TendstoLocallyUniformly (fun n => f (φ n)) g atTop := by
  let S : Set C(X, Y) := {F | LipschitzWith K F ∧ F x₀ ∈ closedBall y₀ C}
  have himg : ContinuousMap.toFun '' S =
      {u | LipschitzWith K u} ∩ (fun u : X → Y => u x₀) ⁻¹' closedBall y₀ C := by
    ext u
    exact ⟨by rintro ⟨F, hF, rfl⟩; exact hF, fun hu => ⟨⟨u, hu.1.continuous⟩, hu, rfl⟩⟩
  have hpt : IsCompact (ContinuousMap.toFun '' S) := by
    rw [himg]
    refine (isCompact_univ_pi fun x =>
      isCompact_closedBall y₀ (K * dist x x₀ + C)).of_isClosed_subset
      ((isClosed_setOfPred_lipschitzWith K).inter
        (isClosed_closedBall.preimage (continuous_apply x₀)))
      fun u hu x _ => ?_
    exact (dist_triangle _ (u x₀) _).trans (add_le_add (hu.1.dist_le_mul x x₀) hu.2)
  have hS : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S hpt
    (LipschitzWith.uniformEquicontinuous (fun F : S => ⇑F.val) K
      fun F => F.property.1).equicontinuous
  obtain ⟨g, hg, φ, hφ, h⟩ := hS.tendsto_subseq (x := fun n => ⟨f n, (hf n).continuous⟩)
    fun n => ⟨hf n, h0 n⟩
  exact ⟨φ, hφ, g, hg.1, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h⟩
