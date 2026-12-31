/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Lipschitz cutoff functions

In a proper normed group there are `1`-Lipschitz functions `φ n` with compact support and values in
`[0, 1]` such that every point has a neighbourhood on which `φ n = 1` for all large `n`. The product
of `φ n` with a locally Lipschitz function is Lipschitz, so every locally Lipschitz function is
locally the eventual value of a sequence of Lipschitz functions with compact support.

## Main results

* `exists_seq_lipschitzWith_hasCompactSupport_eventuallyEq_one`: the cutoff functions.
* `LocallyLipschitz.smul`: products of locally Lipschitz functions.
* `LocallyLipschitz.exists_lipschitzWith_smul`: the product with a cutoff function is Lipschitz.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

/-- **Lipschitz cutoff functions.** In a proper normed group there are `1`-Lipschitz functions
`φ n` with compact support and values in `[0, 1]`, such that near every point `φ n` is the constant
`1` for all large `n`. -/
theorem exists_seq_lipschitzWith_hasCompactSupport_eventuallyEq_one (E : Type*)
    [SeminormedAddCommGroup E] [ProperSpace E] :
    ∃ φ : ℕ → E → ℝ, (∀ n, LipschitzWith 1 (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n x, φ n x ∈ Icc 0 1) ∧ ∀ x, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 x] 1 := by
  refine ⟨fun n x ↦ max 0 (min 1 (n + 1 - ‖x‖)), fun n ↦ ?_, fun n ↦ ?_,
    fun n x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun x ↦ ?_⟩
  · refine ((LipschitzWith.of_dist_le_mul fun x y ↦ ?_).const_min _).const_max _
    rw [NNReal.coe_one, one_mul, dist_sub_left]
    exact dist_norm_norm_le x y |>.trans_eq (dist_eq_norm x y).symm
  · refine HasCompactSupport.intro (isCompact_closedBall 0 (n + 1)) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 hx.le))
  · obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop m] with n hn
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hm] with y hy
    have hyn : ‖y‖ ≤ n := hy.le.trans (Nat.cast_le.2 hn)
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, Pi.one_apply]

/-- The product of a locally Lipschitz scalar function and a locally Lipschitz vector-valued
function is locally Lipschitz. -/
theorem LocallyLipschitz.smul {α F : Type*} [PseudoEMetricSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : α → ℝ} {f : α → F} (hφ : LocallyLipschitz φ) (hf : LocallyLipschitz f) :
    LocallyLipschitz fun x ↦ φ x • f x :=
  (contDiff_fst.smul contDiff_snd : ContDiff ℝ 1 fun p : ℝ × F ↦ p.1 • p.2).locallyLipschitz.comp
    (hφ.prodMk hf)

/-- The product of a locally Lipschitz function and a locally Lipschitz scalar function with compact
support is Lipschitz. -/
theorem LocallyLipschitz.exists_lipschitzWith_smul {α F : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : α → ℝ} {f : α → F} (hf : LocallyLipschitz f)
    (hφ : LocallyLipschitz φ) (hc : HasCompactSupport φ) :
    ∃ K, LipschitzWith K fun x ↦ φ x • f x :=
  (hφ.smul hf).exists_lipschitzWith_of_hasCompactSupport hc.smul_right
