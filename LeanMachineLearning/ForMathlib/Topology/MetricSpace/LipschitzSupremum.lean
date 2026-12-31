/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Data.Real.Supremum

/-!
# Suprema and infima of Lipschitz functions

The supremum and the infimum of any family of real functions with the Lipschitz constant `K` have
the Lipschitz constant `K`. The family need not be bounded: by the convention for unbounded sets the
supremum is `0`, and two functions at a bounded distance are both bounded or both unbounded.

## Main results

* `LipschitzWith.iSup_real` and `LipschitzWith.iInf_real`.
-/

public section

open scoped NNReal

variable {ι : Sort*} {α : Type*} [PseudoMetricSpace α] {f : ι → α → ℝ} {K : ℝ≥0}

/-- The supremum of a family of `K`-Lipschitz real functions is `K`-Lipschitz. -/
theorem LipschitzWith.iSup_real (hf : ∀ i, LipschitzWith K (f i)) :
    LipschitzWith K fun x ↦ ⨆ i, f i x :=
  .of_dist_le_mul fun x y ↦
    Real.abs_iSup_sub_iSup_le_of_abs_le (by positivity) fun i ↦ (hf i).dist_le_mul x y

/-- The infimum of a family of `K`-Lipschitz real functions is `K`-Lipschitz. -/
theorem LipschitzWith.iInf_real (hf : ∀ i, LipschitzWith K (f i)) :
    LipschitzWith K fun x ↦ ⨅ i, f i x := by
  have hneg (z : α) : ⨅ i, f i z = -⨆ i, -f i z := by
    simpa only [neg_neg] using Real.iInf_neg fun i ↦ -f i z
  refine .of_dist_le_mul fun x y ↦ ?_
  simp only [hneg, Real.dist_eq, neg_sub_neg]
  rw [abs_sub_comm]
  refine Real.abs_iSup_sub_iSup_le_of_abs_le (by positivity) fun i ↦ ?_
  rw [neg_sub_neg, abs_sub_comm]
  exact (hf i).dist_le_mul x y
