/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Neighbourhoods of half-spaces

Let `ν` be a unit vector and let `S` be a set of real numbers. The `t`-neighbourhood of
`{x | ⟪x, ν⟫ ∈ S}` is the set of the points `x` for which `⟪x, ν⟫` is in the `t`-neighbourhood
of `S`. In particular, the neighbourhoods of a half-space are half-spaces.

## Main results

* `Real.thickening_Iic`: rays in the real line.
* `Metric.thickening_setOf_inner_mem`: preimages under a coordinate, for any set `S`.
* `Metric.thickening_setOf_inner_le`: half-spaces.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace Metric

/-- The neighbourhoods of a ray in the real line. -/
theorem _root_.Real.thickening_Iic {t : ℝ} (ht : 0 < t) (s : ℝ) :
    thickening t (Iic s) = Iio (s + t) := by
  ext x
  simp only [mem_thickening_iff, mem_Iic, mem_Iio, Real.dist_eq]
  refine ⟨fun ⟨y, hy, hxy⟩ => ?_, fun hx => ⟨min x s, min_le_right x s, ?_⟩⟩
  · linarith [(abs_lt.1 hxy).2]
  · rcases le_total x s with h | h
    · simpa [min_eq_left h]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
      linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : E}

/-- For a unit vector `ν`, the preimage under `x ↦ ⟪x, ν⟫` commutes with neighbourhoods. -/
theorem thickening_setOf_inner_mem (hν : ‖ν‖ = 1) (t : ℝ) (S : Set ℝ) :
    thickening t {x | ⟪x, ν⟫ ∈ S} = {x | ⟪x, ν⟫ ∈ thickening t S} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · have hL : LipschitzWith 1 fun x : E => ⟪x, ν⟫ := .of_dist_le_mul fun x y => by
      rw [Real.dist_eq, ← inner_sub_left, NNReal.coe_one, one_mul, dist_eq_norm]
      simpa [hν] using abs_real_inner_le_norm (x - y) ν
    have h := hL.thickening_preimage_subset_preimage_thickening (R := t) S
    rw [NNReal.coe_one, div_one] at h
    exact h
  · obtain ⟨s, hs, hxs⟩ := mem_thickening_iff.1 hx
    refine mem_thickening_iff.2 ⟨x + (s - ⟪x, ν⟫) • ν, ?_, ?_⟩
    · simpa [inner_add_left, real_inner_smul_left, hν] using hs
    · simpa [dist_eq_norm, norm_smul, hν, abs_sub_comm] using hxs

/-- The neighbourhoods of a closed half-space are open half-spaces. -/
theorem thickening_setOf_inner_le (hν : ‖ν‖ = 1) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    thickening t {x | ⟪x, ν⟫ ≤ s} = {x | ⟪x, ν⟫ < s + t} := by
  simpa only [Real.thickening_Iic ht, mem_Iic, mem_Iio] using
    thickening_setOf_inner_mem hν t (Iic s)

end Metric
