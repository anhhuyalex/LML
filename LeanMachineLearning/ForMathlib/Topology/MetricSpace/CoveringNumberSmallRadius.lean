/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Covering numbers at small radii

As the radius decreases to zero, the covering numbers of a set `A` increase to the number of points
of `A`. In particular they diverge if and only if `A` is infinite.

## Main results

* `Metric.eventually_le_externalCoveringNumber`: a number `n` of points of `A` is a lower bound for
  the covering number at small radii.
* `Metric.tendsto_externalCoveringNumber_nhdsGT_zero`, `Metric.tendsto_coveringNumber_nhdsGT_zero`:
  the limit.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.11(b).
-/

open Filter Set
open scoped ENNReal NNReal Topology

public section

namespace Metric

variable {X : Type*} [EMetricSpace X] {A : Set X}

/-- If `A` has at least `n` points, then at small radii more than `n - 1` balls are needed. -/
theorem eventually_le_externalCoveringNumber {n : ℕ} (hn : n ≤ A.encard) :
    ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, n ≤ externalCoveringNumber ε A := by
  obtain ⟨F, hFA, hF⟩ := exists_subset_encard_eq hn
  have hfin : F.Finite := finite_of_encard_eq_coe hF
  have := hfin.to_subtype
  obtain ⟨C, hC, hsep⟩ := relatively_discrete_of_finite (s := F)
  have hC' : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ((2 * ε : ℝ≥0) : ℝ≥0∞) < C := by
    refine nhdsWithin_le_nhds (Tendsto.eventually_lt_const hC ?_)
    have : Continuous fun ε : ℝ≥0 ↦ ((2 * ε : ℝ≥0) : ℝ≥0∞) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hC'] with ε hε
  rw [← hF]
  exact (IsSeparated.encard_le_packingNumber hFA fun x hx y hy hxy ↦
    hε.trans_le (hsep x hx y hy hxy)).trans (packingNumber_two_mul_le_externalCoveringNumber ε A)

/-- **The covering numbers increase to the number of points** as the radius decreases to zero. -/
theorem tendsto_externalCoveringNumber_nhdsGT_zero (A : Set X) :
    Tendsto (fun ε : ℝ≥0 ↦ externalCoveringNumber ε A) (𝓝[>] 0) (𝓝 A.encard) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun ε ↦
    (externalCoveringNumber_le_encard_self A).trans_lt ha⟩
  lift a to ℕ using ha.ne_top
  filter_upwards [eventually_le_externalCoveringNumber (n := a + 1)
    (by exact_mod_cast Order.add_one_le_of_lt ha)] with ε hε
  exact lt_of_lt_of_le (by exact_mod_cast a.lt_succ_self) hε

/-- The covering numbers with centres in `A` increase to the number of points of `A` as the radius
decreases to zero. -/
theorem tendsto_coveringNumber_nhdsGT_zero (A : Set X) :
    Tendsto (fun ε : ℝ≥0 ↦ coveringNumber ε A) (𝓝[>] 0) (𝓝 A.encard) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_externalCoveringNumber_nhdsGT_zero A)
    tendsto_const_nhds (fun ε ↦ externalCoveringNumber_le_coveringNumber ε A)
    fun _ ↦ coveringNumber_le_encard_self A

end Metric
