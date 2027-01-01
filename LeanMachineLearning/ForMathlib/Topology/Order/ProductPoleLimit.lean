/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Where the product `∏ i, (1 - a i * x)` vanishes first

If `x` stays below the first possible zero `A⁻¹` of `∏ i ∈ s, (1 - a i * x)` (where `a i ≤ A`) and
the product tends to zero, then `x` tends to `A⁻¹`.

## Main results

* `tendsto_of_tendsto_prod_one_sub_mul`

## References

* An elementary compactness argument, not taken from a source.
-/

public section

open Filter
open scoped Topology

/-- If `0 ≤ a i ≤ A` for all `i`, `A * m < 1` eventually and `∏ i, (1 - a i * m)` tends to zero,
then `m` tends to `A⁻¹`. -/
theorem tendsto_of_tendsto_prod_one_sub_mul {ι β 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter β} {s : Finset ι}
    {a : ι → 𝕜} {A : 𝕜} {m : β → 𝕜} (hA : 0 < A) (ha0 : ∀ i ∈ s, 0 ≤ a i)
    (ha : ∀ i ∈ s, a i ≤ A) (hm : ∀ᶠ b in l, A * m b < 1)
    (hprod : Tendsto (fun b => ∏ i ∈ s, (1 - a i * m b)) l (𝓝 0)) :
    Tendsto m l (𝓝 A⁻¹) := by
  have hlt : ∀ᶠ b in l, m b < A⁻¹ := hm.mono fun b hb => by
    rwa [inv_eq_one_div, lt_div_iff₀' hA]
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => hlt.mono fun b hb => hb.trans hy⟩
  have hAy : 0 < 1 - A * y := by
    rwa [sub_pos, ← lt_div_iff₀' hA, ← inv_eq_one_div]
  have hδ : 0 < min 1 (1 - A * y) := lt_min one_pos hAy
  filter_upwards [hprod.eventually_lt_const (pow_pos hδ s.card)] with b hb
  by_contra h
  rw [not_lt] at h
  refine hb.not_ge ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => hδ.le) fun i hi => ?_
  have h1 : a i * m b ≤ a i * y := mul_le_mul_of_nonneg_left h (ha0 i hi)
  rcases le_total y 0 with hy0 | hy0
  · have h2 : a i * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (ha0 i hi) hy0
    exact (min_le_left _ _).trans (by linarith)
  · have h2 : a i * y ≤ A * y := mul_le_mul_of_nonneg_right (ha i hi) hy0
    exact (min_le_right _ _).trans (by linarith)
