/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Pointwise limits are locally uniform near most points

Let `c i` be lower semicontinuous functions with values in `[0, ∞]` which converge to `0` at every
point. The convergence need not be uniform near any given point. But it is
uniform near most points: for all `x` in a residual set, `c i y` is small as soon as `i` is large
and `y` is close to `x`. In a Baire space such a set is dense.

An example is a family of mean errors `c i s` which depend on a parameter `s`, such as the
correlation of two Gaussian variables. If the errors tend to `0` for every `s`, then for most `s`
one index `i` is good for all parameters near `s`.

## Main results

* `eventually_residual_tendsto_uncurry_nhds_zero`: joint convergence at the points of a residual
  set.
* `dense_setOf_tendsto_uncurry_nhds_zero`: in a Baire space these points are dense.

## References

* [J. C. Oxtoby, *Measure and Category*], Chapter 7, has the similar theorem that a pointwise limit
  of continuous functions is continuous at the points of a residual set.
-/

public section

open Filter Function Set Topology
open scoped ENNReal

variable {X ι : Type*} [TopologicalSpace X] [Preorder ι] [IsDirectedOrder ι]
  [Nonempty ι] [Countable ι] {c : ι → X → ℝ≥0∞}

/-- **A pointwise limit is locally uniform near most points.** If the lower semicontinuous functions
`c i ≥ 0` converge to `0` at every point of a topological space, then for all `x` in a residual set
`c i y → 0` as `i → ∞` and `y → x` together. The exceptional points are in the frontiers of
countably many closed sets, which are nowhere dense. -/
theorem eventually_residual_tendsto_uncurry_nhds_zero (hc : ∀ i, LowerSemicontinuous (c i))
    (h : ∀ x, Tendsto (c · x) atTop (𝓝 0)) :
    ∀ᶠ x in residual X, Tendsto (uncurry c) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  have key (n : ℕ) : ∀ᶠ x in residual X, ∃ i, ∀ᶠ y in 𝓝 x, ∀ j ≥ i, c j y ≤ (n : ℝ≥0∞)⁻¹ := by
    have hU : ⋃ i, {x | ∀ j ≥ i, c j x ≤ (n : ℝ≥0∞)⁻¹} = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 (eventually_atTop.1 ?_)
      exact (h x).eventually_le_const (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have hcl (i : ι) : IsClosed {x | ∀ j ≥ i, c j x ≤ (n : ℝ≥0∞)⁻¹} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => (hc j).isClosed_preimage _
    filter_upwards [eventually_countable_forall.2 fun i => residual_of_dense_open
      isClosed_frontier.isOpen_compl (interior_eq_empty_iff_dense_compl.1
        (interior_frontier (hcl i)))] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ mem_univ x)
    exact ⟨i, mem_interior_iff_mem_nhds.1 (by_contra fun h =>
      hx i ((hcl i).frontier_eq ▸ ⟨hi, h⟩))⟩
  filter_upwards [eventually_countable_forall.2 key] with x hx
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  obtain ⟨i, hi⟩ := hx n
  filter_upwards [prod_mem_prod (Ici_mem_atTop i) hi] with p hp
  exact (hp.2 p.1 hp.1).trans hn.le

/-- **The points at which a pointwise limit is locally uniform are dense** in a Baire space. -/
theorem dense_setOf_tendsto_uncurry_nhds_zero [BaireSpace X] (hc : ∀ i, LowerSemicontinuous (c i))
    (h : ∀ x, Tendsto (c · x) atTop (𝓝 0)) :
    Dense {x | Tendsto (uncurry c) (atTop ×ˢ 𝓝 x) (𝓝 0)} :=
  dense_of_mem_residual (eventually_residual_tendsto_uncurry_nhds_zero hc h)
