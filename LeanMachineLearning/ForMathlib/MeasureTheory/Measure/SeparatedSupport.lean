/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Weak limits of laws on separated sets

If the probability measures `μ i` are carried by sets whose points are at distance at least `ε` from
each other, with one `ε > 0` for all `i`, then the support of a weak limit has the same property.
For example, laws on lattices `a i + h i ℤ` with `h i ≥ ε` cannot converge to a law with a
density. This shows that a central limit theorem fails for integer-valued variables with bounded
variances.

## Main results

* `MeasureTheory.ProbabilityMeasure.pairwise_le_edist_support_of_tendsto`: the support of the limit
  is separated.
* `MeasureTheory.ProbabilityMeasure.not_tendsto_of_pairwise_le_edist`: there is no weak convergence
  to a law whose support has two points at distance less than `ε`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.8(g).
-/

public section

open Filter Metric Set
open scoped Topology ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {X ι : Type*} [EMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι}
  {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} {S : ι → Set X} {ε : ℝ≥0∞}

/-- **Weak limits of laws on separated sets**: if, for frequently many `i`, the law `μ i` is
carried by a set whose points are at distance at least `ε` from each other, then so are the points
of the support of a weak limit. -/
theorem pairwise_le_edist_support_of_tendsto (h : Tendsto μ l (𝓝 ν))
    (hS : ∃ᶠ i in l, (S i).Pairwise (fun x y ↦ ε ≤ edist x y) ∧ ∀ᵐ x ∂(μ i : Measure X), x ∈ S i) :
    (ν : Measure X).support.Pairwise fun x y ↦ ε ≤ edist x y := by
  intro x hx y hy hxy
  by_contra! hlt
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  -- small neighbourhoods of the two points: two points of them are at distance less than `ε`
  have hopen : IsOpen {q : X × X | edist q.1 q.2 < ε} := isOpen_lt continuous_edist continuous_const
  obtain ⟨U', V', hU', hV', hxU', hyV', hsub⟩ := isOpen_prod_iff.1 hopen x y hlt
  have hpos {G : Set X} {z : X} (hG : IsOpen G) (hz : z ∈ G) (hzν : z ∈ (ν : Measure X).support) :
      ∀ᶠ i in l, 0 < (μ i : Measure X) G := by
    have h0 := Measure.mem_support_iff_forall z |>.1 hzν G (hG.mem_nhds hz)
    exact eventually_lt_of_lt_liminf (h0.trans_le (le_liminf_measure_open_of_tendsto h hG))
  obtain ⟨i, ⟨hSi, hμ⟩, h1, h2⟩ := (hS.and_eventually
    ((hpos (hU.inter hU') ⟨hxU, hxU'⟩ hx).and (hpos (hV.inter hV') ⟨hyV, hyV'⟩ hy))).exists
  obtain ⟨a, haU, haS⟩ := (frequently_ae_mem_iff.2 h1.ne').and_eventually hμ |>.exists
  obtain ⟨b, hbV, hbS⟩ := (frequently_ae_mem_iff.2 h2.ne').and_eventually hμ |>.exists
  have hab : a ≠ b := fun hab ↦ disjoint_left.1 hUV haU.1 (hab ▸ hbV.1)
  have hab' : (a, b) ∈ {q : X × X | edist q.1 q.2 < ε} := hsub ⟨haU.2, hbV.2⟩
  exact (hSi haS hbS hab).not_gt (by simpa using hab')

/-- Laws on separated sets, with a common lower bound `ε` for the distances, do not converge weakly
to a law whose support has two points at distance less than `ε`. -/
theorem not_tendsto_of_pairwise_le_edist {x y : X} (hx : x ∈ (ν : Measure X).support)
    (hy : y ∈ (ν : Measure X).support) (hxy : x ≠ y) (hε : edist x y < ε)
    (hS : ∃ᶠ i in l, (S i).Pairwise (fun x y ↦ ε ≤ edist x y) ∧
      ∀ᵐ x ∂(μ i : Measure X), x ∈ S i) : ¬Tendsto μ l (𝓝 ν) :=
  fun h ↦ (pairwise_le_edist_support_of_tendsto h hS hx hy hxy).not_gt hε

end MeasureTheory.ProbabilityMeasure
