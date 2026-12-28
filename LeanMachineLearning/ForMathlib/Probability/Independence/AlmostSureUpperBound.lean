/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Independence.BorelCantelli

/-!
# Almost sure upper bounds for independent sequences

A sequence of independent random variables is almost surely bounded above if and only if the
probabilities that its terms exceed some fixed level are summable. If no level has this property,
the sequence is almost surely unbounded. The values may lie in any linear order that has a
countable cofinal set.

## Main results

* `MeasureTheory.ae_bddAbove_range_of_summable`: summable tail probabilities give an almost sure
  upper bound. No independence is needed.
* `ProbabilityTheory.iIndepFun.ae_not_bddAbove_range`: the converse for independent variables.
* `ProbabilityTheory.iIndepFun.ae_bddAbove_range_iff`: the characterization.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 5.15.
-/

open Filter MeasureTheory Set

public section

variable {Ω β : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder β] {X : ℕ → Ω → β}

/-- If the probabilities that `X n` exceeds a level `K` are summable, then the sequence is almost
surely bounded above. -/
theorem MeasureTheory.ae_bddAbove_range_of_summable [IsFiniteMeasure μ] {K : β}
    (h : Summable fun n ↦ μ.real {ω | K < X n ω}) : ∀ᵐ ω ∂μ, BddAbove (range fun n ↦ X n ω) := by
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le h
    (Eventually.of_forall fun _ ↦ le_rfl)] with ω hω
  exact IsBoundedUnder.bddAbove_range ⟨K, eventually_map.2 (hω.mono fun n hn ↦ not_lt.1 hn)⟩

namespace ProbabilityTheory.iIndepFun

variable [Nonempty β] [(atTop : Filter β).IsCountablyGenerated] [TopologicalSpace β]
  [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]

/-- If the probabilities that independent variables exceed a level are not summable, for any level,
then the sequence is almost surely unbounded. -/
theorem ae_not_bddAbove_range (hind : iIndepFun X μ) (hX : ∀ n, AEMeasurable (X n) μ)
    (h : ∀ K : β, ¬Summable fun n ↦ μ.real {ω | K < X n ω}) :
    ∀ᵐ ω ∂μ, ¬BddAbove (range fun n ↦ X n ω) := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter β)
  filter_upwards [ae_all_iff.2 fun j ↦ hind.ae_frequently_mem_of_not_summable hX
    (fun _ ↦ measurableSet_Ioi (a := u j)) (h (u j))] with ω hω ⟨B, hB⟩
  obtain ⟨j, hj⟩ := (hu.eventually_ge_atTop B).exists
  obtain ⟨n, hn⟩ := (hω j).exists
  exact (hj.trans_lt hn).not_ge (hB ⟨n, rfl⟩)

/-- **A sequence of independent variables is almost surely bounded above if and only if the
probabilities that its terms exceed some fixed level are summable.** -/
theorem ae_bddAbove_range_iff (hind : iIndepFun X μ) (hX : ∀ n, AEMeasurable (X n) μ) :
    (∀ᵐ ω ∂μ, BddAbove (range fun n ↦ X n ω)) ↔
      ∃ K : β, Summable fun n ↦ μ.real {ω | K < X n ω} := by
  have := hind.isProbabilityMeasure
  refine ⟨fun h ↦ ?_, fun ⟨K, hK⟩ ↦ ae_bddAbove_range_of_summable hK⟩
  by_contra! hK
  obtain ⟨ω, h1, h2⟩ := (h.and (hind.ae_not_bddAbove_range hX hK)).exists
  exact h2 h1

end ProbabilityTheory.iIndepFun

end
