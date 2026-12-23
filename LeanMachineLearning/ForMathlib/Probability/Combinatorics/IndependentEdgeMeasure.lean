/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
# Independent edges with heterogeneous probabilities

The product Bernoulli measure on unordered pairs induces a law on simple graphs. Diagonal
coordinates are always absent. A constant success probability recovers the binomial random graph.

## Main results

* `SimpleGraph.independentEdgeMeasure_const`: agreement with the binomial graph law.
* `SimpleGraph.independentEdgeMeasure_singleton`: product formula for the mass of a graph.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*}

/-- The law of a simple graph with the edge at each unordered pair sampled independently
with success probability `p`. Diagonal pairs are never edges. -/
noncomputable def independentEdgeMeasure (p : Sym2 V → I) : Measure (SimpleGraph V) :=
  (Measure.infinitePi fun e : Sym2 V => Ber(¬ e.IsDiag, False, p e)).comap
    (fun G e => e ∈ G.edgeSet)

theorem independentEdgeMeasure_def (p : Sym2 V → I) :
    independentEdgeMeasure p =
      (Measure.infinitePi fun e : Sym2 V => Ber(¬ e.IsDiag, False, p e)).comap
        (fun G e => e ∈ G.edgeSet) := (rfl)

private theorem measurableEmbedding_edgeIndicator [Countable V] :
    MeasurableEmbedding (fun (G : SimpleGraph V) e => e ∈ G.edgeSet) :=
  MeasurableEquiv.setOfPred.symm.measurableEmbedding.comp measurableEmbedding_edgeSet

instance [Countable V] (p : Sym2 V → I) : IsProbabilityMeasure (independentEdgeMeasure p) := by
  refine measurableEmbedding_edgeIndicator.isProbabilityMeasure_comap ?_
  have hdiag : ∀ᵐ f ∂(Measure.infinitePi fun e : Sym2 V => Ber(¬ e.IsDiag, False, p e)),
      ∀ e : Sym2 V, e.IsDiag → ¬ f e := by
    rw [ae_all_iff]
    intro e
    by_cases he : e.IsDiag
    · have h : ∀ᵐ P ∂Ber(¬ e.IsDiag, False, p e), ¬ P := by
        simp [he]
      filter_upwards [(measurePreserving_eval_infinitePi
        (fun e : Sym2 V => Ber(¬ e.IsDiag, False, p e)) e).quasiMeasurePreserving.ae h] with f hf
      exact fun _ => hf
    · exact Filter.Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [hdiag] with f hf
  refine ⟨fromEdgeSet {e | f e}, ?_⟩
  funext e
  exact propext ⟨fun he => (show f e ∧ ¬ e.IsDiag by simpa [edgeSet_fromEdgeSet] using he).1,
    fun he => by simpa [edgeSet_fromEdgeSet] using ⟨he, fun hd => hf e hd he⟩⟩

/-- With a common edge probability the law is Mathlib's binomial random graph. -/
theorem independentEdgeMeasure_const [Countable V] (p : I) :
    independentEdgeMeasure (V := V) (fun _ => p) = G(V, p) := by
  ext S
  rw [independentEdgeMeasure_def, measurableEmbedding_edgeIndicator.comap_apply,
    binomialRandom_apply]

open scoped Classical in
/-- The mass of a finite graph is the product of its Bernoulli coordinate masses. -/
theorem independentEdgeMeasure_singleton [Fintype V] (p : Sym2 V → I) (G : SimpleGraph V) :
    independentEdgeMeasure p {G} =
      ∏ e : Sym2 V, Ber(¬ e.IsDiag, False, p e) {e ∈ G.edgeSet} := by
  classical
  rw [independentEdgeMeasure_def, measurableEmbedding_edgeIndicator.comap_apply,
    Set.image_singleton,
    Measure.infinitePi_singleton_of_fintype]

end SimpleGraph
