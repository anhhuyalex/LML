/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.IndependentEdgeMeasure
import LeanMachineLearning.ForMathlib.Probability.Bayes.FinitePosterior
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights

/-!
# The stochastic block model

Conditional on the labels, each unordered pair has an independent Bernoulli edge with success
probability determined by the two labels. The labels have a product prior.

## Main results

* `BlockModel.compProd_graphKernel_apply_singleton`: the joint atom formula (10.5).
* `BlockModel.posterior_graphKernel_real_singleton_eq_normalizeWeights`: the posterior after
  rescaling the edge factors (10.6).

## References

Krzakala–Zdeborová, *Statistical physics of inference*, Section 10.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace BlockModel

variable {V Λ : Type*} [Countable Λ] [MeasurableSpace Λ]
  [DiscreteMeasurableSpace Λ]

section Kernel

variable [Finite V]

/-- The graph channel of the block model for unordered label-pair probabilities `p`. -/
noncomputable def graphKernel (p : Sym2 Λ → I) : Kernel (V → Λ) (SimpleGraph V) where
  toFun s := SimpleGraph.independentEdgeMeasure (p ∘ Sym2.map s)
  measurable' := .of_discrete

theorem graphKernel_apply (p : Sym2 Λ → I) (s : V → Λ) :
    graphKernel p s = SimpleGraph.independentEdgeMeasure (p ∘ Sym2.map s) := (rfl)

instance (p : Sym2 Λ → I) : IsMarkovKernel (graphKernel (V := V) p) :=
  ⟨fun s => by rw [graphKernel_apply]; infer_instance⟩

end Kernel

variable [Fintype V]

open scoped Classical in
/-- The joint mass of a label assignment and graph is the product of the label and edge masses. -/
theorem compProd_graphKernel_apply_singleton (p : Sym2 Λ → I) (ν : Measure Λ)
    [IsProbabilityMeasure ν] (s : V → Λ) (G : SimpleGraph V) :
    ((Measure.pi (fun _ : V => ν)) ⊗ₘ graphKernel p) {(s, G)} =
      (∏ i, ν {s i}) * ∏ e : Sym2 V, Ber(¬ e.IsDiag, False, p (e.map s)) {e ∈ G.edgeSet} := by
  have hG : graphKernel p s {G} =
      ∏ e : Sym2 V, Ber(¬ e.IsDiag, False, p (e.map s)) {e ∈ G.edgeSet} := by
    rw [graphKernel_apply, SimpleGraph.independentEdgeMeasure_singleton]
    rfl
  rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton _)
    (measurableSet_singleton _), lintegral_singleton, mul_comm]
  exact congrArg₂ _ (Measure.pi_singleton _ _) hG

open Finset

open scoped Classical in
/-- Rescaling all present-edge factors by the same scalar leaves the normalized posterior
weights unchanged. Taking `r = |V|` gives the form with affinities `c = |V| p` in (10.6). -/
theorem posterior_graphKernel_real_singleton_eq_normalizeWeights [Fintype Λ]
    [Nonempty (V → Λ)] (p : Sym2 Λ → I) (ν : Measure Λ) [IsProbabilityMeasure ν]
    (G : SimpleGraph V)
    (hG : (graphKernel p ∘ₘ Measure.pi (fun _ : V => ν)) {G} ≠ 0)
    {r : ℝ} (hr : G.edgeSet.Nonempty → r ≠ 0) (s : V → Λ) :
    (((graphKernel p)†(Measure.pi (fun _ : V => ν))) G).real {s} =
      TauCeti.normalizeWeights (fun t =>
        (∏ i, ν.real {t i}) * ∏ e : Sym2 V,
          (if e ∈ G.edgeSet then r else 1) *
            (Ber(¬ e.IsDiag, False, p (e.map t))).real {e ∈ G.edgeSet}) s := by
  have hprod : (∏ e : Sym2 V, if e ∈ G.edgeSet then r else 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun e _ => by
      split_ifs with he
      · exact hr ⟨e, he⟩
      · exact one_ne_zero
  have hmass (t : V → Λ) :
      (∏ i, ν.real {t i}) * (∏ e : Sym2 V, (if e ∈ G.edgeSet then r else 1) *
        (Ber(¬ e.IsDiag, False, p (e.map t))).real {e ∈ G.edgeSet}) =
      (∏ e : Sym2 V, if e ∈ G.edgeSet then r else 1) *
        ((Measure.pi (fun _ : V => ν)).real {t} * (graphKernel p t).real {G}) := by
    simp only [measureReal_def, Measure.pi_singleton, graphKernel_apply,
      SimpleGraph.independentEdgeMeasure_singleton, ENNReal.toReal_prod, prod_mul_distrib]
    exact mul_left_comm _ _ _
  simp only [hmass, TauCeti.normalizeWeights_const_mul hprod]
  exact posterior_real_singleton_eq_normalizeWeights hG s

end BlockModel
