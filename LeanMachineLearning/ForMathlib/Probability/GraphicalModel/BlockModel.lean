/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.IndependentEdgeMeasure
public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights
public import TauCeti.Probability.Kernel.Posterior

/-!
# The stochastic block model

Conditional on the labels, each unordered pair has an independent Bernoulli edge with success
probability determined by the two labels. The labels have a product prior.

## Main results

* `BlockModel.compProd_graphKernel_apply_singleton`: the joint atom formula (10.5).
* `BlockModel.posterior_graphKernel_apply_singleton`: Bayes' rule for a positive-mass graph.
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

/-- The joint mass of a label assignment and graph is the product of the label and edge masses. -/
theorem compProd_graphKernel_apply_singleton [DecidableEq V] (p : Sym2 Λ → I) (ν : Measure Λ)
    [IsProbabilityMeasure ν] (s : V → Λ) (G : SimpleGraph V) :
    ((Measure.pi (fun _ : V => ν)) ⊗ₘ graphKernel p) {(s, G)} =
      (∏ i, ν {s i}) * ∏ e : Sym2 V, Ber(¬ e.IsDiag, False, p (e.map s)) {e ∈ G.edgeSet} := by
  rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton _)
    (measurableSet_singleton _), lintegral_singleton, Measure.pi_singleton, graphKernel_apply,
    SimpleGraph.independentEdgeMeasure_singleton, mul_comm]
  rfl

/-- The posterior mass of a label assignment given a positive-mass graph is its joint mass
divided by the sum of the joint masses over label assignments. -/
theorem posterior_graphKernel_apply_singleton [Nonempty (V → Λ)] (p : Sym2 Λ → I) (ν : Measure Λ)
    [IsProbabilityMeasure ν] (G : SimpleGraph V)
    (hG : (graphKernel p ∘ₘ Measure.pi (fun _ : V => ν)) {G} ≠ 0) (s : V → Λ) :
    ((graphKernel p)†(Measure.pi (fun _ : V => ν))) G {s} =
      ((Measure.pi (fun _ : V => ν)) ⊗ₘ graphKernel p) {(s, G)} /
        ∑' t : V → Λ, ((Measure.pi (fun _ : V => ν)) ⊗ₘ graphKernel p) {(t, G)} := by
  have hmass (t : V → Λ) :
      ((Measure.pi (fun _ : V => ν)) ⊗ₘ graphKernel p) {(t, G)} =
        graphKernel p t {G} * (Measure.pi (fun _ : V => ν)) {t} := by
    rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton _)
      (measurableSet_singleton _), lintegral_singleton]
  rw [posterior_apply_singleton_eq_div hG, hmass, mul_comm]
  congr 1
  rw [Measure.bind_apply (measurableSet_singleton G) (graphKernel p).aemeasurable, lintegral_countable']
  simp_rw [hmass]

open Finset

/-- Rescaling all present-edge factors by the same scalar leaves the normalized posterior
weights unchanged. Taking `r = |V|` gives the form with affinities `c = |V| p` in (10.6). -/
theorem posterior_graphKernel_real_singleton_eq_normalizeWeights [Fintype Λ] [DecidableEq V]
    [Nonempty (V → Λ)] (p : Sym2 Λ → I) (ν : Measure Λ) [IsProbabilityMeasure ν]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)]
    (hG : (graphKernel p ∘ₘ Measure.pi (fun _ : V => ν)) {G} ≠ 0)
    {r : ℝ} (hr : G.edgeSet.Nonempty → r ≠ 0) (s : V → Λ) :
    (((graphKernel p)†(Measure.pi (fun _ : V => ν))) G).real {s} =
      TauCeti.normalizeWeights (fun t =>
        (∏ i, ν.real {t i}) * ∏ e : Sym2 V,
          (if e ∈ G.edgeSet then r else 1) *
            (Ber(¬ e.IsDiag, False, p (e.map t))).real {e ∈ G.edgeSet}) s := by
  let J : Measure ((V → Λ) × SimpleGraph V) := (Measure.pi (fun _ : V => ν)) ⊗ₘ graphKernel p
  have hJ (t : V → Λ) : J.real {(t, G)} =
      (∏ i, ν.real {t i}) * ∏ e : Sym2 V,
        (Ber(¬ e.IsDiag, False, p (e.map t))).real {e ∈ G.edgeSet} := by
    simp only [J, measureReal_def, compProd_graphKernel_apply_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_prod]
  have hprod : (∏ e : Sym2 V, if e ∈ G.edgeSet then r else 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun e _ => by
      split_ifs with he
      · exact hr ⟨e, he⟩
      · exact one_ne_zero
  have hscaled (t : V → Λ) :
      (∏ i, ν.real {t i}) * (∏ e : Sym2 V, (if e ∈ G.edgeSet then r else 1) *
        (Ber(¬ e.IsDiag, False, p (e.map t))).real {e ∈ G.edgeSet}) =
      (∏ e : Sym2 V, if e ∈ G.edgeSet then r else 1) * J.real {(t, G)} := by
    rw [prod_mul_distrib, hJ]
    ac_rfl
  simp only [hscaled, TauCeti.normalizeWeights_const_mul hprod]
  rw [TauCeti.normalizeWeights_apply, measureReal_def, posterior_graphKernel_apply_singleton
    p ν G hG, tsum_fintype, ENNReal.toReal_div, ENNReal.toReal_sum]
  · rfl
  · exact fun t _ => measure_ne_top _ _

end BlockModel
