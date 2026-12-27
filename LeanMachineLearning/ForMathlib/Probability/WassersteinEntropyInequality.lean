/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Probability.Concentration.EntropyMethod.T1
import Mathlib.Probability.ConditionalProbability
import TauCeti.InformationTheory.KullbackLeibler.Basic
import LeanMachineLearning.ForMathlib.Probability.TransportTensorization

/-!
# Inequalities between the Wasserstein distance and the relative entropy

## Main results

* `TauCeti.hasFiniteMoment_of_forall_wassersteinEDist_ne_top`: a probability measure at finite
  `W_p` distance from every law of finite relative entropy has a finite `p`-th moment. In
  particular every transportation inequality contains a moment bound.
* `TauCeti.wassersteinEDist_rpow_map_toLp_pi_le`: the inequality `W_p ^ p ≤ c * D` passes from the
  factors to the product with the `ℓ^p` distance, with the same constant.
* `TauCeti.satisfiesT1_of_forall_sq_wassersteinEDist_two_le`: `T₂` implies `T₁`.
* `TauCeti.SatisfiesT1.hasFiniteMoment`: `T₁` contains a first moment bound.

## References

* R. van Handel, *Probability in High Dimension*, Corollary 4.30.
-/

open InformationTheory MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

public section

namespace TauCeti

/-- A probability measure whose `p`-Wasserstein distance to every law of finite relative entropy is
finite has a finite `p`-th moment: condition it on a ball of positive measure. -/
theorem hasFiniteMoment_of_forall_wassersteinEDist_ne_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure X} [IsProbabilityMeasure μ]
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → wassersteinEDist p ν μ ≠ ∞) :
    HasFiniteMoment p μ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ (Metric.closedBall x₀ n) ≠ 0 := by
    by_contra! hall
    have := measure_iUnion_null hall
    rw [Metric.iUnion_closedBall_nat, measure_univ] at this
    exact one_ne_zero this
  have hν := cond_isProbabilityMeasure hn
  have hle : μ[|Metric.closedBall x₀ n] ≤ (μ (Metric.closedBall x₀ n))⁻¹.toNNReal • μ := by
    refine Measure.le_iff'.2 fun s => ?_
    rw [ProbabilityTheory.cond, smul_apply, smul_apply]
    rw [ENNReal.smul_def, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hn)]
    exact mul_le_mul_right (Measure.restrict_le_self s) _
  have hmom : HasFiniteMoment p (μ[|Metric.closedBall x₀ n]) :=
    hasFiniteMoment_of_ae_mem_of_isBounded x₀ Metric.isBounded_closedBall
      (ae_cond_mem measurableSet_closedBall)
  have hd : Measurable fun z : X × X => edist z.1 z.2 := measurable_edist
  obtain ⟨x, hx⟩ := (hasFiniteMoment_iff_exists_wassersteinEDist_dirac_ne_top hd _).1 hmom
  refine (hasFiniteMoment_iff_exists_wassersteinEDist_dirac_ne_top hd _).2 ⟨x, ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, h _ hν (klDiv_ne_top_of_le_smul hle)⟩)
    (wassersteinEDist_triangle hd hp _ (μ[|Metric.closedBall x₀ n]) _)

/-- A probability measure satisfying `T₁` has a finite first moment, so this need not be assumed in
the Bobkov–Götze theorem `TauCeti.satisfiesT1_iff` to deduce concentration. -/
theorem SatisfiesT1.hasFiniteMoment {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {C : ℝ≥0} (h : SatisfiesT1 μ C) : HasFiniteMoment 1 μ :=
  hasFiniteMoment_of_forall_wassersteinEDist_ne_top le_rfl fun _ _ hν hW =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      ENNReal.coe_ne_top) hν) (h.apply hν) (by rw [hW, ENNReal.top_pow two_ne_zero])

/-- **Tensorization of `W_p ^ p ≤ c * D`** (van Handel, Corollary 4.30, which is `p = 2`): if every
factor satisfies the inequality, then so does the product for the `ℓ^p` distance, with the same
constant. -/
theorem wassersteinEDist_rpow_map_toLp_pi_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoEMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, OpensMeasurableSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, StandardBorelSpace (X i)] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p ≠ ∞)
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {c : ℝ≥0∞}
    (h : ∀ i (ν : Measure (X i)), IsProbabilityMeasure ν →
      wassersteinEDist p ν (P i) ^ p.toReal ≤ c * klDiv ν (P i))
    (Q : Measure (PiLp p X)) [IsProbabilityMeasure Q] :
    wassersteinEDist p Q ((Measure.pi P).map (WithLp.toLp p)) ^ p.toReal ≤
      c * klDiv Q ((Measure.pi P).map (WithLp.toLp p)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  have hpos := ENNReal.toReal_pos hp0 hp
  have hedist (z : PiLp p X × PiLp p X) :
      edist z.1 z.2 ^ p.toReal = ∑ i, edist (z.1 i) (z.2 i) ^ p.toReal := by
    rw [PiLp.edist_eq_sum hpos, ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one]
  have hw (i : ι) : Measurable fun z : X i × X i => edist z.1 z.2 ^ p.toReal :=
    measurable_edist.pow_const _
  have hd : Measurable fun z : PiLp p X × PiLp p X => edist z.1 z.2 := by
    simp only [PiLp.edist_eq_sum hpos]
    refine (Finset.measurable_sum _ fun i _ => ?_).pow_const _
    exact (hw i).comp (f := fun z : PiLp p X × PiLp p X => (z.1 i, z.2 i)) (by fun_prop)
  have hfac (i : ι) (ν : Measure (X i)) (hν : IsProbabilityMeasure ν) :
      ⨅ π, ⨅ _ : IsCoupling π (P i) ν, id (∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π) ≤
        c * klDiv ν (P i) := by
    refine le_of_eq_of_le ?_ (h i ν hν)
    rw [wassersteinEDist_comm measurable_edist,
      wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp, transportCost_def]
    rfl
  let e := MeasurableEquiv.toLp p (∀ i, X i)
  have hprod := iInf_sum_comp_lintegral_pi_le_mul_klDiv (φ := fun _ => id)
    (fun _ => convexOn_id convex_univ) (fun _ => continuous_id.lowerSemicontinuous) hw hfac
    (Q.map e.symm)
  have hQ : MeasurePreserving e (Q.map e.symm) Q := e.symm.measurePreserving_symm Q
  rw [wassersteinEDist_comm hd]
  change wassersteinEDist p ((Measure.pi P).map e) Q ^ _ ≤ c * klDiv Q ((Measure.pi P).map e)
  conv_rhs => rw [← hQ.map_eq, Measure.klDiv_map_measurableEquiv]
  refine le_trans (le_iInf₂ fun π hπ => ?_) hprod
  have hπ' := hπ.map e.measurable e.measurable
  rw [hQ.map_eq] at hπ'
  refine (wassersteinEDist_rpow_le_lintegral hd hp0 hp hπ').trans_eq ?_
  rw [lintegral_map (hd.pow_const _) (by fun_prop)]
  simp only [hedist]
  exact lintegral_finsetSum _ fun i _ => (hw i).comp
    (f := fun z : (∀ i, X i) × (∀ i, X i) => (z.1 i, z.2 i)) (by fun_prop)

/-- The quadratic transportation inequality `T₂` implies `T₁`, because `W₁ ≤ W₂`. -/
theorem satisfiesT1_of_forall_sq_wassersteinEDist_two_le {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {C : ℝ≥0}
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 2 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ) : SatisfiesT1 μ C :=
  satisfiesT1_def.2 fun ν hν hfin =>
    (pow_le_pow_left (wassersteinEDist_mono_exponent one_le_two ν μ) 2).trans (h ν hν hfin)

end TauCeti

end
