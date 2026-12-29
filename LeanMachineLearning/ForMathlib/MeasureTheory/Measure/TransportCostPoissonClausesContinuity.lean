/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPoissonClauses
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiProdAe

/-!
# Continuity of Poisson clause operators with local bounds

The clause counts and marks can be shared in a coupling of two output laws. A local coefficient
depending on the limiting input array can be truncated, since the output distance is bounded.
This gives continuity without requiring the coefficient to be integrable.
-/

@[expose] public section

open TauCeti

open Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {T W Y : Type*} [MeasurableSpace T] [MeasurableSpace W] [MeasurableSpace Y]

local notation "Q[" ν "," γ "," ρ "]" => Measure.prod (poissonMeasure γ)
  (Measure.prod (Measure.infinitePi fun _ : ℕ => ν) (Measure.infinitePi fun _ : ℕ × ℕ => ρ))

/-- For a finite measure, the mass of the superlevel sets `{k < A}` of a finite measurable function
tends to `0`. -/
theorem tendsto_measure_natCast_lt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A : X → ℝ≥0} (hA : Measurable A) :
    Tendsto (fun k : ℕ => μ {x | (k : ℝ≥0) < A x}) atTop (𝓝 0) := by
  have hempty : ⋂ k : ℕ, {x | (k : ℝ≥0) < A x} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx =>
    (exists_nat_gt (A x)).elim fun k hk => hk.not_gt (Set.mem_iInter.1 hx k)
  simpa only [Function.comp_def, hempty, measure_empty] using tendsto_measure_iInter_atTop
    (μ := μ) (fun k : ℕ => (measurableSet_lt measurable_const hA).nullMeasurableSet)
    (fun k l hkl x (hx : (l : ℝ≥0) < A x) => (Nat.cast_le.2 hkl).trans_lt hx)
    ⟨0, measure_ne_top _ _⟩

variable [PseudoEMetricSpace W] [BorelSpace W] [SecondCountableTopology W]
  [PseudoEMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- **Truncating the local coefficient.** If the distance of the outputs is at most `D` and at most
`A` times the sum of the slot distances, then the transport cost between the output laws is, for
every level `k`, at most `k γ q` times the transport cost between the input laws plus `D` times the
probability that `A` exceeds `k`. -/
theorem transportCost_map_poissonClauses_le_add_of_local {q : ℕ}
    {F : ℕ → (ℕ → T) → (ℕ × ℕ → W) → Y} (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    {C : Set W} (hC : MeasurableSet C) {D : ℝ≥0∞} {μ₁ μ₂ : Measure W} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (hFm₁ : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) => F p.1 p.2.1 p.2.2) (Q[ν, γ, μ₁]))
    (hFm₂ : AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) => F p.1 p.2.1 p.2.2) (Q[ν, γ, μ₂]))
    (hbound : ∀ r t (X X' : ℕ × ℕ → W), (∀ i, X i ∈ C) → (∀ i, X' i ∈ C) →
      edist (F r t X) (F r t X') ≤ D)
    {A : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) → ℝ≥0} (hA : Measurable A)
    (hlocal : ∀ r t (X X' : ℕ × ℕ → W), (∀ i, X i ∈ C) → (∀ i, X' i ∈ C) →
      edist (F r t X) (F r t X') ≤ (A (r, t, X') : ℝ≥0∞) *
        ∑ i : Fin r × Fin q, edist (X (i.1, i.2)) (X' (i.1, i.2)))
    (hμ₁ : μ₁ C = 1) (hμ₂ : μ₂ C = 1) (k : ℕ) :
    transportCost (fun z => edist z.1 z.2) ((Q[ν, γ, μ₁]).map fun p => F p.1 p.2.1 p.2.2)
        ((Q[ν, γ, μ₂]).map fun p => F p.1 p.2.1 p.2.2) ≤
      k * γ * q * transportCost (fun z => edist z.1 z.2) μ₁ μ₂ +
        D * (Q[ν, γ, μ₂]) {p | (k : ℝ≥0) < A p} := by
  set B : Set (ℕ × ((ℕ → T) × (ℕ × ℕ → W))) := {p | (k : ℝ≥0) < A p} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hA
  rw [← tsub_le_iff_right]
  refine le_mul_transportCost_of_forall_coupling (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top) (ENNReal.natCast_ne_top _)) fun π hπ => ?_
  rw [tsub_le_iff_right]
  have := hπ.isProbabilityMeasure
  set p₂ : (ℕ × ((ℕ → T) × (ℕ × ℕ → W × W))) → ℕ × ((ℕ → T) × (ℕ × ℕ → W)) :=
    Prod.map id (Prod.map id fun z i => (z i).2) with hp₂'
  have hp₂ : Measurable p₂ := by fun_prop
  have hp₂map : (Q[ν, γ, π]).map p₂ = Q[ν, γ, μ₂] := by
    rw [← hπ.snd_eq]
    exact (map_poissonClauses_map_coords_eq ν γ π measurable_snd).symm
  have hind : ∫⁻ p, (p₂ ⁻¹' B).indicator (fun _ => D) p ∂(Q[ν, γ, π]) = D * (Q[ν, γ, μ₂]) B := by
    rw [lintegral_indicator_const (hp₂ hBm), ← Measure.map_apply hp₂ hBm, hp₂map]
  have hae := Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
    (Measure.infinitePi fun _ : ℕ => ν) π (hC.prod hC) (Measure.prod_set_eq_one_of_fst_snd hC hC
      (hπ.fst_eq.symm ▸ hμ₁) (hπ.snd_eq.symm ▸ hμ₂))
  have hG := lintegral_poissonClauses_sum q (measurable_const (a := (1 : ℝ≥0∞)))
    (measurable_edist (E := W)) ν γ π
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at hG
  refine (transportCost_map_poissonClauses_le_of_coupling ν γ π hπ.fst_eq hπ.snd_eq
    hFm₁ hFm₂).trans ?_
  calc
    _ ≤ ∫⁻ p, (k : ℝ≥0∞) * (∑ i : Fin p.1 × Fin q,
          edist (p.2.2 (i.1, i.2)).1 (p.2.2 (i.1, i.2)).2) +
        (p₂ ⁻¹' B).indicator (fun _ => D) p ∂(Q[ν, γ, π]) := by
      refine lintegral_mono_ae (hae.mono fun p hp => ?_)
      by_cases hbad : p ∈ p₂ ⁻¹' B
      · rw [Set.indicator_of_mem hbad]
        exact (hbound p.1 p.2.1 _ _ (fun i => (hp i).1) fun i => (hp i).2).trans le_add_self
      · rw [Set.indicator_of_notMem hbad, add_zero]
        refine (hlocal p.1 p.2.1 _ _ (fun i => (hp i).1) fun i => (hp i).2).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt hbad) zero_le
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const.indicator (hp₂ hBm)),
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k), hG, hind]
      ring

/-- A Poisson clause operator with bounded output distances is continuous for the transport cost
if its local coefficient for the sum of slot distances is finite and measurable. The coefficient
can depend on the entire limiting input array. -/
theorem tendsto_transportCost_map_poissonClauses_of_local {q : ℕ}
    {F : ℕ → (ℕ → T) → (ℕ × ℕ → W) → Y} (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    {C : Set W} (hC : MeasurableSet C) {D : ℝ≥0∞} (hD : D ≠ ∞)
    (hFm : ∀ ρ : Measure W, IsProbabilityMeasure ρ → ρ C = 1 →
      AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) => F p.1 p.2.1 p.2.2)
        (Q[ν, γ, ρ]))
    (hbound : ∀ r t (X X' : ℕ × ℕ → W), (∀ i, X i ∈ C) → (∀ i, X' i ∈ C) →
      edist (F r t X) (F r t X') ≤ D)
    {A : ℕ × ((ℕ → T) × (ℕ × ℕ → W)) → ℝ≥0} (hA : Measurable A)
    (hlocal : ∀ r t (X X' : ℕ × ℕ → W), (∀ i, X i ∈ C) → (∀ i, X' i ∈ C) →
      edist (F r t X) (F r t X') ≤ (A (r, t, X') : ℝ≥0∞) *
        ∑ i : Fin r × Fin q, edist (X (i.1, i.2)) (X' (i.1, i.2)))
    (μs : ℕ → Measure W) (μ : Measure W) [∀ n, IsProbabilityMeasure (μs n)]
    [IsProbabilityMeasure μ] (hμs : ∀ n, μs n C = 1) (hμ : μ C = 1)
    (hlim : Tendsto (fun n => transportCost (fun z => edist z.1 z.2) (μs n) μ) atTop (𝓝 0)) :
    Tendsto (fun n => transportCost (fun z => edist z.1 z.2)
      ((Q[ν, γ, μs n]).map fun p => F p.1 p.2.1 p.2.2)
      ((Q[ν, γ, μ]).map fun p => F p.1 p.2.1 p.2.2)) atTop (𝓝 0) := by
  have htail : Tendsto (fun k : ℕ => D * (Q[ν, γ, μ]) {p | (k : ℝ≥0) < A p}) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (tendsto_measure_natCast_lt (Q[ν, γ, μ]) hA) (Or.inr hD)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 htail _ hε2).exists
  have hscaled : Tendsto (fun n => k * γ * q * transportCost (fun z => edist z.1 z.2) (μs n) μ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.coe_ne_top)
      (ENNReal.natCast_ne_top q)))
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hscaled _ hε2] with n hn
  exact (transportCost_map_poissonClauses_le_add_of_local ν γ hC (hFm _ inferInstance (hμs n))
    (hFm _ inferInstance hμ) hbound hA hlocal (hμs n) hμ k).trans
    ((add_le_add hn hk).trans_eq (ENNReal.add_halves ε))

end MeasureTheory
