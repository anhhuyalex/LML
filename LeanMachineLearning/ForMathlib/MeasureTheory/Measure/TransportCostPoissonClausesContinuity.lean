/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPoissonClauses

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

/-- A Poisson clause operator with bounded output distances is continuous for the transport cost
if its local coefficient for the sum of slot distances is finite and measurable. The coefficient
can depend on the entire limiting input array. -/
theorem tendsto_transportCost_map_poissonClauses_of_local
    [PseudoEMetricSpace W] [BorelSpace W] [SecondCountableTopology W]
    [PseudoEMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {q : ℕ} {F : ℕ → (ℕ → T) → (ℕ × ℕ → W) → Y}
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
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
  let B (k : ℕ) : Set (ℕ × ((ℕ → T) × (ℕ × ℕ → W))) := {p | (k : ℝ≥0) < A p}
  have hBm (k : ℕ) : MeasurableSet (B k) := measurableSet_lt measurable_const hA
  have hBempty : (⋂ k, B k) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    obtain ⟨k, hk⟩ := exists_nat_gt (A p)
    exact (not_lt_of_gt hk) (Set.mem_iInter.1 hp k)
  have hB : Tendsto (fun k => (Q[ν, γ, μ]) (B k)) atTop (𝓝 0) := by
    have hanti : Antitone B := fun k l hkl p hp =>
      lt_of_le_of_lt (Nat.cast_le.mpr hkl) hp
    simpa only [Function.comp_def, hBempty, measure_empty] using
      (tendsto_measure_iInter_atTop (μ := Q[ν, γ, μ]) (fun k => (hBm k).nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩)
  have htail : Tendsto (fun k => D * (Q[ν, γ, μ]) (B k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := D) hB (Or.inr hD)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 htail _ hε2).exists
  let L : ℝ≥0∞ := (k : ℝ≥0∞) * γ * q
  have hL : L ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top)
      (ENNReal.natCast_ne_top _)
  have hscaled : Tendsto (fun n => L * transportCost (fun z => edist z.1 z.2) (μs n) μ) atTop
      (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := L) hlim (Or.inr hL)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hscaled _ hε2] with n hn
  have hcost : transportCost (fun z => edist z.1 z.2)
        ((Q[ν, γ, μs n]).map fun p => F p.1 p.2.1 p.2.2)
        ((Q[ν, γ, μ]).map fun p => F p.1 p.2.1 p.2.2) ≤
      L * transportCost (fun z => edist z.1 z.2) (μs n) μ + D * (Q[ν, γ, μ]) (B k) := by
    rw [← tsub_le_iff_right]
    refine le_mul_transportCost_of_forall_coupling hL fun π ⟨hπ₁, hπ₂⟩ => ?_
    rw [tsub_le_iff_right]
    have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ₁]; exact measure_univ⟩
    let p₂ : (ℕ × ((ℕ → T) × (ℕ × ℕ → W × W))) → ℕ × ((ℕ → T) × (ℕ × ℕ → W)) :=
      Prod.map id (Prod.map id fun z i => (z i).2)
    have hp₂ : Measurable p₂ := by
      exact measurable_id.prodMap (measurable_id.prodMap (measurable_pi_iff.2 fun i =>
        measurable_snd.comp (measurable_pi_apply i)))
    have hp₂map : (Q[ν, γ, π]).map p₂ = Q[ν, γ, μ] := by
      rw [← hπ₂]
      exact (map_poissonClauses_map_coords_eq ν γ π measurable_snd).symm
    have hπC := Measure.prod_set_eq_one_of_fst_snd hC hC
      (hπ₁.symm ▸ hμs n) (hπ₂.symm ▸ hμ)
    have hae := Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
      (Measure.infinitePi fun _ : ℕ => ν) π (hC.prod hC) hπC
    let G (p : ℕ × ((ℕ → T) × (ℕ × ℕ → W × W))) : ℝ≥0∞ :=
      ∑ i : Fin p.1 × Fin q, edist (p.2.2 (i.1, i.2)).1 (p.2.2 (i.1, i.2)).2
    have hGm : Measurable G := by
      refine measurable_from_prod_countable_right fun r => ?_
      change Measurable fun u : (ℕ → T) × (ℕ × ℕ → W × W) =>
        ∑ i : Fin r × Fin q, edist (u.2 (i.1, i.2)).1 (u.2 (i.1, i.2)).2
      exact Finset.measurable_sum Finset.univ fun i _ => measurable_edist.comp
        ((measurable_pi_apply ((i.1 : ℕ), (i.2 : ℕ))).comp measurable_snd)
    have hG : ∫⁻ p, G p ∂(Q[ν, γ, π]) = γ * q * ∫⁻ x, edist x.1 x.2 ∂π := by
      simpa [G] using lintegral_poissonClauses_sum q (measurable_const (a := (1 : ℝ≥0∞)))
        (measurable_edist (E := W)) ν γ π
    refine (transportCost_map_poissonClauses_le_of_coupling ν γ π hπ₁ hπ₂
      (hFm _ inferInstance (hμs n)) (hFm _ inferInstance hμ)).trans ?_
    calc
      _ ≤ ∫⁻ p, (k : ℝ≥0∞) * G p + (p₂ ⁻¹' B k).indicator (fun _ => D) p ∂(Q[ν, γ, π]) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with p hp
        by_cases hbad : p ∈ p₂ ⁻¹' B k
        · rw [Set.indicator_of_mem hbad]
          exact (hbound p.1 p.2.1 _ _ (fun i => (hp i).1) fun i => (hp i).2).trans
            le_add_self
        · have hK : A (p₂ p) ≤ (k : ℝ≥0) := le_of_not_gt hbad
          rw [Set.indicator_of_notMem hbad, add_zero]
          refine (hlocal p.1 p.2.1 _ _ (fun i => (hp i).1) fun i => (hp i).2).trans ?_
          have hK' : (A (p₂ p) : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
            simpa only [ENNReal.coe_natCast] using ENNReal.coe_le_coe.2 hK
          exact mul_le_mul_of_nonneg_right hK' zero_le
      _ = L * (∫⁻ x, edist x.1 x.2 ∂π) + D * (Q[ν, γ, μ]) (B k) := by
        have hmul : Measurable (fun p => (k : ℝ≥0∞) * G p) := measurable_const.mul hGm
        rw [lintegral_add_left hmul, lintegral_const_mul _ hGm,
          hG, lintegral_indicator_const (hp₂ (hBm k)), ← Measure.map_apply hp₂ (hBm k), hp₂map]
        simp [L, mul_assoc]
  exact hcost.trans ((add_le_add hn hk).trans_eq (ENNReal.add_halves ε))

end MeasureTheory
