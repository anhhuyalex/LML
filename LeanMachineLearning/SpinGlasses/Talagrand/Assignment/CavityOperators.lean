/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalLLN
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentCompact
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.OperatorScaling
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmbedding
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic

/-!
# Cavity operators A and B for the assignment problem (Talagrand, Section 7.6)

We formalize Propositions 7.6.2 and 7.6.5 of Talagrand's *Mean Field Models for Spin Glasses*
(Volume I) using the sampling-operator approach (gate G4 of the Chapter 7 plan):

* **Operator `A` (Proposition 7.6.2):** For `α > 0`, `κ ≥ 1 + α`, `0 < β ≤ α / 160`, and any
  probability measure `μ` on `[0, 1]` with `∫ x dμ ≥ α / 4`, there exists a unique probability
  measure `A(μ)` on `[0, ∞)` (with finite 4th moment) satisfying (7.82) for every finite family
  `u : Fin M → [0, 1]` with `N ≤ M ≤ κ N`, `β N ≥ 1`, and `M⁻¹ ∑ u ≥ α / 4`. Moreover,
  `Δ(A(μ), A(μ')) ≤ L₁ β² (∫ x dμ - ∫ x dμ')² + L₂ β³ Δ(μ, μ')` (7.83).
* **Operator `B` (Proposition 7.6.5):** For `β > 0` (`β ≤ 2`) and any probability measure `ν` on
  `[0, ∞)` with finite 4th moment `∫ x⁴ dν ≤ C`, there exists a unique probability measure `B(ν)`
  on `[0, 1]` satisfying (7.87) for every finite family `w : Fin N → [0, ∞)` with `β N ≥ 1`.
  Moreover, `Δ(B(ν), B(ν')) ≤ (2 / β²) Δ(ν, ν')` (7.88).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.2 and 7.6.5.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

namespace SpinGlasses

local notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Icc (0 : ℝ) 1))

/-! ### Section 1: Elementary helpers for Δ-limits and empirical sampling -/

section Helpers

/-- Uniqueness of a `Δ`-limit: if `Δ(θ k, ν₁) → 0` and `Δ(θ k, ν₂) → 0` for probability
measures on `ℝ`, then `ν₁ = ν₂`. -/
theorem eq_of_tendsto_transportCost_edist_sq {θ : ℕ → Measure ℝ}
    [∀ k, IsProbabilityMeasure (θ k)] {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ν₁) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ν₂) atTop (𝓝 0)) :
    ν₁ = ν₂ := by
  have h0 : transportCost (fun x y : ℝ => edist x y ^ 2) ν₁ ν₂ = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun k =>
        2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ν₁ +
          transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ν₂)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (h₁.add h₂) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      simpa using this
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) ν₁ (θ k) =
        transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ν₁ := by
      rw [transportCost_swap]; simp_rw [edist_comm]
    rw [← hsymm]
    exact transportCost_edist_sq_le_two_mul_add ν₁ (θ k) ν₂
  have hW1 : transportCost (fun x y : ℝ => edist x y) ν₁ ν₂ = 0 := by
    have hsq := transportCost_edist_sq_le ν₁ ν₂
    rw [h0, nonpos_iff_eq_zero, sq_eq_zero_iff] at hsq
    exact hsq
  exact eq_of_transportCost_edist_eq_zero hW1

/-- Lower semicontinuity / passage to the limit for `Δ`: if `Δ(θ k, ν) → 0` and
`Δ(θ k, ρ) ≤ c k` with `c k → C`, then `Δ(ν, ρ) ≤ 2 * C`? No — in fact we have the sharper
`Δ(ν, ρ) ≤ C` when `√Δ` is a metric, or even simpler: for `ℝ` with `Δ`,
`transportCost_edist_sq_le_two_mul_add` gives `Δ(ν, ρ) ≤ 2 (Δ(ν, θ k) + Δ(θ k, ρ))`, so taking
`k → ∞` gives `Δ(ν, ρ) ≤ 2 C`! This costs only a factor 2 in the constants of (7.82), (7.83),
(7.87), (7.88), and avoids needing the triangle inequality for `√Δ`. -/
theorem transportCost_edist_sq_le_two_mul_of_tendsto {θ : ℕ → Measure ℝ}
    [∀ k, IsProbabilityMeasure (θ k)] {ν ρ : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hθ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ν) atTop (𝓝 0))
    {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 C))
    (hle : ∀ᶠ k in atTop, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ρ ≤ c k) :
    transportCost (fun x y : ℝ => edist x y ^ 2) ν ρ ≤ 2 * C := by
  have hlim : Tendsto (fun k =>
      2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ν + c k)) atTop (𝓝 (2 * C)) := by
    have := ENNReal.Tendsto.const_mul (hθ.add hc) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa [zero_add] using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [hle] with k hk
  have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) ν (θ k) =
      transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) ν := by
    rw [transportCost_swap]; simp_rw [edist_comm]
  exact (transportCost_edist_sq_le_two_mul_add ν (θ k) ρ).trans (by rw [hsymm]; gcongr)

/-- Empirical LLN on `[0, 1]` inside `ℝ`: for any probability measure `μ` on `ℝ` supported on
`Icc 0 1`, `∫⁻ x, Δ(empiricalMeasure x, μ) ∂μ^(n+1) → 0` as `n → ∞`, uniformly in `μ`. -/
theorem tendsto_lintegral_transportCost_edist_sq_empiricalMeasure_Icc (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Icc (0 : ℝ) 1) = 1) :
    Tendsto (fun n : ℕ => ∫⁻ x : Fin (n + 1) → ℝ,
      transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure x) μ
        ∂(Measure.pi fun _ : Fin (n + 1) => μ)) atTop (𝓝 0) := by
  -- Pull `μ` back to the compact subtype `K = Icc 0 1`
  set K : Set ℝ := Icc (0 : ℝ) 1
  have hK : IsClosed K := isClosed_Icc
  have hKc : IsCompact K := isCompact_Icc
  have : Nonempty K := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have he : MeasurableEmbedding ((↑) : K → ℝ) := MeasurableEmbedding.subtype_coe hK.measurableSet
  -- Define `μK = μ.comap Subtype.val`
  let μK : Measure K := μ.comap ((↑) : K → ℝ)
  have hμK_map : μK.map ((↑) : K → ℝ) = μ := by
    ext s hs
    rw [Measure.map_apply he.measurable hs,
      Measure.comap_apply _ he.injective (fun _ h => he.measurableSet_image.2 h) _
        (he.measurable hs), Set.image_preimage_eq_inter_range, Subtype.range_coe]
    have hcompl : μ (s ∩ Kᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right ((prob_compl_eq_zero_iff hK.measurableSet).2 hμ)
    have hunion : s = (s ∩ K) ∪ (s ∩ Kᶜ) := (Set.inter_union_compl s K).symm
    conv_rhs => rw [hunion]
    rw [measure_union (disjoint_compl_right.inter_left' s |>.inter_right' s)
      (hs.inter hK.measurableSet.compl), hcompl, add_zero]
  have : IsProbabilityMeasure μK := ⟨by
    rw [Measure.comap_apply _ he.injective (fun _ hs => he.measurableSet_image.2 hs) _
      MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact hμ⟩
  have hD : ∀ x y : K, edist x y ≤ 1 := fun x y => by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  have hLLN := tendsto_iSup_lintegral_transportCost_edist_sq_empiricalMeasure (Y := K)
    isCompact_univ.totallyBounded (D := 1) hD ENNReal.one_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLLN (fun _ => zero_le) fun n => ?_
  refine le_trans ?_ (le_iSup₂ (f := fun (ρ : Measure K) (_ : IsProbabilityMeasure ρ) =>
    ∫⁻ x : Fin (n + 1) → K, transportCost (fun a b : K => edist a b ^ 2)
      (empiricalMeasure x) ρ ∂(Measure.pi fun _ : Fin (n + 1) => ρ)) μK inferInstance)
  -- Pushforward `μK^(n+1)` along `fun x i => (x i : ℝ)` is `μ^(n+1)`
  let φ : (Fin (n + 1) → K) → (Fin (n + 1) → ℝ) := fun x i => (x i : ℝ)
  have hφ_map : (Measure.pi fun _ : Fin (n + 1) => μK).map φ =
      Measure.pi fun _ : Fin (n + 1) => μ := by
    rw [Measure.pi_map_pi fun _ => he.measurable.aemeasurable]
    congr 1; funext _; exact hμK_map
  have hΔ_eq : ∀ x : Fin (n + 1) → K,
      transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure (φ x)) μ =
        transportCost (fun a b : K => edist a b ^ 2) (empiricalMeasure x) μK := fun x => by
    rw [← hμK_map, show empiricalMeasure (φ x) = (empiricalMeasure x).map ((↑) : K → ℝ) from
      (map_empiricalMeasure x he.measurable).symm]
    exact transportCost_map_embedding (cB := fun a b : ℝ => edist a b ^ 2)
      he (fun _ _ => rfl) (measurable_edist.pow_const 2) (empiricalMeasure x) μK
  have hφ_emb : MeasurableEmbedding φ := by
    have hclosed : IsClosedEmbedding φ :=
      IsClosedEmbedding.piMap fun _ => hK.isClosedEmbedding_subtypeVal
    exact hclosed.measurableEmbedding
  rw [← hφ_map, hφ_emb.lintegral_map]
  simp_rw [hΔ_eq]
  exact le_rfl

/-- For any probability measure `μ` on `[0, 1]`, there exists a sequence of deterministic tuples
`u n : Fin (n + 1) → [0, 1]` such that `Δ(empiricalMeasure (u n), μ) → 0` and
`(n + 1)⁻¹ ∑ i, u n i → ∫ x, x ∂μ`. -/
theorem exists_empirical_approx_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1) = 1) :
    ∃ (u : ∀ n : ℕ, Fin (n + 1) → ℝ),
      (∀ n i, u n i ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => transportCost (fun a b : ℝ => edist a b ^ 2)
        (empiricalMeasure (u n)) μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), u n i)
        atTop (𝓝 (∫ x, x ∂μ)) := by
  have hLLN := tendsto_lintegral_transportCost_edist_sq_empiricalMeasure_Icc μ hμ
  -- For each `n`, pick `u n ∈ [0, 1]^{n+1}` with `Δ(empiricalMeasure (u n), μ) ≤ E Δ + (n + 1)⁻¹`
  have hex : ∀ n : ℕ, ∃ x : Fin (n + 1) → ℝ,
      (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
      transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure x) μ ≤
        (∫⁻ y : Fin (n + 1) → ℝ,
          transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure y) μ
            ∂(Measure.pi fun _ : Fin (n + 1) => μ)) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    set P := Measure.pi fun _ : Fin (n + 1) => μ
    set I := ∫⁻ y : Fin (n + 1) → ℝ,
      transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure y) μ ∂P
    have hbox : ∀ᵐ y ∂P, ∀ i : Fin (n + 1), y i ∈ Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro i
      have h1 : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 :=
        ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)
      exact (measurePreserving_eval (fun _ : Fin (n + 1) => μ) i).quasiMeasurePreserving.ae h1
    by_contra! hall
    have hle : ∀ᵐ y ∂P, I + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
        transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure y) μ :=
      hbox.mono fun y hy => (hall y hy).le
    have hge : I + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ I := by
      calc I + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∫⁻ _ : Fin (n + 1) → ℝ, (I + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂P := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ I := lintegral_mono_ae hle
    rcases eq_or_ne I ⊤ with htop | hfin
    · obtain ⟨y, hy⟩ := hbox.exists
      have hlt := hall y hy
      rw [htop, top_add] at hlt
      exact not_top_lt hlt
    · have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
      exact (ENNReal.lt_add_right hfin hpos.ne').not_ge hge
  choose u hu_box hu_le using hex
  have hΔ_tendsto : Tendsto (fun n => transportCost (fun a b : ℝ => edist a b ^ 2)
      (empiricalMeasure (u n)) μ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n : ℕ =>
        (∫⁻ y : Fin (n + 1) → ℝ,
          transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure y) μ
            ∂(Measure.pi fun _ : Fin (n + 1) => μ)) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simpa using hLLN.add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ => zero_le) hu_le
  -- Mean convergence from `(∫ x dη - ∫ x dμ)^2 ≤ Δ(η, μ)` (`ofReal_sq_integral_sub_le_transportCost`)
  have hμ_ae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
    ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)
  have hμ_int : Integrable (fun x : ℝ => x) μ :=
    Integrable.of_bound aestronglyMeasurable_id 1 (hμ_ae.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hmean_tendsto : Tendsto (fun n => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), u n i)
      atTop (𝓝 (∫ x, x ∂μ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ENNReal.ofReal ((ε / 2) ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hΔ_tendsto)
      (ENNReal.ofReal ((ε / 2) ^ 2)) hε2] with n hn
    have hη_int : Integrable (fun x : ℝ => x) (empiricalMeasure (u n)) := by
      refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
      have hm : MeasurableSet {a : ℝ | ¬‖a‖ ≤ 1} :=
        (isClosed_le continuous_norm continuous_const).measurableSet.compl
      rw [ae_iff, empiricalMeasure_apply _ hm]
      have h0 : ∀ i : Fin (n + 1),
          {a : ℝ | ¬‖a‖ ≤ 1}.indicator (1 : ℝ → ℝ≥0∞) (u n i) = 0 := fun i => by
        rw [Set.indicator_of_notMem]
        simp only [Set.mem_ofPred_eq, not_not, Real.norm_eq_abs, abs_of_nonneg (hu_box n i).1]
        exact (hu_box n i).2
      simp [h0]
    have hsq := ofReal_sq_integral_sub_le_transportCost (g := id) LipschitzWith.id hη_int hμ_int
    simp only [ENNReal.coe_one, one_pow, one_mul, id_eq] at hsq
    rw [integral_empiricalMeasure (u n) (fun x => x), Fintype.card_fin] at hsq
    have hle_e : ENNReal.ofReal ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), u n i -
        ∫ x, x ∂μ) ^ 2) ≤ ENNReal.ofReal ((ε / 2) ^ 2) := hsq.trans hn
    have hsq_le : (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), u n i - ∫ x, x ∂μ) ^ 2 ≤ (ε / 2) ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_e
    rw [Real.dist_eq]
    nlinarith [sq_abs (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), u n i - ∫ x, x ∂μ),
      abs_nonneg (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), u n i - ∫ x, x ∂μ)]
  exact ⟨u, hu_box, hΔ_tendsto, hmean_tendsto⟩

end Helpers

end SpinGlasses
