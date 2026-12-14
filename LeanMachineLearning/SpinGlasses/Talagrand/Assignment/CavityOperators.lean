/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalLLN
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentCompact
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.OperatorScaling
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmbedding
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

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
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLLN
    (fun _ => zero_le) fun n => ?_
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
      calc I + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ =
            ∫⁻ _ : Fin (n + 1) → ℝ, (I + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂P := by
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
  -- Mean convergence from `(∫ x dη - ∫ x dμ)^2 ≤ Δ(η, μ)`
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
      simp only [mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, false_or,
        Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
      intro i
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq, not_not, Real.norm_eq_abs, abs_of_nonneg (hu_box n i).1]
      exact (hu_box n i).2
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

/-! ### Section 2: Operator `A` (Talagrand, Proposition 7.6.2) -/

section OperatorA

/-- **Fourth-moment bound for the finite-`N` `A`-law.** For `α > 0`, `0 < β ≤ α / 160`,
`1 ≤ β * N`, `N ≤ M`, and `u : Fin M → [0, 1]` with `M⁻¹ ∑ u ≥ α / 4`, the law
`λ = (weightLaw[β * N]^M).map (fun a => (∑ l, a l * u l)⁻¹)` is a probability measure on `[0, ∞)`
with `∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂λ ≤ ENNReal.ofReal (2 * (16 * e / α * β) ^ 4)`. -/
theorem lintegral_enorm_pow_four_map_inv_sum_le
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ : β ≤ α / 160)
    {N M : ℕ} (hN : 1 ≤ β * N) (hNM : N ≤ M)
    {u : Fin M → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hmean : α / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l) :
    let Q := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let law := Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹
    IsProbabilityMeasure law ∧
      law (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂law ≤ ENNReal.ofReal (2 * (16 * exp 1 / α * β) ^ 4) := by
  intro Q law
  have : IsProbabilityMeasure weightLaw[β * N] := isProbabilityMeasure_map_exp_neg_mul (β * N)
  have hN0 : 0 < (N : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have hMpos : 0 < M := (Nat.cast_pos.1 hN0).trans_le hNM
  have hM0 : 0 < (M : ℝ) := Nat.cast_pos.2 hMpos
  have hNM_r : (N : ℝ) ≤ M := Nat.cast_le.2 hNM
  have hfm : Measurable fun a : Fin M → ℝ => (∑ l : Fin M, a l * u l)⁻¹ := by fun_prop
  have hprob : IsProbabilityMeasure law := ⟨by
    rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h01 : ∀ᵐ t ∂weightLaw[β * N], t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht =>
      ⟨(exp_pos _).le.trans ht.1, ht.2⟩
  have hbox_Q := ae_forall_mem_Icc_pi (ι := Fin M) h01
  have hsupp : law (Ici (0 : ℝ)) = 1 := by
    rw [Measure.map_apply hfm measurableSet_Ici, ← measure_univ (μ := Q)]
    refine measure_congr ?_
    filter_upwards [hbox_Q] with a ha
    simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
    exact inv_nonneg.2 (sum_nonneg fun l _ => mul_nonneg (ha l).1 (hu0 l))
  -- Fourth-moment bound from `integral_rpow_neg_sum_mul_pi_le`
  have hsum_u : α * N / 8 ≤ ∑ l : Fin M, u l := by
    have h1 : (M : ℝ) * (α / 4) ≤ ∑ l : Fin M, u l := by
      have := mul_le_mul_of_nonneg_left hmean hM0.le
      rwa [mul_inv_cancel_left₀ hM0.ne'] at this
    nlinarith
  have hθs : 8 ≤ (2 * (β * N))⁻¹ * (α * N / 8) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hpos, hint, hle⟩ := integral_rpow_neg_sum_mul_pi_le (ι := Fin M) h01
    (by positivity : (0 : ℝ) ≤ (2 * (β * N))⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hN ht) hu0 hu1 hsum_u (q := 4)
    (by norm_num) (by linarith)
  have hmom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂law ≤ ENNReal.ofReal (2 * (16 * exp 1 / α * β) ^ 4) := by
    rw [lintegral_map (continuous_enorm.measurable.pow_const 4) hfm]
    have hrew : ∀ᵐ a ∂Q,
        ‖(∑ l : Fin M, a l * u l)⁻¹‖ₑ ^ (4 : ℝ) =
          ENNReal.ofReal ((∑ l : Fin M, u l * a l) ^ (-4 : ℝ)) := by
      filter_upwards [hpos] with a ha
      have hcomm : ∑ l : Fin M, a l * u l = ∑ l : Fin M, u l * a l :=
        sum_congr rfl fun l _ => mul_comm _ _
      rw [hcomm, Real.enorm_eq_ofReal (inv_nonneg.2 ha.le),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ha.le) (by norm_num),
        inv_rpow ha.le, rpow_neg ha.le]
    rw [lintegral_congr_ae hrew,
      ← ofReal_integral_eq_lintegral_ofReal hint (hpos.mono fun a ha => rpow_nonneg ha.le _)]
    refine ENNReal.ofReal_le_ofReal (hle.trans_eq ?_)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
    congr 2
    field_simp; ring
  exact ⟨hprob, hsupp, hmom⟩

/-- **Talagrand, Proposition 7.6.2 (existence, uniqueness, approximation (7.82), and Lipschitz
bound (7.83) for the operator `A`).**
Given `α > 0` and `κ ≥ 1 + α`, there exist explicit constants `K₁, L₁, L₂, C₄ ≥ 0` depending only
on `α` and `κ` such that for every `0 < β ≤ α / 160` and every probability measure `μ` on `[0, 1]`
with `∫ x dμ ≥ α / 4`, there exists a unique probability measure `Aμ` on `[0, ∞)` (with 4th moment
at most `C₄`) such that for every `N, M` with `N ≤ M ≤ κ N`, `β N ≥ 1`, and `u : Fin M → [0, 1]`
with `M⁻¹ ∑ u ≥ α / 4`,
```
Δ(Aμ, L((∑ a_N u)⁻¹)) ≤ ENNReal.ofReal (K₁ * (1 / N + |M / N - (1 + α)|)
    + L₁ * β^2 * (∫ x dμ - M⁻¹ ∑ u)^2)
  + ENNReal.ofReal (L₂ * β^3) * Δ(μ, empiricalMeasure u).
```
Moreover, if `μ'` is another probability measure on `[0, 1]` with `∫ x dμ' ≥ α / 4` and `Aμ'`
satisfies the same property for `μ'`, then (7.83) holds:
```
Δ(Aμ, Aμ') ≤ ENNReal.ofReal (L₁ * β^2 * (∫ x dμ - ∫ x dμ')^2)
  + ENNReal.ofReal (L₂ * β^3) * Δ(μ, μ').
```
Here we include the missing hypotheses `β N ≥ 1`, `N ≤ M ≤ κ N`, and `∫ x dμ ≥ α / 4`
(finding F7), and `β ≤ α / 160` (finding F9). -/
theorem exists_assignment_operatorA (α α₀ κ : ℝ) (hα : 0 < α) (hα₀ : 0 < α₀) (hκ : 1 + α ≤ κ) :
    ∃ K₁ L₁ L₂ C₄ : ℝ, 0 ≤ K₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 ≤ C₄ ∧
      ∀ {β : ℝ} (_hβ0 : 0 < β) (_hβ : β ≤ α₀ / 160),
        (∀ {μ : Measure ℝ} [IsProbabilityMeasure μ]
          (_hμ_supp : μ (Icc (0 : ℝ) 1) = 1) (_hμ_mean : α₀ / 4 ≤ ∫ x, x ∂μ),
          ∃ (Aμ : Measure ℝ), IsProbabilityMeasure Aμ ∧ Aμ (Ici (0 : ℝ)) = 1 ∧
            ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂Aμ ≤ ENNReal.ofReal C₄ ∧
            ∀ {N M : ℕ} (_hN : 1 ≤ β * N) (_hNM : N ≤ M) (_hMκ : (M : ℝ) ≤ κ * N)
              {u : Fin M → ℝ} (_hu0 : 0 ≤ u) (_hu1 : u ≤ 1)
              (_hmean : α₀ / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l),
              let Q := Measure.pi fun _ : Fin M => weightLaw[β * N]
              transportCost (fun x y : ℝ => edist x y ^ 2) Aμ
                  (Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹) ≤
                ENNReal.ofReal (K₁ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
                  L₁ * β ^ 2 * (∫ x, x ∂μ - (M : ℝ)⁻¹ * ∑ l : Fin M, u l) ^ 2) +
                ENNReal.ofReal (L₂ * β ^ 3) *
                  transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u)) ∧
        (∀ {μ μ' Aμ Aμ' : Measure ℝ}
          [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
          [IsProbabilityMeasure Aμ] [IsProbabilityMeasure Aμ'],
          μ (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ →
          μ' (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ' →
          (∀ {N M : ℕ}, 1 ≤ β * N → N ≤ M → (M : ℝ) ≤ κ * N →
            ∀ {u : Fin M → ℝ}, 0 ≤ u → u ≤ 1 → α₀ / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l →
              transportCost (fun x y : ℝ => edist x y ^ 2) Aμ
                  ((Measure.pi fun _ : Fin M => weightLaw[β * N]).map
                    fun a => (∑ l : Fin M, a l * u l)⁻¹) ≤
                ENNReal.ofReal (K₁ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
                  L₁ * β ^ 2 * (∫ x, x ∂μ - (M : ℝ)⁻¹ * ∑ l : Fin M, u l) ^ 2) +
                ENNReal.ofReal (L₂ * β ^ 3) *
                  transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u)) →
          (∀ {N M : ℕ}, 1 ≤ β * N → N ≤ M → (M : ℝ) ≤ κ * N →
            ∀ {u : Fin M → ℝ}, 0 ≤ u → u ≤ 1 → α₀ / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l →
              transportCost (fun x y : ℝ => edist x y ^ 2) Aμ'
                  ((Measure.pi fun _ : Fin M => weightLaw[β * N]).map
                    fun a => (∑ l : Fin M, a l * u l)⁻¹) ≤
                ENNReal.ofReal (K₁ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
                  L₁ * β ^ 2 * (∫ x, x ∂μ' - (M : ℝ)⁻¹ * ∑ l : Fin M, u l) ^ 2) +
                ENNReal.ofReal (L₂ * β ^ 3) *
                  transportCost (fun x y : ℝ => edist x y ^ 2) μ' (empiricalMeasure u)) →
          transportCost (fun x y : ℝ => edist x y ^ 2) Aμ Aμ' ≤
            ENNReal.ofReal (2 * L₁ * β ^ 2 * (∫ x, x ∂μ - ∫ x, x ∂μ') ^ 2) +
            ENNReal.ofReal (4 * L₂ * β ^ 3) *
              transportCost (fun x y : ℝ => edist x y ^ 2) μ μ') := by
  have hκ1 : 1 ≤ κ := by linarith
  obtain ⟨K₀, L₀₁, L₀₂, hK₀, hL₀₁, hL₀₂, h761⟩ :=
    exists_transportCost_edist_sq_inv_sum_le α₀ κ hα₀ hκ1
  let K₁ : ℝ := 2 * K₀
  let L₁ : ℝ := 2 * L₀₁
  let L₂ : ℝ := 4 * L₀₂
  let C₄ : ℝ := 2 * (exp 1 / 10) ^ 4
  refine ⟨K₁, L₁, L₂, C₄, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro β hβ0 hβ
  have hβ_bound : 2 * (16 * exp 1 / α₀ * β) ^ 4 ≤ C₄ := by
    have h1 : 16 * exp 1 / α₀ * β ≤ exp 1 / 10 := by
      have : 16 * exp 1 / α₀ * β ≤ 16 * exp 1 / α₀ * (α₀ / 160) :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      refine this.trans_eq ?_; field_simp; ring
    have h2 : (16 * exp 1 / α₀ * β) ^ 4 ≤ (exp 1 / 10) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    simp only [C₄]; linarith
  -- Helper: given `μ` on `[0, 1]` with `∫ x dμ ≥ α₀ / 4`, build a sequence `(N k, M k, u k)` with
  -- `N k → ∞`, `β * N k ≥ 1`, `N k ≤ M k = ⌊N k (1 + α)⌋ ≤ κ N k`, `u k ∈ [0, 1]`,
  -- `M k⁻¹ ∑ u k ≥ α₀ / 4`, `Δ(empiricalMeasure (u k), μ) → 0`, `M k⁻¹ ∑ u k → ∫ x dμ`.
  have hseq_approx : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      μ (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ →
      ∃ (N_s M_s : ℕ → ℕ) (u_s : ∀ k, Fin (M_s k) → ℝ),
        (∀ k, 1 ≤ β * N_s k) ∧
        (∀ k, N_s k ≤ M_s k) ∧
        (∀ k, (M_s k : ℝ) ≤ κ * N_s k) ∧
        Tendsto (fun k => (1 : ℝ) / (N_s k : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun k => |(M_s k : ℝ) / N_s k - (1 + α)|) atTop (𝓝 0) ∧
        (∀ k l, u_s k l ∈ Icc (0 : ℝ) 1) ∧
        (∀ k, α₀ / 4 ≤ (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l) ∧
        Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure (u_s k)) μ) atTop (𝓝 0) ∧
        Tendsto (fun k => (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l)
          atTop (𝓝 (∫ x, x ∂μ)) := by
    intro μ hμ_prob hμ_supp hμ_mean
    obtain ⟨w, hw_box, hw_Δ, hw_mean⟩ := exists_empirical_approx_Icc hμ_supp
    -- Choose `N_s k = k + ⌈1 / β⌉₊ + 1` and `M_s k = ⌊(N_s k : ℝ) * (1 + α)⌋₊`
    let N₀ : ℕ := Nat.ceil (1 / β) + 1
    let N_s : ℕ → ℕ := fun k => k + N₀
    let M_s : ℕ → ℕ := fun k => Nat.floor ((N_s k : ℝ) * (1 + α))
    have hNs_pos : ∀ k, 0 < N_s k := fun k => by dsimp only [N_s, N₀]; omega
    have hNs_β : ∀ k, 1 ≤ β * N_s k := fun k => by
      have h1 : (1 / β : ℝ) ≤ N_s k :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (by dsimp only [N_s, N₀]; omega))
      have := mul_le_mul_of_nonneg_left h1 hβ0.le
      rwa [mul_one_div_cancel hβ0.ne'] at this
    have hNsM : ∀ k, N_s k ≤ M_s k := fun k => by
      refine Nat.le_floor ?_
      have : (N_s k : ℝ) ≤ (N_s k : ℝ) * (1 + α) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
      exact this
    have hMs_pos : ∀ k, 0 < M_s k := fun k => (hNs_pos k).trans_le (hNsM k)
    have hMsκ : ∀ k, (M_s k : ℝ) ≤ κ * N_s k := fun k => by
      calc (M_s k : ℝ) ≤ (N_s k : ℝ) * (1 + α) := Nat.floor_le (by positivity)
        _ ≤ (N_s k : ℝ) * κ := mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg _)
        _ = κ * N_s k := mul_comm _ _
    have hNs_atTop : Tendsto (fun k => (N_s k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀)
    have hMs_atTop : Tendsto (fun k => M_s k - 1) atTop atTop := by
      refine tendsto_atTop_mono (fun k => Nat.sub_le_sub_right (hNsM k) 1) ?_
      exact (tendsto_sub_atTop_nat 1).comp (tendsto_add_atTop_nat N₀)
    have hNs_inv : Tendsto (fun k => (1 : ℝ) / (N_s k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hNs_atTop
    have hMs_ratio : Tendsto (fun k => |(M_s k : ℝ) / N_s k - (1 + α)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) hNs_inv
      have hN0 : (0 : ℝ) < N_s k := Nat.cast_pos.2 (hNs_pos k)
      have hfl1 : (M_s k : ℝ) ≤ (N_s k : ℝ) * (1 + α) := Nat.floor_le (by positivity)
      have hfl2 : (N_s k : ℝ) * (1 + α) - 1 < (M_s k : ℝ) := by
        linarith [Nat.lt_floor_add_one ((N_s k : ℝ) * (1 + α))]
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hN0]
        have : (-(1 / (N_s k : ℝ)) + (1 + α)) * (N_s k : ℝ) = (N_s k : ℝ) * (1 + α) - 1 := by
          field_simp; ring
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hN0]
        have : (1 / (N_s k : ℝ) + (1 + α)) * (N_s k : ℝ) = (N_s k : ℝ) * (1 + α) + 1 := by
          field_simp; ring
        linarith
    -- Check `∫ x dμ ≤ 1`
    have hμ_ae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
      ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ_supp)
    have hμ_int : Integrable (fun x : ℝ => x) μ :=
      Integrable.of_bound aestronglyMeasurable_id 1 (hμ_ae.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    have hmean_le1 : ∫ x, x ∂μ ≤ 1 := by
      calc ∫ x, x ∂μ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ :=
            integral_mono_ae hμ_int (integrable_const _) (hμ_ae.mono fun _ h => h.2)
        _ = 1 := by simp
    -- Split on `∫ x dμ = 1` (then `μ = δ_1`, take `u_s k ≡ 1`) vs `∫ x dμ < 1`
    rcases eq_or_lt_of_le hmean_le1 with hmean1 | hmean_lt1
    · -- `∫ x dμ = 1`: since `x ≤ 1` a.e., `x = 1` a.e., so `μ = Measure.dirac 1`
      have hμ_eq1 : ∀ᵐ x ∂μ, x = 1 := by
        have h0 : ∫ x, (1 - x) ∂μ = 0 := by
          rw [integral_sub (integrable_const _) hμ_int, integral_const, hmean1]; simp
        have hnn : 0 ≤ᵐ[μ] fun x => 1 - x := hμ_ae.mono fun x hx => sub_nonneg.2 hx.2
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
          ((integrable_const _).sub hμ_int)).1 h0
        exact hae0.mono fun x hx => by dsimp at hx; linarith
      have hμ_dirac : μ = Measure.dirac 1 := by
        ext s hs
        rw [Measure.dirac_apply' _ hs]
        by_cases h1 : (1 : ℝ) ∈ s
        · simp only [Set.indicator_of_mem h1, Pi.one_apply]
          rw [← measure_univ (μ := μ)]
          exact measure_congr (hμ_eq1.mono fun x hx => by
            simp only [eq_iff_iff, Set.mem_univ, iff_true]; rwa [hx])
        · simp only [Set.indicator_of_notMem h1]
          exact measure_mono_null (fun x hx => by
            simp only [Set.mem_ofPred_eq]; intro h; exact h1 (h ▸ hx)) (ae_iff.1 hμ_eq1)
      refine ⟨N_s, M_s, fun k _ => 1, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio,
        fun _ _ => right_mem_Icc.2 zero_le_one, fun k => ?_, ?_, ?_⟩
      · have hM0 : (0 : ℝ) < M_s k := Nat.cast_pos.2 (hMs_pos k)
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hM0.ne']
        linarith
      · have hemp : ∀ k, empiricalMeasure (fun _ : Fin (M_s k) => (1 : ℝ)) = μ := fun k => by
          rw [hμ_dirac]
          ext s hs
          rw [empiricalMeasure_apply _ hs, Measure.dirac_apply' _ hs, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (hMs_pos k).ne') (ENNReal.natCast_ne_top _),
            one_mul]
        simp_rw [hemp]
        have hself : transportCost (fun x y : ℝ => edist x y ^ 2) μ μ = 0 := by
          refine le_antisymm ?_ zero_le
          refine (transportCost_le_lintegral (P := μ) (X := id) (Y := id)
            ⟨measurable_id.aemeasurable, Measure.map_id⟩
            ⟨measurable_id.aemeasurable, Measure.map_id⟩
            (measurable_edist.pow_const 2)).trans (le_of_eq ?_)
          simp
        simp_rw [hself]
        exact tendsto_const_nhds
      · have hconst : ∀ k, (M_s k : ℝ)⁻¹ * ∑ _l : Fin (M_s k), (1 : ℝ) = ∫ x, x ∂μ := fun k => by
          have hM0 : (0 : ℝ) < M_s k := Nat.cast_pos.2 (hMs_pos k)
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hM0.ne', hmean1]
        simp_rw [hconst]
        exact tendsto_const_nhds
    · -- `∫ x dμ < 1`: reindex `w (M_s k - 1)` to `Fin (M_s k)` and lift to ensure mean `≥ α/4`
      let w' : ∀ k, Fin (M_s k) → ℝ := fun k i =>
        w (M_s k - 1) (Fin.cast (Nat.sub_add_cancel (hMs_pos k)).symm i)
      let m_k : ℕ → ℝ := fun k => (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), w' k l
      have hw'_box : ∀ k l, w' k l ∈ Icc (0 : ℝ) 1 := fun k l => hw_box _ _
      have hw'_emp : ∀ k, empiricalMeasure (w' k) = empiricalMeasure (w (M_s k - 1)) := fun k => by
        have hcomp : w' k = w (M_s k - 1) ∘ finCongr (Nat.sub_add_cancel (hMs_pos k)).symm := rfl
        rw [hcomp, empiricalMeasure_comp_equiv]
      have hw'_mean_eq : ∀ k, m_k k =
          (((M_s k - 1) + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin ((M_s k - 1) + 1), w (M_s k - 1) l :=
        fun k => by
        dsimp only [m_k]
        congr 1
        · congr 1; exact_mod_cast (Nat.sub_add_cancel (hMs_pos k)).symm
        · exact Fintype.sum_equiv (finCongr (Nat.sub_add_cancel (hMs_pos k)).symm) _ _ fun _ => rfl
      have hm_tendsto : Tendsto m_k atTop (𝓝 (∫ x, x ∂μ)) := by
        exact (hw_mean.comp hMs_atTop).congr fun k => (hw'_mean_eq k).symm
      have hw'_Δ : Tendsto (fun k => transportCost (fun a b : ℝ => edist a b ^ 2)
          (empiricalMeasure (w' k)) μ) atTop (𝓝 0) := by
        simp_rw [hw'_emp]; exact hw_Δ.comp hMs_atTop
      -- Lifting weight `t k = min 1 (max 0 ((α₀ / 4 - m_k k) / (1 - m_k k)))`
      let t : ℕ → ℝ := fun k => if m_k k < 1 then max 0 ((α₀ / 4 - m_k k) / (1 - m_k k)) else 0
      have ht_box : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k => by
        simp only [t]
        split_ifs with hlt
        · refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
          rw [div_le_one (sub_pos.2 hlt)]
          linarith
        · exact left_mem_Icc.2 zero_le_one
      have ht_tendsto : Tendsto t atTop (𝓝 0) := by
        have h1m_pos : 0 < 1 - ∫ x, x ∂μ := sub_pos.2 hmean_lt1
        have hdiv : Tendsto (fun k => max 0 ((α₀ / 4 - m_k k) / (1 - m_k k))) atTop
            (𝓝 (max 0 ((α₀ / 4 - ∫ x, x ∂μ) / (1 - ∫ x, x ∂μ)))) :=
          tendsto_const_nhds.max ((tendsto_const_nhds.sub hm_tendsto).div
            (tendsto_const_nhds.sub hm_tendsto) h1m_pos.ne')
        have hmax0 : max 0 ((α₀ / 4 - ∫ x, x ∂μ) / (1 - ∫ x, x ∂μ)) = 0 :=
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1m_pos.le)
        rw [hmax0] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hm_tendsto.eventually (Iio_mem_nhds hmean_lt1)] with k hk
        simp only [t, ite_eq_left hk]
      let u_s : ∀ k, Fin (M_s k) → ℝ := fun k l => (1 - t k) * w' k l + t k
      have hu_box : ∀ k l, u_s k l ∈ Icc (0 : ℝ) 1 := fun k l => by
        have ht0 := (ht_box k).1; have ht1 := (ht_box k).2
        have hw0 := (hw'_box k l).1; have hw1 := (hw'_box k l).2
        exact ⟨by nlinarith, by nlinarith⟩
      have hu_mean_eq : ∀ k, (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l =
          (1 - t k) * m_k k + t k := fun k => by
        have hM0 : (0 : ℝ) < M_s k := Nat.cast_pos.2 (hMs_pos k)
        simp only [u_s, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add, m_k]
        rw [← mul_assoc ((M_s k : ℝ)⁻¹), mul_comm ((M_s k : ℝ)⁻¹) (1 - t k), mul_assoc,
          ← mul_assoc ((M_s k : ℝ)⁻¹), inv_mul_cancel₀ hM0.ne', one_mul]
      have hu_mean : ∀ k, α₀ / 4 ≤ (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l := fun k => by
        rw [hu_mean_eq]
        simp only [t]
        split_ifs with hlt
        · have h1m : 0 < 1 - m_k k := sub_pos.2 hlt
          have hge : (α₀ / 4 - m_k k) / (1 - m_k k) ≤ max 0 ((α₀ / 4 - m_k k) / (1 - m_k k)) :=
            le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hge h1m.le
          rw [div_mul_cancel₀ _ h1m.ne'] at hmul
          linarith
        · linarith
      have hu_mean_tendsto : Tendsto (fun k => (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l)
          atTop (𝓝 (∫ x, x ∂μ)) := by
        simp_rw [hu_mean_eq]
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto).mul hm_tendsto).add
          ht_tendsto
      have hu_Δ : Tendsto (fun k => transportCost (fun a b : ℝ => edist a b ^ 2)
          (empiricalMeasure (u_s k)) μ) atTop (𝓝 0) := by
        have hstep : ∀ k, transportCost (fun a b : ℝ => edist a b ^ 2)
            (empiricalMeasure (u_s k)) (empiricalMeasure (w' k)) ≤ ENNReal.ofReal (t k ^ 2) := by
          intro k
          rw [transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2)]
          refine (iInf_le _ (Equiv.refl _)).trans ?_
          have hpt : ∀ l : Fin (M_s k),
              edist (u_s k l) (w' k l) ^ 2 ≤ ENNReal.ofReal (t k ^ 2) := by
            intro l
            rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            have hdiff : u_s k l - w' k l = t k * (1 - w' k l) := by simp only [u_s]; ring
            rw [hdiff, mul_pow]
            have h1 : (1 - w' k l) ^ 2 ≤ 1 := by nlinarith [(hw'_box k l).1, (hw'_box k l).2]
            nlinarith [sq_nonneg (t k)]
          calc ((Fintype.card (Fin (M_s k)) : ℝ≥0∞))⁻¹ *
                ∑ l : Fin (M_s k), edist (u_s k l) (w' k l) ^ 2
              ≤ ((M_s k : ℝ≥0∞))⁻¹ * ∑ _l : Fin (M_s k), ENNReal.ofReal (t k ^ 2) := by
                rw [Fintype.card_fin]; gcongr; exact hpt _
            _ = ENNReal.ofReal (t k ^ 2) := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (hMs_pos k).ne')
                    (ENNReal.natCast_ne_top _), one_mul]
        have ht2_lim : Tendsto (fun k => ENNReal.ofReal (t k ^ 2)) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal (ht_tendsto.pow 2)
        have hlim : Tendsto (fun k => 2 * (ENNReal.ofReal (t k ^ 2) +
            transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure (w' k)) μ))
            atTop (𝓝 0) := by
          have := ENNReal.Tendsto.const_mul (ht2_lim.add hw'_Δ)
            (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
          fun k => by
            have : Nonempty (Fin (M_s k)) := ⟨⟨0, hMs_pos k⟩⟩
            exact (transportCost_edist_sq_le_two_mul_add _ (empiricalMeasure (w' k)) _).trans
              (by gcongr; exact hstep k)
      exact ⟨N_s, M_s, u_s, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio, hu_box, hu_mean, hu_Δ,
        hu_mean_tendsto⟩
  constructor
  · -- Existence + (7.82)
    intro μ hμ_prob hμ_supp hμ_mean
    obtain ⟨N_s, M_s, u_s, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio, hu_box, hu_mean, hu_Δ, hu_m⟩ :=
      hseq_approx hμ_supp hμ_mean
    let θ : ℕ → Measure ℝ := fun k =>
      (Measure.pi fun _ : Fin (M_s k) => weightLaw[β * N_s k]).map
        fun a => (∑ l : Fin (M_s k), a l * u_s k l)⁻¹
    have hθ_props : ∀ k, IsProbabilityMeasure (θ k) ∧ (θ k) (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(θ k) ≤ ENNReal.ofReal C₄ := fun k => by
      obtain ⟨h1, h2, h3⟩ := lintegral_enorm_pow_four_map_inv_sum_le hα₀ hβ0 hβ
        (hNs_β k) (hNsM k) (fun l => (hu_box k l).1) (fun l => (hu_box k l).2) (hu_mean k)
      exact ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal hβ_bound)⟩
    have : ∀ k, IsProbabilityMeasure (θ k) := fun k => (hθ_props k).1
    obtain ⟨φ, Aμ, hφ, hAμ_prob, hAμ_mom, hAμ_closed, hAμ_lim⟩ :=
      exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.ofReal_ne_top
        θ (fun k => (hθ_props k).2.2)
    refine ⟨Aμ, hAμ_prob, hAμ_closed (Ici 0) isClosed_Ici fun k => (hθ_props k).2.1, hAμ_mom, ?_⟩
    intro N M hN hNM hMκ u hu0 hu1 hmean Q
    let target := Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹
    -- Upper bound sequence `c k` coming from Proposition 7.6.1 applied to `θ (φ k)` and `target`
    let c : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal (K₀ * (1 / (N_s (φ k) : ℝ) + 1 / (N : ℝ) +
          |(M_s (φ k) : ℝ) / N_s (φ k) - (M : ℝ) / N|) +
        L₀₁ * β ^ 2 * ((M_s (φ k) : ℝ)⁻¹ * ∑ l, u_s (φ k) l - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2) +
      ENNReal.ofReal (L₀₂ * β ^ 3) *
        (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure (u_s (φ k))) μ +
          transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u)))
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (K₀ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
        L₀₁ * β ^ 2 * (∫ x, x ∂μ - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2) +
      ENNReal.ofReal (L₀₂ * β ^ 3) *
        (2 * transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u))
    have hc_lim : Tendsto c atTop (𝓝 C) := by
      have hratio_lim : Tendsto (fun k => |(M_s (φ k) : ℝ) / N_s (φ k) - (M : ℝ) / N|)
          atTop (𝓝 |(1 + α) - (M : ℝ) / N|) := by
        have h1 : Tendsto (fun k => (M_s (φ k) : ℝ) / N_s (φ k)) atTop (𝓝 (1 + α)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          exact (hMs_ratio.comp hφ.tendsto_atTop).congr fun k => by
            simp only [Function.comp_apply, Real.norm_eq_abs]
        exact (h1.sub tendsto_const_nhds).abs
      have hreal : Tendsto (fun k =>
          K₀ * (1 / (N_s (φ k) : ℝ) + 1 / (N : ℝ) +
            |(M_s (φ k) : ℝ) / N_s (φ k) - (M : ℝ) / N|) +
          L₀₁ * β ^ 2 * ((M_s (φ k) : ℝ)⁻¹ * ∑ l, u_s (φ k) l - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2)
          atTop (𝓝 (K₀ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
            L₀₁ * β ^ 2 * (∫ x, x ∂μ - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2)) := by
        have h1 := ((hNs_inv.comp hφ.tendsto_atTop).add
          (tendsto_const_nhds (x := (1 : ℝ) / (N : ℝ)))).add hratio_lim
        have h2 := ((hu_m.comp hφ.tendsto_atTop).sub
          (tendsto_const_nhds (x := (M : ℝ)⁻¹ * ∑ l, u l))).pow 2
        simpa only [Function.comp_apply, zero_add, abs_sub_comm (1 + α)] using
          (h1.const_mul K₀).add (h2.const_mul (L₀₁ * β ^ 2))
      have hΔ : Tendsto (fun k =>
          ENNReal.ofReal (L₀₂ * β ^ 3) *
            (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure (u_s (φ k))) μ +
              transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u))))
          atTop (𝓝 (ENNReal.ofReal (L₀₂ * β ^ 3) *
            (2 * transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u)))) := by
        have h1 := ENNReal.Tendsto.const_mul
          ((hu_Δ.comp hφ.tendsto_atTop).add
            (tendsto_const_nhds (x := transportCost (fun x y : ℝ => edist x y ^ 2) μ
              (empiricalMeasure u))))
          (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
        have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L₀₂ * β ^ 3)) h1
          (Or.inr ENNReal.ofReal_ne_top)
        simpa only [Function.comp_apply, zero_add] using h2
      exact (ENNReal.tendsto_ofReal hreal).add hΔ
    have hle_c : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ (φ k)) target ≤ c k := by
      intro k
      have h1 := h761 hβ0 hβ (hNs_β (φ k)) hN (hNsM (φ k)) (hMsκ (φ k)) hNM hMκ
        (fun l => (hu_box (φ k) l).1) (fun l => (hu_box (φ k) l).2) hu0 hu1 (hu_mean (φ k)) hmean
      refine h1.trans ?_
      dsimp only [c]
      gcongr
      exact transportCost_edist_sq_le_two_mul_add (empiricalMeasure (u_s (φ k))) μ
        (empiricalMeasure u)
    have hlim := transportCost_edist_sq_le_two_mul_of_tendsto hAμ_lim hc_lim
      (Eventually.of_forall hle_c)
    refine hlim.trans (le_of_eq ?_)
    dsimp only [C]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [mul_add, h2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    · congr 1; simp only [K₁, L₁]; ring
    · rw [← mul_assoc, ← mul_assoc,
        mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (L₀₂ * β ^ 3)),
        mul_assoc (ENNReal.ofReal (L₀₂ * β ^ 3)), ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ L₀₂ * β ^ 3)]
      congr 2; simp only [L₂]; ring
  · -- Lipschitz bound (7.83): apply the approximating property of `Aμ` and `Aμ'` to a sequence
    -- `(N_s k, M_s k, u_s k)` approximating `μ`!
    intro μ μ' Aμ Aμ' hμp hμ'p hAμp hAμ'p hμs hμm hμ's hμ'm hAμ hAμ'
    obtain ⟨N_s, M_s, u_s, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio, hu_box, hu_mean, hu_Δ, hu_m⟩ :=
      hseq_approx hμs hμm
    let θ : ℕ → Measure ℝ := fun k =>
      (Measure.pi fun _ : Fin (M_s k) => weightLaw[β * N_s k]).map
        fun a => (∑ l : Fin (M_s k), a l * u_s k l)⁻¹
    have : ∀ k, IsProbabilityMeasure (θ k) := fun k =>
      (lintegral_enorm_pow_four_map_inv_sum_le hα₀ hβ0 hβ (hNs_β k) (hNsM k)
        (fun l => (hu_box k l).1) (fun l => (hu_box k l).2) (hu_mean k)).1
    have hθ_Aμ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Aμ)
        atTop (𝓝 0) := by
      have hsymm : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Aμ =
          transportCost (fun x y : ℝ => edist x y ^ 2) Aμ (θ k) := fun k => by
        rw [transportCost_swap]; simp_rw [edist_comm]
      simp_rw [hsymm]
      have hrhs : Tendsto (fun k =>
          ENNReal.ofReal (K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
            L₁ * β ^ 2 * (∫ x, x ∂μ - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2) +
          ENNReal.ofReal (L₂ * β ^ 3) *
            transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u_s k)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k =>
            K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
            L₁ * β ^ 2 * (∫ x, x ∂μ - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2) atTop (𝓝 0) := by
          have ha := (hNs_inv.add hMs_ratio).const_mul K₁
          have hb := (((tendsto_const_nhds (x := ∫ x, x ∂μ)).sub hu_m).pow 2).const_mul (L₁ * β ^ 2)
          simpa using ha.add hb
        have h2 : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) μ
            (empiricalMeasure (u_s k))) atTop (𝓝 0) := by
          refine hu_Δ.congr fun k => by rw [transportCost_swap]; simp_rw [edist_comm]
        have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L₂ * β ^ 3)) h2
          (Or.inr ENNReal.ofReal_ne_top)
        simpa using (ENNReal.tendsto_ofReal h1).add h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ => zero_le)
        fun k => hAμ (hNs_β k) (hNsM k) (hMsκ k) (fun l => (hu_box k l).1)
          (fun l => (hu_box k l).2) (hu_mean k)
    let c : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal (K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
        L₁ * β ^ 2 * (∫ x, x ∂μ' - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2) +
      ENNReal.ofReal (L₂ * β ^ 3) *
        (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ +
          transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u_s k))))
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (L₁ * β ^ 2 * (∫ x, x ∂μ - ∫ x, x ∂μ') ^ 2) +
      ENNReal.ofReal (L₂ * β ^ 3) * (2 * transportCost (fun x y : ℝ => edist x y ^ 2) μ μ')
    have hc_lim : Tendsto c atTop (𝓝 C) := by
      have hreal : Tendsto (fun k =>
          K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
          L₁ * β ^ 2 * (∫ x, x ∂μ' - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2)
          atTop (𝓝 (L₁ * β ^ 2 * (∫ x, x ∂μ - ∫ x, x ∂μ') ^ 2)) := by
        have ha := (hNs_inv.add hMs_ratio).const_mul K₁
        have hb := (((tendsto_const_nhds (x := ∫ x, x ∂μ')).sub hu_m).pow 2).const_mul (L₁ * β ^ 2)
        simpa [sub_sq_comm (∫ x, x ∂μ')] using ha.add hb
      have h2 : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) μ
          (empiricalMeasure (u_s k))) atTop (𝓝 0) := by
        refine hu_Δ.congr fun k => by rw [transportCost_swap]; simp_rw [edist_comm]
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ =
          transportCost (fun x y : ℝ => edist x y ^ 2) μ μ' := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      have hΔ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L₂ * β ^ 3))
        (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
          ((tendsto_const_nhds (x := transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ)).add h2)
          (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [c, C, hsymm, add_zero] using (ENNReal.tendsto_ofReal hreal).add hΔ
    have hle_c : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Aμ' ≤ c k := fun k => by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Aμ' =
          transportCost (fun x y : ℝ => edist x y ^ 2) Aμ' (θ k) := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      rw [hsymm]
      refine (hAμ' (hNs_β k) (hNsM k) (hMsκ k) (fun l => (hu_box k l).1)
        (fun l => (hu_box k l).2) (hu_mean k)).trans ?_
      dsimp only [c]
      gcongr
      exact transportCost_edist_sq_le_two_mul_add μ' μ (empiricalMeasure (u_s k))
    have hlim := transportCost_edist_sq_le_two_mul_of_tendsto hθ_Aμ hc_lim
      (Eventually.of_forall hle_c)
    refine hlim.trans (le_of_eq ?_)
    dsimp only [C]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [mul_add, h2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    · congr 1; ring
    · rw [← mul_assoc, ← mul_assoc,
        mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (L₂ * β ^ 3)),
        mul_assoc (ENNReal.ofReal (L₂ * β ^ 3)), ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ L₂ * β ^ 3)]
      congr 2; ring

end OperatorA

/-! ### Section 3: Operator `B` (Talagrand, Proposition 7.6.5) -/

section OperatorB

/-- **Empirical approximation for a probability measure `ν` on `[0, ∞)` with finite 4th moment.**
Using truncation at level `b`, the empirical LLN on `[0, b]`, and a diagonal sequence, there exists
a sequence of deterministic tuples `w n : Fin (n + 1) → [0, ∞)` with
`Δ(empiricalMeasure (w n), ν) → 0`. -/
theorem exists_empirical_approx_Ici_of_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Ici (0 : ℝ)) = 1) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hν_mom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C) :
    ∃ (w : ∀ n : ℕ, Fin (n + 1) → ℝ),
      (∀ n i, 0 ≤ w n i) ∧
      Tendsto (fun n => transportCost (fun a b : ℝ => edist a b ^ 2)
        (empiricalMeasure (w n)) ν) atTop (𝓝 0) := by
  -- For any `b > 0`, `ν_b = ν.map (min · b)` is supported on `[0, b]`; scaling by `b⁻¹` maps it
  -- to `[0, 1]`, where `exists_empirical_approx_Icc` gives approximations `w_b n ∈ [0, b]`.
  have htrunc_approx : ∀ (b : ℝ), 0 < b → ∃ (wb : ∀ n : ℕ, Fin (n + 1) → ℝ),
      (∀ n i, wb n i ∈ Icc (0 : ℝ) b) ∧
      Tendsto (fun n => transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (wb n)) (ν.map (fun x => min x b))) atTop (𝓝 0) := by
    intro b hb
    let f : ℝ → ℝ := fun x => min x b / b
    have hfm : Measurable f := (measurable_id.min measurable_const).div_const b
    let μb : Measure ℝ := ν.map f
    have : IsProbabilityMeasure μb := ⟨by
      rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Ici).2 hν_supp)
    have hμb_supp : μb (Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.map_apply hfm measurableSet_Icc, ← measure_univ (μ := ν)]
      refine measure_congr (hν_ae.mono fun x hx => ?_)
      simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_univ, iff_true, f]
      exact ⟨div_nonneg (le_min hx hb.le) hb.le, (div_le_one hb).2 (min_le_right x b)⟩
    obtain ⟨u, hu_box, hu_Δ, -⟩ := exists_empirical_approx_Icc hμb_supp
    refine ⟨fun n i => b * u n i, fun n i => ⟨mul_nonneg hb.le (hu_box n i).1,
      mul_le_of_le_one_right hb.le (hu_box n i).2⟩, ?_⟩
    -- Pushforward along `x ↦ b * x` scales `edist ^ 2` by `b ^ 2`
    have hmap_ν : μb.map (fun x => b * x) = ν.map (fun x => min x b) := by
      rw [Measure.map_map (by fun_prop) hfm]
      congr 1; funext x; simp [f, mul_div_cancel₀ _ hb.ne']
    have hmap_emp : ∀ n, (empiricalMeasure (u n)).map (fun x => b * x) =
        empiricalMeasure (fun i => b * u n i) := fun n =>
      map_empiricalMeasure (u n) (by fun_prop)
    have hscale : ∀ n, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun i => b * u n i)) (ν.map (fun x => min x b)) ≤
        ENNReal.ofReal (b ^ 2) * transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure (u n)) μb := fun n => by
      rw [← hmap_emp n, ← hmap_ν]
      have h1 := transportCost_map_le (f := fun x : ℝ => b * x) (g := fun x : ℝ => b * x)
        (c := fun x y : ℝ => edist x y ^ 2) (by fun_prop) (by fun_prop)
        (measurable_edist.pow_const 2) (empiricalMeasure (u n)) μb
      refine h1.trans (le_of_eq ?_)
      rw [← transportCost_const_mul (measurable_edist.pow_const 2)
        (ENNReal.ofReal_pos.2 (sq_pos_of_pos hb)).ne' ENNReal.ofReal_ne_top]
      congr 1; funext x y
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos hb, ENNReal.ofReal_mul hb.le, mul_pow, ← ENNReal.ofReal_pow hb.le]
    have hlim : Tendsto (fun n => ENNReal.ofReal (b ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure (u n)) μb) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (b ^ 2)) hu_Δ
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) hscale
  -- For every `ε > 0`, eventually there exists `w : Fin (n + 1) → [0, ∞)` with `Δ(emp w, ν) ≤ ε`.
  have hε_ex : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧
        transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure w) ν ≤ ε := by
    intro ε hε
    by_cases hεt : ε = ⊤
    · exact ⟨0, fun n _ => ⟨fun _ => 0, fun _ => le_rfl, hεt ▸ le_top⟩⟩
    set δ := ε / 4 with hδ
    have hδ0 : 0 < δ := ENNReal.div_pos hε.ne' (by simp)
    -- Choose `b > 0` with `C / b^2 ≤ δ`
    obtain ⟨b, hbδ, hb⟩ := (((tendsto_div_ofReal_rpow_atTop hC
      (by norm_num : (0 : ℝ) < 2)).eventually (eventually_le_nhds hδ0)).and
        (eventually_gt_atTop 0)).exists
    have htrunc_le : transportCost (fun x y : ℝ => edist x y ^ 2)
        (ν.map fun x => min x b) ν ≤ δ := by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) (ν.map fun x => min x b) ν =
          transportCost (fun x y : ℝ => edist x y ^ 2) ν (ν.map fun x => min x b) := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      rw [hsymm]
      refine (transportCost_edist_sq_map_min_le ν hb).trans ?_
      have h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂ν = ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν := by
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, Real.norm_eq_abs,
          show |x| ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      rw [h4, ENNReal.ofReal_pow hb.le, ← ENNReal.rpow_natCast]
      exact (ENNReal.div_le_div_right hν_mom _).trans (by
        simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num] using hbδ)
    obtain ⟨wb, hwb_box, hwb_lim⟩ := htrunc_approx b hb
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hwb_lim) δ hδ0)
    refine ⟨N₀, fun n hn => ⟨wb n, fun i => (hwb_box n i).1, ?_⟩⟩
    have : IsProbabilityMeasure (ν.map fun x => min x b) := ⟨by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    calc transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure (wb n)) ν
        ≤ 2 * (transportCost (fun a b : ℝ => edist a b ^ 2)
            (empiricalMeasure (wb n)) (ν.map fun x => min x b) +
          transportCost (fun a b : ℝ => edist a b ^ 2) (ν.map fun x => min x b) ν) :=
          transportCost_edist_sq_le_two_mul_add _ _ _
      _ ≤ 2 * (δ + δ) := by gcongr; exact hN₀ n hn
      _ = 4 * δ := by ring
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  -- For each `n`, pick `w n` with `Δ(emp(w n), ν)` within `1 / (n + 1)` of the infimum over `w ≥ 0`
  let infΔ : ℕ → ℝ≥0∞ := fun n =>
    ⨅ (w : Fin (n + 1) → ℝ) (_ : ∀ i, 0 ≤ w i),
      transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure w) ν
  have hinf_lim : Tendsto infΔ atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hε_ex ε hε
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨w, hw0, hw_le⟩ := hN₀ n hn
    exact (iInf₂_le w hw0).trans hw_le
  have hpick : ∀ n : ℕ, ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧
      transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure w) ν ≤
        infΔ n + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    rcases eq_or_ne (infΔ n) ⊤ with htop | hfin
    · exact ⟨fun _ => 0, fun _ => le_rfl, by rw [htop, top_add]; exact le_top⟩
    · have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
      have hlt : infΔ n < infΔ n + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.lt_add_right hfin hpos.ne'
      obtain ⟨w, hw⟩ := iInf_lt_iff.1 hlt
      obtain ⟨hw0, hle⟩ := iInf_lt_iff.1 hw
      exact ⟨w, hw0, hle.le⟩
  choose w hw0 hw_le using hpick
  refine ⟨w, hw0, ?_⟩
  have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto (fun n => infΔ n + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using hinf_lim.add hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ => zero_le) hw_le

/-- **Scaling comparison for the finite-`N` `B`-operator** (the analogue of Proposition 7.6.1 for
`B`, simpler because `1 / (1 + ∑ a_N w)` has denominator `≥ 1` and values in `[0, 1]`).
For `0 < β ≤ 2`, `β N ≥ 1`, `β N' ≥ 1`, and `w : Fin N → [0, ∞)`, `w' : Fin N' → [0, ∞)`:
```
Δ(L((1 + ∑ a_N w)⁻¹), L((1 + ∑ a_{N'} w')⁻¹))
  ≤ ENNReal.ofReal ((9 / β^2) * (1 / N) * (N⁻¹ ∑ w^2) + (16 / β^4) * (1 / N^2) * (N⁻¹ ∑ w)^2
      + (9 / β^2) * (1 / N') * (N'⁻¹ ∑ w'^2) + (16 / β^4) * (1 / N'^2) * (N'⁻¹ ∑ w')^2)
    + ...
```
Wait: for `B`, we only need:
1. Block repetition (`N → N * R`, `w → wRep`): coupling `(Y_k, Y'_k)` from Lemma 7.6.9 gives
   `E ((1 + ∑ Y_k w_k)⁻¹ - (1 + ∑ Y'_k w_k)⁻¹)^2 ≤ E (∑ |Y_k - Y'_k| w_k)^2`
   `= ∑ Var(|Y_k - Y'_k|) w_k^2 + (∑ E|Y_k - Y'_k| w_k)^2`
   `≤ (9 / (4 γ^2)) ∑ w_k^2 + (4 / γ^4) (∑ w_k)^2`
   `= (9 / (4 β^2 N)) (N⁻¹ ∑ w_k^2) + (4 / (β^4 N^2)) (N⁻¹ ∑ w_k)^2`!
2. Equal size (`N = N'`): by Lemma 7.5.3 (`integral_sq_inv_one_add_sub_le`),
   `Δ(L((1 + ∑ a_N w)⁻¹), L((1 + ∑ a_N w')⁻¹)) ≤ (2 / β^2) Δ(η, η')`!
   (No weight difference at all when `N = N'`, because `γ = β N = β N'`!)
Wait — THAT'S SO MUCH SIMPLER THAN PROPOSITION 7.6.1! When we pass to `N * N'` by repeating `w`
`N'` times (scaling `γ = β N` to `γ' = β N N'`) and repeating `w'` `N` times (scaling `γ = β N'`
to `γ' = β N' N = β N N'`), the two weight scales become IDENTICAL (`β N N'`)!
So there is NO Term I at all for `B`! Only two block repetitions + Lemma 7.5.3! -/
theorem transportCost_edist_sq_inv_one_add_blockRepeat_le
    {N R : ℕ} (hR : 0 < R) {γ : ℝ} (hγ : 0 < γ)
    {w : Fin N → ℝ} (hw0 : 0 ≤ w) :
    let Q₁ := Measure.pi fun _ : Fin N => weightLaw[γ]
    let Q₂ := Measure.pi fun _ : Fin N × Fin R => weightLaw[γ * R]
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q₁.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹)
        (Q₂.map fun b => (1 + ∑ p : Fin N × Fin R, b p * w p.1)⁻¹) ≤
      ENNReal.ofReal ((9 / (4 * γ ^ 2)) * ∑ k : Fin N, w k ^ 2 +
        (4 / γ ^ 4) * (∑ k : Fin N, w k) ^ 2) := by
  intro Q₁ Q₂
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have : IsProbabilityMeasure weightLaw[γ * R] := isProbabilityMeasure_map_exp_neg_mul (γ * R)
  set unif := volume.restrict (Icc (0 : ℝ) 1)
  set ν := Measure.pi fun _ : Fin R => unif
  set P := Measure.pi fun _ : Fin N => ν
  let Y : (Fin R → ℝ) → ℝ := fun x => exp (-(γ * (1 - (1 - univ.inf' univ_nonempty x) ^ R)))
  let Y' : (Fin R → ℝ) → ℝ := fun x => ∑ r : Fin R, exp (-(γ * R * x r))
  have hYm : Measurable Y :=
    (measurable_const.mul
      (measurable_const.sub ((measurable_const.sub measurable_min).pow_const R))).neg.exp
  have hY'm : Measurable Y' :=
    Finset.measurable_sum _ fun r _ => (measurable_const.mul (measurable_pi_apply r)).neg.exp
  obtain ⟨hY_law, hD1_int, hD1_le, hD2_int, hD2_le⟩ := lemma_7_6_9_minCoupling hR hγ
  let S : (Fin N → Fin R → ℝ) → ℝ := fun x => 1 + ∑ k : Fin N, Y (x k) * w k
  let S' : (Fin N → Fin R → ℝ) → ℝ := fun x => 1 + ∑ k : Fin N, Y' (x k) * w k
  have hSm : Measurable S := measurable_const.add
    (Finset.measurable_sum _ fun k _ => (hYm.comp (measurable_pi_apply k)).mul measurable_const)
  have hS'm : Measurable S' := measurable_const.add
    (Finset.measurable_sum _ fun k _ => (hY'm.comp (measurable_pi_apply k)).mul measurable_const)
  -- Marginals
  have hS_law : P.map (fun x => (S x)⁻¹) = Q₁.map (fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹) := by
    let Φ₁ : (Fin N → Fin R → ℝ) → (Fin N → ℝ) := fun x k => Y (x k)
    have hΦ₁m : Measurable Φ₁ := measurable_pi_iff.2 fun k => hYm.comp (measurable_pi_apply k)
    have hΦ₁_map : P.map Φ₁ = Q₁ := by
      rw [Measure.pi_map_pi fun _ => hYm.aemeasurable]; congr 1; funext _; exact hY_law
    have hcomp : (fun x => (S x)⁻¹) =
        (fun a : Fin N → ℝ => (1 + ∑ k : Fin N, a k * w k)⁻¹) ∘ Φ₁ := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) hΦ₁m, hΦ₁_map]
  have hS'_law : P.map (fun x => (S' x)⁻¹) =
      Q₂.map (fun b => (1 + ∑ p : Fin N × Fin R, b p * w p.1)⁻¹) := by
    have hmp_e : MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin R) ℝ).symm P
        (Measure.pi fun _ : Fin N × Fin R => unif) :=
      measurePreserving_curry_symm (fun (_ : Fin N) (_ : Fin R) => unif)
    let Φ₂ : (Fin N → Fin R → ℝ) → (Fin N × Fin R → ℝ) :=
      fun x p => exp (-(γ * R * x p.1 p.2))
    have hΦ₂m : Measurable Φ₂ := measurable_pi_iff.2 fun p => by
      have hcoord : Measurable (fun x : Fin N → Fin R → ℝ => x p.1 p.2) :=
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      exact (measurable_const.mul hcoord).neg.exp
    have hΦ₂_map : P.map Φ₂ = Q₂ := by
      let ψ : (Fin N × Fin R → ℝ) → (Fin N × Fin R → ℝ) := fun z p => exp (-(γ * R * z p))
      have hψm : Measurable ψ := measurable_pi_iff.2 fun p =>
        (measurable_const.mul (measurable_pi_apply p)).neg.exp
      have hcomp : Φ₂ = ψ ∘ (MeasurableEquiv.curry (Fin N) (Fin R) ℝ).symm := rfl
      rw [hcomp, ← Measure.map_map hψm hmp_e.measurable, hmp_e.map_eq,
        Measure.pi_map_pi fun _ =>
          (by fun_prop : Measurable fun t : ℝ => exp (-(γ * R * t))).aemeasurable]
    have hcomp : (fun x => (S' x)⁻¹) =
        (fun b : Fin N × Fin R → ℝ => (1 + ∑ p : Fin N × Fin R, b p * w p.1)⁻¹) ∘ Φ₂ := by
      funext x; dsimp only [Function.comp_apply, S', Y', Φ₂]
      congr 2; simp only [sum_mul, Fintype.sum_prod_type]
    rw [hcomp, ← Measure.map_map (by fun_prop) hΦ₂m, hΦ₂_map]
  refine (transportCost_le_lintegral (P := P) (X := fun x => (S x)⁻¹) (Y := fun x => (S' x)⁻¹)
    ⟨hSm.inv.aemeasurable, hS_law⟩ ⟨hS'm.inv.aemeasurable, hS'_law⟩
    (measurable_edist.pow_const 2)).trans ?_
  -- Pointwise bound: `|(S x)⁻¹ - (S' x)⁻¹| ≤ ∑ w k * |Y (x k) - Y' (x k)|`
  let D : (Fin R → ℝ) → ℝ := fun z => |Y z - Y' z|
  have hDm : Measurable D := continuous_abs.measurable.comp (hYm.sub hY'm)
  have hpt : ∀ x : Fin N → Fin R → ℝ,
      edist ((S x)⁻¹) ((S' x)⁻¹) ^ 2 ≤ ENNReal.ofReal ((∑ k : Fin N, w k * D (x k)) ^ 2) := by
    intro x
    have hS1 : 1 ≤ S x := by
      have : 0 ≤ ∑ k : Fin N, Y (x k) * w k :=
        sum_nonneg fun k _ => mul_nonneg (exp_pos _).le (hw0 k)
      linarith
    have hS'1 : 1 ≤ S' x := by
      have : 0 ≤ ∑ k : Fin N, Y' (x k) * w k :=
        sum_nonneg fun k _ => mul_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (hw0 k)
      linarith
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : |(S x)⁻¹ - (S' x)⁻¹| ≤ ∑ k : Fin N, w k * D (x k) := by
      rw [show (S x)⁻¹ - (S' x)⁻¹ = (S' x - S x) / (S x * S' x) by field_simp,
        abs_div, abs_of_pos (by positivity : 0 < S x * S' x)]
      calc |S' x - S x| / (S x * S' x) ≤ |S' x - S x| :=
            div_le_self (abs_nonneg _) (by nlinarith)
        _ = |∑ k : Fin N, (Y' (x k) - Y (x k)) * w k| := by
            congr 1; simp only [S', S]; rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
            exact sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin N, |(Y' (x k) - Y (x k)) * w k| := abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin N, w k * D (x k) := sum_congr rfl fun k _ => by
            rw [abs_mul, abs_of_nonneg (hw0 k), mul_comm, abs_sub_comm]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  refine (lintegral_mono hpt).trans ?_
  -- Apply `integral_sq_sum_mul_le` to the i.i.d. variables `ε k x = D (x k)`
  set ε : Fin N → (Fin N → Fin R → ℝ) → ℝ := fun k x => D (x k)
  have hεm : ∀ k, Measurable (ε k) := fun k => hDm.comp (measurable_pi_apply k)
  have hind : Pairwise fun k l : Fin N => IndepFun (ε k) (ε l) P :=
    fun k l hkl => (iIndepFun_pi (μ := fun _ : Fin N => ν) (X := fun _ => D)
      fun _ => hDm.aemeasurable).indepFun hkl
  have hL2 : ∀ k, MemLp (ε k) 2 P := fun k => by
    have hmp := measurePreserving_eval (fun _ : Fin N => ν) k
    have hD_L2 : MemLp D 2 ν := by
      refine memLp_two_iff_integrable_sq hDm.aestronglyMeasurable |>.2 ?_
      exact hD2_int.congr (Filter.Eventually.of_forall fun z => (sq_abs _).symm)
    exact hD_L2.comp_measurePreserving hmp
  have hmean_eq : ∀ k, ∫ x, ε k x ∂P = ∫ z, D z ∂ν := fun k => by
    have hmp := measurePreserving_eval (fun _ : Fin N => ν) k
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hDm.aestronglyMeasurable]
  have hvar : ∀ k, Var[ε k; P] ≤ 9 / (4 * γ ^ 2) := fun k => by
    refine (variance_le_expectation_sq (hεm k).aestronglyMeasurable).trans ?_
    have hmp := measurePreserving_eval (fun _ : Fin N => ν) k
    have hsq_eq : ∫ x, (ε k ^ 2) x ∂P = ∫ z, D z ^ 2 ∂ν := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable (hDm.pow_const 2).aestronglyMeasurable]
      rfl
    rw [hsq_eq]
    simpa only [D, sq_abs] using hD2_le
  have hsum_int : Integrable (fun x => (∑ k : Fin N, w k * ε k x) ^ 2) P := by
    have hZ : MemLp (fun x => ∑ k : Fin N, w k * ε k x) 2 P :=
      memLp_finsetSum (s := (univ : Finset (Fin N))) (f := fun k x => w k * ε k x)
        fun k _ => (hL2 k).const_mul (w k)
    exact (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).1 hZ
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_int
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hkey := integral_sq_sum_mul_le hind hL2 hmean_eq hvar w
  have hED_le : ∫ z, D z ∂ν ≤ 2 / γ ^ 2 := hD1_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hED_nn : 0 ≤ ∫ z, D z ∂ν := integral_nonneg fun _ => abs_nonneg _
  have hED_sq : (∫ z, D z ∂ν) ^ 2 ≤ 4 / γ ^ 4 := by
    have := pow_le_pow_left₀ hED_nn hED_le 2
    refine this.trans_eq ?_; ring
  refine hkey.trans ?_
  gcongr

/-- **Scaling comparison for the finite-`N` `B`-operator** (analogue of Proposition 7.6.1 for
`B`). For `0 < β ≤ 2`, `β N ≥ 1`, `β N' ≥ 1`, and `w : Fin N → [0, ∞)`, `w' : Fin N' → [0, ∞)`:
```
Δ(L((1 + ∑ a_N w)⁻¹), L((1 + ∑ a_{N'} w')⁻¹))
  ≤ ENNReal.ofReal ((9 / (2 β^2 N) + 8 / (β^4 N^2)) * (N⁻¹ ∑ w^2)
      + (9 / (β^2 N') + 16 / (β^4 N'^2)) * (N'⁻¹ ∑ w'^2))
    + ENNReal.ofReal (8 / β^2) * Δ(empiricalMeasure w, empiricalMeasure w').
```
Here `(N⁻¹ ∑ w)^2 ≤ N⁻¹ ∑ w^2` by Cauchy-Schwarz. -/
theorem transportCost_edist_sq_inv_one_add_scaling_le
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    {N N' : ℕ} (hN : 1 ≤ β * N) (hN' : 1 ≤ β * N')
    {w : Fin N → ℝ} (hw0 : 0 ≤ w) {w' : Fin N' → ℝ} (hw0' : 0 ≤ w') :
    let Q := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let Q' := Measure.pi fun _ : Fin N' => weightLaw[β * N']
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹)
        (Q'.map fun a => (1 + ∑ k : Fin N', a k * w' k)⁻¹) ≤
      ENNReal.ofReal ((9 / (2 * β ^ 2 * N) + 8 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2) +
          (9 / (β ^ 2 * N') + 16 / (β ^ 4 * N' ^ 2)) *
            ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2)) +
      ENNReal.ofReal (8 / β ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure w) (empiricalMeasure w') := by
  intro Q Q'
  have : IsProbabilityMeasure weightLaw[β * N] := isProbabilityMeasure_map_exp_neg_mul (β * N)
  have : IsProbabilityMeasure weightLaw[β * N'] := isProbabilityMeasure_map_exp_neg_mul (β * N')
  have hN0 : 0 < (N : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have hN'0 : 0 < (N' : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have hNpos : 0 < N := Nat.cast_pos.1 hN0
  have hN'pos : 0 < N' := Nat.cast_pos.1 hN'0
  let γ₁₂ : ℝ := β * N * N'
  have hγ₁₂_ge : 1 ≤ γ₁₂ := one_le_mul_of_one_le_of_one_le hN (Nat.one_le_cast.2 hN'pos)
  have hγ₁₂_eq : β * N' * N = γ₁₂ := by simp only [γ₁₂]; ring
  let Q₁₂ := Measure.pi fun _ : Fin (N * N') => weightLaw[γ₁₂]
  have : IsProbabilityMeasure weightLaw[γ₁₂] := isProbabilityMeasure_map_exp_neg_mul γ₁₂
  let eNN' : Fin N × Fin N' ≃ Fin (N * N') := finProdFinEquiv
  let eN'N : Fin N' × Fin N ≃ Fin (N * N') :=
    (Equiv.prodComm (Fin N') (Fin N)).trans finProdFinEquiv
  let wRep : Fin (N * N') → ℝ := fun k => w (eNN'.symm k).1
  let wRep' : Fin (N * N') → ℝ := fun k => w' (eN'N.symm k).1
  let L := Q.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹
  let L' := Q'.map fun a => (1 + ∑ k : Fin N', a k * w' k)⁻¹
  let LRep := Q₁₂.map fun a => (1 + ∑ k : Fin (N * N'), a k * wRep k)⁻¹
  let LRep' := Q₁₂.map fun a => (1 + ∑ k : Fin (N * N'), a k * wRep' k)⁻¹
  have : IsProbabilityMeasure LRep := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure LRep' := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- Helper: `(∑ v)^2 ≤ n * ∑ v^2`
  have hCS_avg : ∀ {n : ℕ} (hn : 0 < (n : ℝ)) (v : Fin n → ℝ),
      (9 / (4 * (β * n) ^ 2)) * ∑ k : Fin n, v k ^ 2 +
        (4 / (β * n) ^ 4) * (∑ k : Fin n, v k) ^ 2 ≤
      (9 / (4 * β ^ 2 * n) + 4 / (β ^ 4 * n ^ 2)) * ((n : ℝ)⁻¹ * ∑ k : Fin n, v k ^ 2) := by
    intro n hn v
    have hCS : (∑ k : Fin n, v k) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, v k ^ 2 := by
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1 : ℝ)) v
      simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] using h
    calc (9 / (4 * (β * n) ^ 2)) * ∑ k : Fin n, v k ^ 2 +
            (4 / (β * n) ^ 4) * (∑ k : Fin n, v k) ^ 2
        ≤ (9 / (4 * (β * n) ^ 2)) * ∑ k : Fin n, v k ^ 2 +
            (4 / (β * n) ^ 4) * ((n : ℝ) * ∑ k : Fin n, v k ^ 2) := by gcongr
      _ = (9 / (4 * β ^ 2 * n) + 4 / (β ^ 4 * n ^ 2)) * ((n : ℝ)⁻¹ * ∑ k : Fin n, v k ^ 2) := by
          field_simp
  -- Reindexing helper for `LRep` and `LRep'`
  have hreidx1 : (Measure.pi fun _ : Fin N × Fin N' => weightLaw[γ₁₂]).map
      (fun b => (1 + ∑ p : Fin N × Fin N', b p * w p.1)⁻¹) = LRep := by
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (N * N') => weightLaw[γ₁₂]) eNN'
    have hcomp : (fun b : Fin N × Fin N' → ℝ => (1 + ∑ p : Fin N × Fin N', b p * w p.1)⁻¹) =
        (fun a : Fin (N * N') → ℝ => (1 + ∑ k : Fin (N * N'), a k * wRep k)⁻¹) ∘
          MeasurableEquiv.piCongrLeft (fun _ => ℝ) eNN' := by
      funext b; congr 2
      exact Fintype.sum_equiv eNN' _ _ fun p => by
        simp [wRep, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
  have hreidx2 : (Measure.pi fun _ : Fin N' × Fin N => weightLaw[β * N' * N]).map
      (fun b => (1 + ∑ p : Fin N' × Fin N, b p * w' p.1)⁻¹) = LRep' := by
    rw [hγ₁₂_eq]
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (N * N') => weightLaw[γ₁₂]) eN'N
    have hcomp : (fun b : Fin N' × Fin N → ℝ => (1 + ∑ p : Fin N' × Fin N, b p * w' p.1)⁻¹) =
        (fun a : Fin (N * N') → ℝ => (1 + ∑ k : Fin (N * N'), a k * wRep' k)⁻¹) ∘
          MeasurableEquiv.piCongrLeft (fun _ => ℝ) eN'N := by
      funext b; congr 2
      exact Fintype.sum_equiv eN'N _ _ fun p => by
        simp [wRep', MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
  -- Step 1: Block repetition bounds
  have hblk1 : transportCost (fun x y : ℝ => edist x y ^ 2) L LRep ≤
      ENNReal.ofReal ((9 / (4 * β ^ 2 * N) + 4 / (β ^ 4 * N ^ 2)) *
        ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) := by
    have h1 := transportCost_edist_sq_inv_one_add_blockRepeat_le hN'pos
      (by positivity : 0 < β * N) hw0
    dsimp only at h1
    rw [hreidx1] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (hCS_avg hN0 w))
  have hblk2 : transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' ≤
      ENNReal.ofReal ((9 / (4 * β ^ 2 * N') + 4 / (β ^ 4 * N' ^ 2)) *
        ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2)) := by
    have h1 := transportCost_edist_sq_inv_one_add_blockRepeat_le hNpos
      (by positivity : 0 < β * N') hw0'
    dsimp only at h1
    rw [hreidx2] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (hCS_avg hN'0 w'))
  -- Step 2: Equal-size comparison via Lemma 7.5.3 + optimal permutation (Lemma 7.5.2)
  have hemp_blk : ∀ {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (v : Fin A → ℝ),
      empiricalMeasure (fun p : Fin A × Fin B => v p.1) = empiricalMeasure v := by
    intro A B hA hB v
    have hA0 : (A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
    have hB0 : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
    have hBt : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
    ext s hs
    rw [empiricalMeasure_apply _ hs, empiricalMeasure_apply _ hs, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hA0) (Or.inl (ENNReal.natCast_ne_top A)), Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [mul_comm ((A : ℝ≥0∞)⁻¹), mul_comm ((B : ℝ≥0∞)⁻¹), mul_assoc, ← mul_assoc ((B : ℝ≥0∞)⁻¹),
      ENNReal.inv_mul_cancel hB0 hBt, one_mul]
  have hemp1 : empiricalMeasure wRep = empiricalMeasure w := by
    have h1 : empiricalMeasure wRep = empiricalMeasure (fun p : Fin N × Fin N' => w p.1) := by
      have hcomp : (fun p : Fin N × Fin N' => w p.1) = wRep ∘ eNN' := by funext p; simp [wRep]
      rw [hcomp, empiricalMeasure_comp_equiv]
    rw [h1, hemp_blk hNpos hN'pos w]
  have hemp2 : empiricalMeasure wRep' = empiricalMeasure w' := by
    have h1 : empiricalMeasure wRep' = empiricalMeasure (fun p : Fin N' × Fin N => w' p.1) := by
      have hcomp : (fun p : Fin N' × Fin N => w' p.1) = wRep' ∘ eN'N := by funext p; simp [wRep']
      rw [hcomp, empiricalMeasure_comp_equiv]
    rw [h1, hemp_blk hN'pos hNpos w']
  obtain ⟨σ, hσ⟩ := exists_perm_transportCost_empiricalMeasure_eq
    (c := fun x y : ℝ => edist x y ^ 2) (measurable_edist.pow_const 2) wRep wRep'
  have hLRep'_perm : Q₁₂.map (fun a => (1 + ∑ k : Fin (N * N'), a k * wRep' (σ k))⁻¹) = LRep' := by
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (N * N') => weightLaw[γ₁₂]) σ
    have hcomp : (fun a : Fin (N * N') → ℝ => (1 + ∑ k : Fin (N * N'), a k * wRep' (σ k))⁻¹) =
        (fun a : Fin (N * N') → ℝ => (1 + ∑ k : Fin (N * N'), a k * wRep' k)⁻¹) ∘
          MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ := by
      funext a; congr 2
      exact Fintype.sum_equiv σ _ _ fun k => by
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
  have hmid : transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' ≤
      ENNReal.ofReal (2 / β ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure w) (empiricalMeasure w') := by
    rw [← hLRep'_perm]
    refine (transportCost_le_lintegral (P := Q₁₂)
      (X := fun a => (1 + ∑ k : Fin (N * N'), a k * wRep k)⁻¹)
      (Y := fun a => (1 + ∑ k : Fin (N * N'), a k * wRep' (σ k))⁻¹)
      ⟨(by fun_prop : Measurable _).aemeasurable, rfl⟩
      ⟨(by fun_prop : Measurable _).aemeasurable, rfl⟩
      (measurable_edist.pow_const 2)).trans ?_
    -- Use `integral_sq_inv_one_add_sub_le`
    have h01 : ∀ᵐ t ∂weightLaw[γ₁₂], t ∈ Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht =>
        ⟨(exp_pos _).le.trans ht.1, ht.2⟩
    have hind : Pairwise fun k l : Fin (N * N') =>
        IndepFun (fun a : Fin (N * N') → ℝ => a k) (fun a : Fin (N * N') → ℝ => a l) Q₁₂ :=
      fun k l hkl => (iIndepFun_pi (μ := fun _ : Fin (N * N') => weightLaw[γ₁₂])
        (X := fun _ t => t) fun _ => measurable_id.aemeasurable).indepFun hkl
    have hL2 : ∀ k : Fin (N * N'), MemLp (fun a : Fin (N * N') → ℝ => a k) 2 Q₁₂ := fun k =>
      MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable 1
        ((ae_forall_mem_Icc_pi (ι := Fin (N * N')) h01).mono fun a ha => by
          rw [Real.norm_eq_abs, abs_of_nonneg (ha k).1]; exact (ha k).2)
    have hnn : ∀ k : Fin (N * N'), ∀ᵐ a ∂Q₁₂, 0 ≤ a k := fun k =>
      (ae_forall_mem_Icc_pi (ι := Fin (N * N')) h01).mono fun a ha => (ha k).1
    have hmean_eq : ∀ k : Fin (N * N'), ∫ a, a k ∂Q₁₂ = ∫ t, t ∂weightLaw[γ₁₂] := fun k => by
      have hmp := measurePreserving_eval (fun _ : Fin (N * N') => weightLaw[γ₁₂]) k
      rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable (f := fun t : ℝ => t)
        measurable_id.aestronglyMeasurable).symm
    have hvar : ∀ k : Fin (N * N'), Var[fun a : Fin (N * N') → ℝ => a k; Q₁₂] ≤ 1 / (2 * γ₁₂) := by
      intro k
      refine (variance_le_expectation_sq (measurable_pi_apply k).aestronglyMeasurable).trans ?_
      have hmp := measurePreserving_eval (fun _ : Fin (N * N') => weightLaw[γ₁₂]) k
      have hsq : ∫ a, ((fun a : Fin (N * N') → ℝ => a k) ^ 2) a ∂Q₁₂ =
          ∫ t, t ^ 2 ∂weightLaw[γ₁₂] := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]; rfl
      rw [hsq]
      exact integral_sq_map_exp_neg_mul_le (by positivity)
    have h753 := integral_sq_inv_one_add_sub_le hind hL2 hnn hmean_eq hvar
      (w := wRep) (w' := fun k => wRep' (σ k)) (fun k => hw0 _) (fun k => hw0' _)
    have hdiff_int : Integrable (fun a : Fin (N * N') → ℝ =>
        ((1 + ∑ k, a k * wRep k)⁻¹ - (1 + ∑ k, a k * wRep' (σ k))⁻¹) ^ 2) Q₁₂ := by
      refine Integrable.of_bound (by fun_prop) 1
        ((ae_forall_mem_Icc_pi (ι := Fin (N * N')) h01).mono fun a ha => ?_)
      have h1 : 0 ≤ (1 + ∑ k, a k * wRep k)⁻¹ ∧ (1 + ∑ k, a k * wRep k)⁻¹ ≤ 1 := by
        have hs : 0 ≤ ∑ k, a k * wRep k := sum_nonneg fun k _ => mul_nonneg (ha k).1 (hw0 _)
        exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
      have h2 : 0 ≤ (1 + ∑ k, a k * wRep' (σ k))⁻¹ ∧ (1 + ∑ k, a k * wRep' (σ k))⁻¹ ≤ 1 := by
        have hs : 0 ≤ ∑ k, a k * wRep' (σ k) := sum_nonneg fun k _ => mul_nonneg (ha k).1 (hw0' _)
        exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hpt_eq : ∀ a : Fin (N * N') → ℝ,
        edist ((1 + ∑ k, a k * wRep k)⁻¹) ((1 + ∑ k, a k * wRep' (σ k))⁻¹) ^ 2 =
          ENNReal.ofReal (((1 + ∑ k, a k * wRep k)⁻¹ - (1 + ∑ k, a k * wRep' (σ k))⁻¹) ^ 2) := by
      intro a
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [hpt_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [← one_div]
    have hmean_nn : 0 ≤ ∫ t, t ∂weightLaw[γ₁₂] :=
      integral_nonneg_of_ae (h01.mono fun _ h => h.1)
    have hmean_le : ∫ t, t ∂weightLaw[γ₁₂] ≤ 1 / γ₁₂ :=
      integral_map_exp_neg_mul_le (by positivity)
    have hCS : (∑ k : Fin (N * N'), (wRep k - wRep' (σ k))) ^ 2 ≤
        ((N * N' : ℕ) : ℝ) * ∑ k : Fin (N * N'), (wRep k - wRep' (σ k)) ^ 2 := by
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (N * N'))) (fun _ => (1 : ℝ))
        (fun k => wRep k - wRep' (σ k))
      simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] using h
    have hsum_nn : 0 ≤ ∑ k : Fin (N * N'), (wRep k - wRep' (σ k)) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hle_real : ∫ a, (1 / (1 + ∑ k, a k * wRep k) - 1 / (1 + ∑ k, a k * wRep' (σ k))) ^ 2 ∂Q₁₂ ≤
        (2 / β ^ 2) * (((N * N' : ℕ) : ℝ)⁻¹ * ∑ k : Fin (N * N'), (wRep k - wRep' (σ k)) ^ 2) := by
      refine h753.trans ?_
      have hm2 : (∫ t, t ∂weightLaw[γ₁₂]) ^ 2 ≤ (1 / γ₁₂) ^ 2 :=
        pow_le_pow_left₀ hmean_nn hmean_le 2
      have hcoef : 1 / (2 * γ₁₂) + (1 / γ₁₂) ^ 2 * ((N * N' : ℕ) : ℝ) ≤
          (2 / β ^ 2) * ((N * N' : ℕ) : ℝ)⁻¹ := by
        have hNN'pos : (0 : ℝ) < ((N * N' : ℕ) : ℝ) := by positivity
        have h1 : 1 / (2 * γ₁₂) + (1 / γ₁₂) ^ 2 * ((N * N' : ℕ) : ℝ) =
            (β / 2 + 1) / β ^ 2 * ((N * N' : ℕ) : ℝ)⁻¹ := by
          simp only [γ₁₂, Nat.cast_mul]; field_simp
        rw [h1]
        have : (β / 2 + 1) / β ^ 2 ≤ 2 / β ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc 1 / (2 * γ₁₂) * ∑ k, (wRep k - wRep' (σ k)) ^ 2 +
              (∫ t, t ∂weightLaw[γ₁₂]) ^ 2 * (∑ k, (wRep k - wRep' (σ k))) ^ 2
          ≤ 1 / (2 * γ₁₂) * ∑ k, (wRep k - wRep' (σ k)) ^ 2 +
              (1 / γ₁₂) ^ 2 * (((N * N' : ℕ) : ℝ) * ∑ k, (wRep k - wRep' (σ k)) ^ 2) := by gcongr
        _ = (1 / (2 * γ₁₂) + (1 / γ₁₂) ^ 2 * ((N * N' : ℕ) : ℝ)) *
              ∑ k, (wRep k - wRep' (σ k)) ^ 2 := by ring
        _ ≤ ((2 / β ^ 2) * ((N * N' : ℕ) : ℝ)⁻¹) * ∑ k, (wRep k - wRep' (σ k)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef hsum_nn
        _ = (2 / β ^ 2) * (((N * N' : ℕ) : ℝ)⁻¹ * ∑ k, (wRep k - wRep' (σ k)) ^ 2) := by ring
    refine (ENNReal.ofReal_le_ofReal hle_real).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← hemp1, ← hemp2, hσ, Fintype.card_fin]
    have hNN'pos : (0 : ℝ) < (N * N' : ℕ) := by positivity
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hNN'pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1; refine sum_congr rfl fun k _ => ?_
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  -- Step 3: Glue `L - LRep - LRep' - L'`
  have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) LRep' L' =
      transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
    rw [transportCost_swap]; simp_rw [edist_comm]
  have hglue : transportCost (fun x y : ℝ => edist x y ^ 2) L L' ≤
      2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
      4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
      4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
    calc transportCost (fun x y : ℝ => edist x y ^ 2) L L'
        ≤ 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            transportCost (fun x y : ℝ => edist x y ^ 2) LRep L') :=
          transportCost_edist_sq_le_two_mul_add L LRep L'
      _ ≤ 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            2 * (transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
              transportCost (fun x y : ℝ => edist x y ^ 2) LRep' L')) := by
          gcongr; exact transportCost_edist_sq_le_two_mul_add LRep LRep' L'
      _ = 2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
            4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
          rw [hsymm]; ring
  refine hglue.trans ?_
  have hw2_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have hw'2_nn : 0 ≤ (N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  calc 2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
        4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
        4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep'
      ≤ 2 * ENNReal.ofReal ((9 / (4 * β ^ 2 * N) + 4 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) +
        4 * (ENNReal.ofReal (2 / β ^ 2) *
          transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) (empiricalMeasure w')) +
        4 * ENNReal.ofReal ((9 / (4 * β ^ 2 * N') + 4 / (β ^ 4 * N' ^ 2)) *
            ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2)) := by gcongr
    _ = (2 * ENNReal.ofReal ((9 / (4 * β ^ 2 * N) + 4 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) +
          4 * ENNReal.ofReal ((9 / (4 * β ^ 2 * N') + 4 / (β ^ 4 * N' ^ 2)) *
            ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2))) +
        (4 * ENNReal.ofReal (2 / β ^ 2)) *
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (empiricalMeasure w) (empiricalMeasure w') := by ring
    _ = ENNReal.ofReal ((9 / (2 * β ^ 2 * N) + 8 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2) +
          (9 / (β ^ 2 * N') + 16 / (β ^ 4 * N' ^ 2)) *
            ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2)) +
        ENNReal.ofReal (8 / β ^ 2) *
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (empiricalMeasure w) (empiricalMeasure w') := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      · congr 1; ring
      · congr 2; ring

/-- **Talagrand, Proposition 7.6.5 (existence, approximation (7.87), and Lipschitz bound (7.88)
for the operator `B`).**
For `0 < β ≤ 2` and any probability measure `ν` on `[0, ∞)` with finite 4th moment
`∫⁻ x, ‖x‖ₑ ^ 4 ∂ν ≤ C < ∞`, there exists a probability measure `Bν` on `[0, 1]` such that for
every `N` with `β N ≥ 1` and every `w : Fin N → [0, ∞)`,
```
Δ(Bν, L((1 + ∑_{k : Fin N} a_N(k) w(k))⁻¹))
  ≤ ENNReal.ofReal ((18 / (β^2 N) + 32 / (β^4 N^2)) * (N⁻¹ ∑ w^2))
    + ENNReal.ofReal (32 / β^2) * Δ(ν, empiricalMeasure w).
```
Moreover, if `ν'` is another probability measure on `[0, ∞)` with finite 4th moment and `Bν'`
satisfies the same property for `ν'`, then (7.88) holds:
```
Δ(Bν, Bν') ≤ ENNReal.ofReal (128 / β^2) * Δ(ν, ν').
```
Note: we state the exact dependence on `β`, `N`, and `N⁻¹ ∑ w^2` (finding F7: the book leaves
the dependence of `K` in (7.87) unspecified). -/
theorem exists_assignment_operatorB {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    (∀ {ν : Measure ℝ} [IsProbabilityMeasure ν]
      (_hν_supp : ν (Ici (0 : ℝ)) = 1) {C : ℝ≥0∞} (_hC : C ≠ ⊤)
      (_hν_mom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C),
      ∃ (Bν : Measure ℝ), IsProbabilityMeasure Bν ∧ Bν (Icc (0 : ℝ) 1) = 1 ∧
        ∀ {N : ℕ} (_hN : 1 ≤ β * N) {w : Fin N → ℝ} (_hw0 : 0 ≤ w),
          let Q := Measure.pi fun _ : Fin N => weightLaw[β * N]
          transportCost (fun x y : ℝ => edist x y ^ 2) Bν
              (Q.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹) ≤
            ENNReal.ofReal ((18 / (β ^ 2 * N) + 32 / (β ^ 4 * N ^ 2)) *
              ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) +
            ENNReal.ofReal (32 / β ^ 2) *
              transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure w)) ∧
    (∀ {ν ν' Bν Bν' : Measure ℝ}
      [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
      [IsProbabilityMeasure Bν] [IsProbabilityMeasure Bν'],
      ν (Ici (0 : ℝ)) = 1 → (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C) →
      (∀ {N : ℕ}, 1 ≤ β * N → ∀ {w : Fin N → ℝ}, 0 ≤ w →
        transportCost (fun x y : ℝ => edist x y ^ 2) Bν
            ((Measure.pi fun _ : Fin N => weightLaw[β * N]).map
              fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹) ≤
          ENNReal.ofReal ((18 / (β ^ 2 * N) + 32 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) +
          ENNReal.ofReal (32 / β ^ 2) *
            transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure w)) →
      (∀ {N : ℕ}, 1 ≤ β * N → ∀ {w : Fin N → ℝ}, 0 ≤ w →
        transportCost (fun x y : ℝ => edist x y ^ 2) Bν'
            ((Measure.pi fun _ : Fin N => weightLaw[β * N]).map
              fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹) ≤
          ENNReal.ofReal ((18 / (β ^ 2 * N) + 32 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) +
          ENNReal.ofReal (32 / β ^ 2) *
            transportCost (fun x y : ℝ => edist x y ^ 2) ν' (empiricalMeasure w)) →
      transportCost (fun x y : ℝ => edist x y ^ 2) Bν Bν' ≤
        ENNReal.ofReal (128 / β ^ 2) *
          transportCost (fun x y : ℝ => edist x y ^ 2) ν ν') := by
  -- Helper: from `Δ(emp(w k), ν) → 0` and `∫ x^4 dν ≤ C < ∞`, we get a uniform bound on
  -- `(n_k)⁻¹ ∑ (w k)^2`! Indeed `√(E X^2) ≤ √(E Y^2) + √Δ`, or simply `E X^2 ≤ 2 E Y^2 + 2 Δ`!
  have hsecond_moment_le : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ}
      (w : Fin (n + 1) → ℝ) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hν4 : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C),
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), w i ^ 2) ≤
        2 * transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) ν +
          2 * (C ^ (2⁻¹ : ℝ)) := by
    intro ν hνp n w C hC hν4
    -- `E_emp[x^2] = Δ(emp, δ_0) ≤ 2 (Δ(emp, ν) + Δ(ν, δ_0))`!
    have hδ0_emp : ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), w i ^ 2) =
        transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) (Measure.dirac 0) := by
      have hdirac : Measure.dirac (0 : ℝ) = empiricalMeasure (fun _ : Fin (n + 1) => (0 : ℝ)) := by
        ext s hs
        rw [empiricalMeasure_apply _ hs, Measure.dirac_apply' _ hs, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
            (ENNReal.natCast_ne_top _), one_mul]
      rw [hdirac, transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2),
        Fintype.card_fin]
      have hconst : ∀ σ : Equiv.Perm (Fin (n + 1)),
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), edist (w i) 0 ^ 2 =
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), w i ^ 2) := fun _ => by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        congr 1; refine sum_congr rfl fun i _ => ?_
        rw [edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact ((iInf_congr hconst).trans ciInf_const).symm
    have hδ0_ν : transportCost (fun x y : ℝ => edist x y ^ 2) ν (Measure.dirac 0) ≤
        C ^ (2⁻¹ : ℝ) := by
      refine (transportCost_le_lintegral (P := ν) (X := id) (Y := fun _ => 0)
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
        ⟨measurable_const.aemeasurable, by simp⟩
        (measurable_edist.pow_const 2)).trans ?_
      have hsq : (∫⁻ x, edist x 0 ^ 2 ∂ν) ^ 2 ≤ C := by
        refine (pow_lintegral_le_lintegral_pow (f := fun x => edist x 0 ^ 2)
          ((measurable_edist.comp (measurable_id.prodMk measurable_const)).pow_const 2).aemeasurable
          two_ne_zero).trans ?_
        refine (lintegral_mono fun x => ?_).trans hν4
        rw [edist_zero_right, ← pow_mul, ← ENNReal.rpow_natCast]
        norm_num
      have h1 := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at h1
    rw [hδ0_emp]
    exact (transportCost_edist_sq_le_two_mul_add _ ν _).trans (by rw [mul_add]; gcongr)
  -- Helper: given `ν` on `[0, ∞)` with `∫ x^4 dν ≤ C < ∞`, build `(N_s, w_s)` with
  -- `N_s k → ∞`, `β N_s k ≥ 1`, `w_s k ≥ 0`, `Δ(emp(w_s k), ν) → 0`, and
  -- `(9/(β^2 N_s k) + 16/(β^4 (N_s k)^2)) * ((N_s k)⁻¹ ∑ (w_s k)^2) → 0`.
  have hseq_approx : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      ν (Ici (0 : ℝ)) = 1 → ∀ {C : ℝ≥0∞}, C ≠ ⊤ → ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C →
      ∃ (N_s : ℕ → ℕ) (w_s : ∀ k, Fin (N_s k) → ℝ),
        (∀ k, 1 ≤ β * N_s k) ∧
        (∀ k i, 0 ≤ w_s k i) ∧
        Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure (w_s k)) ν) atTop (𝓝 0) ∧
        Tendsto (fun k => (9 / (β ^ 2 * N_s k) + 16 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
          ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) atTop (𝓝 0) := by
    intro ν hνp hνs C hC hν4
    obtain ⟨w, hw0, hw_Δ⟩ := exists_empirical_approx_Ici_of_moment hνs hC hν4
    let N₀ : ℕ := Nat.ceil (1 / β)
    let N_s : ℕ → ℕ := fun k => (k + N₀) + 1
    let w_s : ∀ k, Fin (N_s k) → ℝ := fun k => w (k + N₀)
    have hNs_β : ∀ k, 1 ≤ β * N_s k := fun k => by
      have h1 : (1 / β : ℝ) ≤ N_s k :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (by dsimp only [N_s, N₀]; omega))
      have := mul_le_mul_of_nonneg_left h1 hβ0.le
      rwa [mul_one_div_cancel hβ0.ne'] at this
    have hΔ_lim : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (w_s k)) ν) atTop (𝓝 0) :=
      hw_Δ.comp (tendsto_add_atTop_nat N₀)
    -- Bound `(N_s k)⁻¹ ∑ (w_s k)^2 ≤ M_bound` eventually (using `hsecond_moment_le`)
    have hM_ev : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop,
        (N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2 ≤ M := by
      let M : ℝ := 2 + 2 * (C ^ (2⁻¹ : ℝ)).toReal
      refine ⟨M, by positivity, ?_⟩
      filter_upwards [(ENNReal.tendsto_nhds_zero.1 hΔ_lim) 1 one_pos] with k hk
      have h2 := hsecond_moment_le (w (k + N₀)) hC hν4
      have hle : ENNReal.ofReal ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2) ≤
          ENNReal.ofReal M := by
        refine h2.trans ?_
        have hC2_fin : C ^ (2⁻¹ : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
        have hM_eq : ENNReal.ofReal M = 2 * 1 + 2 * C ^ (2⁻¹ : ℝ) := by
          simp only [M]
          rw [ENNReal.ofReal_add zero_le_two (by positivity), ENNReal.ofReal_ofNat, mul_one,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hC2_fin]
        rw [hM_eq]
        gcongr
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
    obtain ⟨M, hM0, hM_ev⟩ := hM_ev
    have hcoef_lim : Tendsto (fun k => 9 / (β ^ 2 * N_s k) + 16 / (β ^ 4 * (N_s k : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have hNs_top : Tendsto (fun k => (N_s k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat N₀))
      have h1 : Tendsto (fun k => 9 / (β ^ 2 * N_s k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hNs_top.const_mul_atTop (sq_pos_of_pos hβ0))
      have h2 : Tendsto (fun k => 16 / (β ^ 4 * (N_s k : ℝ) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop two_ne_zero |>.comp hNs_top).const_mul_atTop
            (by positivity : 0 < β ^ 4))
      simpa using h1.add h2
    have hprod_lim : Tendsto (fun k => (9 / (β ^ 2 * N_s k) + 16 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
        ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))) ?_
        (by simpa using hcoef_lim.mul_const M)
      filter_upwards [hM_ev] with k hk
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    exact ⟨N_s, w_s, hNs_β, fun k i => hw0 _ i, hΔ_lim, hprod_lim⟩
  constructor
  · -- Existence + (7.87)
    intro ν hνp hνs C hC hν4
    obtain ⟨N_s, w_s, hNs_β, hw_nn, hw_Δ, hw_err⟩ := hseq_approx hνs hC hν4
    let θ : ℕ → Measure ℝ := fun k =>
      (Measure.pi fun _ : Fin (N_s k) => weightLaw[β * N_s k]).map
        fun a => (1 + ∑ i : Fin (N_s k), a i * w_s k i)⁻¹
    have hθ_props : ∀ k, IsProbabilityMeasure (θ k) ∧ (θ k) (Icc (0 : ℝ) 1) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(θ k) ≤ 1 := fun k => by
      have : IsProbabilityMeasure weightLaw[β * N_s k] :=
        isProbabilityMeasure_map_exp_neg_mul (β * N_s k)
      have hfm : Measurable fun a : Fin (N_s k) → ℝ =>
          (1 + ∑ i : Fin (N_s k), a i * w_s k i)⁻¹ := by fun_prop
      have hprob : IsProbabilityMeasure (θ k) := ⟨by
        rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have h01 : ∀ᵐ t ∂weightLaw[β * N_s k], t ∈ Icc (0 : ℝ) 1 :=
        (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht =>
          ⟨(exp_pos _).le.trans ht.1, ht.2⟩
      have hsupp : (θ k) (Icc (0 : ℝ) 1) = 1 := by
        rw [Measure.map_apply hfm measurableSet_Icc,
          ← measure_univ (μ := Measure.pi fun _ : Fin (N_s k) => weightLaw[β * N_s k])]
        refine measure_congr ((ae_forall_mem_Icc_pi (ι := Fin (N_s k)) h01).mono fun a ha => ?_)
        simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_univ, iff_true]
        have hs : 0 ≤ ∑ i : Fin (N_s k), a i * w_s k i :=
          sum_nonneg fun i _ => mul_nonneg (ha i).1 (hw_nn k i)
        exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
      have hmom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(θ k) ≤ 1 := by
        have hae : ∀ᵐ x ∂(θ k), x ∈ Icc (0 : ℝ) 1 :=
          ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hsupp)
        calc ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(θ k) ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(θ k) :=
              lintegral_mono_ae (hae.mono fun x hx => by
                rw [Real.enorm_eq_ofReal hx.1]
                exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.2 hx.2) (by norm_num)).trans
                  (by simp))
          _ = 1 := by simp
      exact ⟨hprob, hsupp, hmom⟩
    have : ∀ k, IsProbabilityMeasure (θ k) := fun k => (hθ_props k).1
    obtain ⟨φ, Bν, hφ, hBν_prob, -, hBν_closed, hBν_lim⟩ :=
      exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.one_ne_top
        θ (fun k => (hθ_props k).2.2)
    refine ⟨Bν, hBν_prob, hBν_closed (Icc 0 1) isClosed_Icc fun k => (hθ_props k).2.1, ?_⟩
    intro N hN w hw0 Q
    let target := Q.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹
    let c : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal ((9 / (β ^ 2 * N_s (φ k)) + 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2)) *
            ((N_s (φ k) : ℝ)⁻¹ * ∑ i : Fin (N_s (φ k)), w_s (φ k) i ^ 2) +
          (9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2)) +
      ENNReal.ofReal (8 / β ^ 2) *
        (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure (w_s (φ k))) ν +
          transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure w)))
    let C_lim : ℝ≥0∞ :=
      ENNReal.ofReal ((9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2)) +
      ENNReal.ofReal (8 / β ^ 2) *
        (2 * transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure w))
    have hc_lim : Tendsto c atTop (𝓝 C_lim) := by
      have hreal : Tendsto (fun k =>
          (9 / (β ^ 2 * N_s (φ k)) + 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2)) *
            ((N_s (φ k) : ℝ)⁻¹ * ∑ i : Fin (N_s (φ k)), w_s (φ k) i ^ 2) +
          (9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2))
          atTop (𝓝 ((9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2))) := by
        simpa only [Function.comp_apply, zero_add] using
          (hw_err.comp hφ.tendsto_atTop).add (tendsto_const_nhds (x :=
            (9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2)))
      have hΔ1 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
        ((hw_Δ.comp hφ.tendsto_atTop).add
          (tendsto_const_nhds (x := transportCost (fun x y : ℝ => edist x y ^ 2) ν
            (empiricalMeasure w))))
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      have hΔ2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (8 / β ^ 2)) hΔ1
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [Function.comp_apply, zero_add] using (ENNReal.tendsto_ofReal hreal).add hΔ2
    have hle_c : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ (φ k)) target ≤ c k :=
      fun k => by
      have h1 := transportCost_edist_sq_inv_one_add_scaling_le hβ0 hβ2 (hNs_β (φ k)) hN
        (hw_nn (φ k)) hw0
      refine h1.trans ?_
      dsimp only [c]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
      · have hw_nn_sq : 0 ≤ (N_s (φ k) : ℝ)⁻¹ * ∑ i : Fin (N_s (φ k)), w_s (φ k) i ^ 2 :=
          mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
        have hcoef : 9 / (2 * β ^ 2 * N_s (φ k)) + 8 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2) ≤
            9 / (β ^ 2 * N_s (φ k)) + 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2) := by
          have ha : 9 / (2 * β ^ 2 * N_s (φ k)) ≤ 9 / (β ^ 2 * N_s (φ k)) := by
            have h1 : (0 : ℝ) < β ^ 2 * N_s (φ k) := by
              have : 0 < (N_s (φ k) : ℝ) := by
                by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h, hNs_β (φ k)]
              positivity
            rw [show 2 * β ^ 2 * N_s (φ k) = 2 * (β ^ 2 * N_s (φ k)) by ring]
            exact div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
          have hb : 8 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2) ≤ 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        have := mul_le_mul_of_nonneg_right hcoef hw_nn_sq
        linarith
      · gcongr
        exact transportCost_edist_sq_le_two_mul_add (empiricalMeasure (w_s (φ k))) ν
          (empiricalMeasure w)
    have hlim := transportCost_edist_sq_le_two_mul_of_tendsto hBν_lim hc_lim
      (Eventually.of_forall hle_c)
    refine hlim.trans (le_of_eq ?_)
    dsimp only [C_lim]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [mul_add, h2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    · congr 1; ring
    · rw [← mul_assoc, ← mul_assoc,
        mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (8 / β ^ 2)),
        mul_assoc (ENNReal.ofReal (8 / β ^ 2)), ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 / β ^ 2)]
      congr 2; ring
  · -- Lipschitz bound (7.88)
    intro ν ν' Bν Bν' hνp hν'p hBνp hBν'p hνs ⟨C, hC, hν4⟩ hBν hBν'
    obtain ⟨N_s, w_s, hNs_β, hw_nn, hw_Δ, hw_err⟩ := hseq_approx hνs hC hν4
    let θ : ℕ → Measure ℝ := fun k =>
      (Measure.pi fun _ : Fin (N_s k) => weightLaw[β * N_s k]).map
        fun a => (1 + ∑ i : Fin (N_s k), a i * w_s k i)⁻¹
    have : ∀ k, IsProbabilityMeasure (θ k) := fun k => by
      have : IsProbabilityMeasure weightLaw[β * N_s k] :=
        isProbabilityMeasure_map_exp_neg_mul (β * N_s k)
      exact ⟨by
        rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have h2err : Tendsto (fun k => (18 / (β ^ 2 * N_s k) + 32 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
        ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) atTop (𝓝 0) := by
      have h := hw_err.const_mul 2
      simpa only [mul_zero] using h.congr fun k => by ring
    have hθ_Bν : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Bν)
        atTop (𝓝 0) := by
      have hsymm : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Bν =
          transportCost (fun x y : ℝ => edist x y ^ 2) Bν (θ k) := fun k => by
        rw [transportCost_swap]; simp_rw [edist_comm]
      simp_rw [hsymm]
      have hΔ' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) ν
          (empiricalMeasure (w_s k))) atTop (𝓝 0) :=
        hw_Δ.congr fun k => by rw [transportCost_swap]; simp_rw [edist_comm]
      have hrhs : Tendsto (fun k =>
          ENNReal.ofReal ((18 / (β ^ 2 * N_s k) + 32 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
            ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) +
          ENNReal.ofReal (32 / β ^ 2) *
            transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure (w_s k)))
          atTop (𝓝 0) := by
        have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (32 / β ^ 2)) hΔ'
          (Or.inr ENNReal.ofReal_ne_top)
        simpa using (ENNReal.tendsto_ofReal h2err).add h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ => zero_le)
        fun k => hBν (hNs_β k) (hw_nn k)
    let c : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal ((18 / (β ^ 2 * N_s k) + 32 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
        ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) +
      ENNReal.ofReal (32 / β ^ 2) *
        (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) ν' ν +
          transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure (w_s k))))
    let C_lim : ℝ≥0∞ := ENNReal.ofReal (32 / β ^ 2) *
      (2 * transportCost (fun x y : ℝ => edist x y ^ 2) ν ν')
    have hc_lim : Tendsto c atTop (𝓝 C_lim) := by
      have hΔ' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) ν
          (empiricalMeasure (w_s k))) atTop (𝓝 0) :=
        hw_Δ.congr fun k => by rw [transportCost_swap]; simp_rw [edist_comm]
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) ν' ν =
          transportCost (fun x y : ℝ => edist x y ^ 2) ν ν' := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (32 / β ^ 2))
        (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
          ((tendsto_const_nhds (x := transportCost (fun x y : ℝ => edist x y ^ 2) ν' ν)).add hΔ')
          (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [c, C_lim, hsymm, add_zero, ENNReal.ofReal_zero, zero_add] using
        (ENNReal.tendsto_ofReal h2err).add h1
    have hle_c : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Bν' ≤ c k := fun k => by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Bν' =
          transportCost (fun x y : ℝ => edist x y ^ 2) Bν' (θ k) := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      rw [hsymm]
      refine (hBν' (hNs_β k) (hw_nn k)).trans ?_
      dsimp only [c]
      gcongr
      exact transportCost_edist_sq_le_two_mul_add ν' ν (empiricalMeasure (w_s k))
    have hlim := transportCost_edist_sq_le_two_mul_of_tendsto hθ_Bν hc_lim
      (Eventually.of_forall hle_c)
    refine hlim.trans (le_of_eq ?_)
    dsimp only [C_lim]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [h2, ← mul_assoc, ← mul_assoc,
      mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (32 / β ^ 2)),
      mul_assoc (ENNReal.ofReal (32 / β ^ 2)), ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 / β ^ 2)]
    congr 2; ring

end OperatorB

end SpinGlasses
