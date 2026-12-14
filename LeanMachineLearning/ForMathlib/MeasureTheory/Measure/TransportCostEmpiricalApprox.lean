/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalLLN
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentCompact
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmbedding
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic

/-!
# Deterministic empirical approximations in the quadratic transport cost

A probability measure on `ℝ` is the `Δ`-limit of empirical measures of deterministic tuples, where
`Δ` is the quadratic transport cost `transportCost (fun x y => edist x y ^ 2)`:

* `tendsto_lintegral_transportCost_edist_sq_empiricalMeasure_Icc`: for `μ` carried by `[0, 1]`,
  the expected cost between `μ` and the empirical measure of an i.i.d. sample tends to `0`;
* `exists_empirical_approx_Icc`: for `μ` carried by `[0, 1]`, tuples in `[0, 1]` whose empirical
  measures converge to `μ` and whose means converge to the mean of `μ`;
* `exists_empirical_approx_Ici_of_moment`: for `ν` carried by `[0, ∞)` with a finite second moment,
  nonnegative tuples whose empirical measures converge to `ν` (truncation and a diagonal argument).

Talagrand's Propositions 7.6.2 and 7.6.5 (*Mean Field Models for Spin Glasses*, Vol. I) use these
to define the operators `A` and `B` as `Δ`-limits.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- **Empirical law of large numbers on `[0, 1]` inside `ℝ`:** for any probability measure `μ`
on `ℝ` supported on `Icc 0 1`, `∫⁻ x, Δ(empiricalMeasure x, μ) ∂μ^(n+1) → 0` as `n → ∞`,
uniformly in `μ`. -/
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

/-- **Deterministic empirical approximation on `[0, 1]`.** For any probability measure `μ` on
`[0, 1]`, there exists a sequence of deterministic tuples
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

/-- **Empirical approximation for a probability measure `ν` on `[0, ∞)` with finite 2nd moment.**
Using truncation at level `b`, dominated convergence, the empirical LLN on `[0, b]`, and a diagonal
sequence, there exists a sequence of deterministic tuples `w n : Fin (n + 1) → [0, ∞)` with
`Δ(empiricalMeasure (w n), ν) → 0`. -/
theorem exists_empirical_approx_Ici_of_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Ici (0 : ℝ)) = 1) (hν_mom : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤) :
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
    -- By dominated convergence, `∫⁻ x, edist x (min x (n + 1)) ^ 2 ∂ν → 0` as `n → ∞`.
    have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Ici).2 hν_supp)
    have htrunc_tendsto : Tendsto (fun n : ℕ =>
        ∫⁻ x, edist x (min x ((n + 1 : ℕ) : ℝ)) ^ 2 ∂ν) atTop (𝓝 0) := by
      have hzero : (0 : ℝ≥0∞) = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂ν := by simp
      rw [hzero]
      refine tendsto_lintegral_of_dominated_convergence (fun x => ‖x‖ₑ ^ (2 : ℝ))
        (fun n => (measurable_edist.comp
          (measurable_id.prodMk (measurable_id.min measurable_const))).pow_const 2)
        (fun n => hν_ae.mono fun x hx => ?_) hν_mom (hν_ae.mono fun x _ => ?_)
      · dsimp only
        rw [edist_dist, Real.dist_eq, Real.enorm_eq_ofReal hx,
          ENNReal.ofReal_rpow_of_nonneg hx (by norm_num),
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs]
        rcases le_or_gt x ((n + 1 : ℕ) : ℝ) with h | h
        · rw [min_eq_left h, sub_self, sq, mul_zero]; positivity
        · rw [min_eq_right h.le]
          exact pow_le_pow_left₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]) 2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil x)] with n hn
        have hxle : x ≤ ((n + 1 : ℕ) : ℝ) :=
          (Nat.le_ceil x).trans (Nat.cast_le.2 (by omega))
        rw [min_eq_left hxle, edist_self, zero_pow two_ne_zero]
    obtain ⟨n₀, hn₀⟩ := ((ENNReal.tendsto_nhds_zero.1 htrunc_tendsto) δ hδ0).exists
    set b : ℝ := ((n₀ + 1 : ℕ) : ℝ)
    have hb : 0 < b := Nat.cast_pos.2 (Nat.succ_pos n₀)
    have htrunc_le : transportCost (fun x y : ℝ => edist x y ^ 2)
        (ν.map fun x => min x b) ν ≤ δ := by
      rw [transportCost_edist_sq_comm]
      have hm : Measurable fun x : ℝ => min x b := measurable_id.min measurable_const
      refine (transportCost_le_lintegral (P := ν) (X := id) (Y := (min · b))
        ⟨measurable_id.aemeasurable, Measure.map_id⟩ ⟨hm.aemeasurable, rfl⟩
        (measurable_edist.pow_const 2)).trans hn₀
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

end MeasureTheory
