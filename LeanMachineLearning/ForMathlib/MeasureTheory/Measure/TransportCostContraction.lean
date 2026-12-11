/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit

/-!
# Fixed points of transport-cost contractions on measures concentrated on a compact set

For a compact set `K` of a standard Borel metric space, the probability measures concentrated on
`K` are complete for the transport cost of the distance (the Wasserstein-1 distance): a Cauchy
sequence has a weakly convergent subsequence (Prokhorov,
`ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one`), and the transport cost is lower
semicontinuous under weak convergence (`transportCost_edist_le_of_tendsto`). Hence a map on such
measures that contracts the transport cost has a unique fixed point
(`existsUnique_isFixedPt_of_transportCost_contraction`), the Banach fixed-point theorem used for
Talagrand's Theorem 6.3.1.

## Main declarations

* `MeasureTheory.transportCost_edist_le_ediam`: two probability measures concentrated on `K` are
  at transport cost at most the diameter of `K`.
* `MeasureTheory.transportCost_edist_le_of_tendsto`: lower semicontinuity along a weakly convergent
  sequence concentrated on a compact set.
* `MeasureTheory.le_mul_transportCost_of_forall_coupling`: bounding by `k` times the transport
  cost reduces to bounding by `k` times the cost of every coupling.
* `MeasureTheory.existsUnique_isFixedPt_of_transportCost_contraction`: the Banach fixed-point
  theorem.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 6.3.1.
* [C. Villani, *Optimal Transport, Old and New*, 2009], Theorem 6.18 (completeness of the
  Wasserstein spaces).
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The truncated distance as a bounded continuous function. -/
private noncomputable def truncDist (M : ℝ≥0) : (X × X) →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p : X × X => min (nndist p.1 p.2) M, by fun_prop⟩ M fun a b => by
      rw [NNReal.dist_eq]
      simp only [ContinuousMap.coe_mk]
      rw [abs_le]
      push_cast
      have h0 : ∀ p : X × X, 0 ≤ min (dist p.1 p.2) (M : ℝ) := fun p => le_min dist_nonneg M.2
      have h1 : ∀ p : X × X, min (dist p.1 p.2) (M : ℝ) ≤ M := fun p => min_le_right _ _
      constructor <;> linarith [h0 a, h0 b, h1 a, h1 b]


omit [BorelSpace X] [SecondCountableTopology X] in
private theorem exists_coupling_of_transportCost_le {μ ν : Measure X} {c : ℝ≥0∞}
    (h : transportCost (fun x y => edist x y) μ ν ≤ c) {ε : ℝ≥0} (hε : 0 < ε) (hc : c ≠ ∞) :
    ∃ π : Measure (X × X), π.fst = μ ∧ π.snd = ν ∧ ∫⁻ p, edist p.1 p.2 ∂π ≤ c + ε := by
  have hlt : transportCost (fun x y => edist x y) μ ν < c + ε :=
    h.trans_lt (ENNReal.lt_add_right hc (by simpa using hε.ne'))
  simp only [transportCost, iInf_lt_iff] at hlt
  obtain ⟨π, hπ, hlt⟩ := hlt
  exact ⟨π, hπ.1, hπ.2, hlt.le⟩

/-- **Lower semicontinuity of the transport cost.** Let `μ` and the probability measures `ν n` be
concentrated on a compact set `K`, and let `ν n → ν₀` weakly. If the transport cost of the distance
between `μ` and `ν n` is eventually at most `c`, then so is the cost between `μ` and `ν₀`. A
coupling of `μ` and `ν n` is a probability measure on the compact `K × K`; a weak limit of such
couplings is a coupling of `μ` and `ν₀`, and the truncated distances `min (d, M)` are bounded
continuous test functions that increase to `d`. -/
theorem transportCost_edist_le_of_tendsto {K : Set X} (hK : IsCompact K)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : μ K = 1)
    (ν : ℕ → ProbabilityMeasure X) (ν₀ : ProbabilityMeasure X)
    (hν : ∀ n, (ν n : Measure X) K = 1) (hlim : Tendsto ν atTop (𝓝 ν₀)) {c : ℝ≥0∞}
    (hc : ∀ᶠ n in atTop, transportCost (fun x y => edist x y) μ (ν n) ≤ c) :
    transportCost (fun x y => edist x y) μ ν₀ ≤ c := by
  by_cases hct : c = ∞
  · simp [hct]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  choose π hπ₁ hπ₂ hπc using fun n : ℕ =>
    exists_coupling_of_transportCost_le (hN (n + N) (Nat.le_add_left _ _)) hε hct
  have hprob : ∀ n, IsProbabilityMeasure (π n) := fun n =>
    ⟨by rw [← Measure.fst_univ, hπ₁ n]; exact measure_univ⟩
  let P : ℕ → ProbabilityMeasure (X × X) := fun n => ⟨π n, hprob n⟩
  have hK2 : IsCompact (K ×ˢ K) := hK.prod hK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hPK : ∀ n, (P n : Measure (X × X)) (K ×ˢ K) = 1 := fun n => by
    have h1 : π n (Prod.fst ⁻¹' Kᶜ) = 0 := by
      rw [← Measure.fst_apply hKm.compl, hπ₁ n]; exact (prob_compl_eq_zero_iff hKm).2 hμ
    have h2 : π n (Prod.snd ⁻¹' Kᶜ) = 0 := by
      rw [← Measure.snd_apply hKm.compl, hπ₂ n]
      exact (prob_compl_eq_zero_iff hKm).2 (hν _)
    refine (prob_compl_eq_zero_iff (hKm.prod hKm)).1 (measure_mono_null ?_
      (measure_union_null h1 h2))
    intro p hp
    simp only [mem_compl_iff, mem_prod, not_and_or] at hp
    simp only [mem_union, mem_preimage, mem_compl_iff]
    exact hp
  obtain ⟨φ, P₀, hφ, hP₀K, hP₀⟩ :=
    ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hK2 P hPK
  have hν' : Tendsto (fun n => ν (n + N)) atTop (𝓝 ν₀) :=
    hlim.comp (tendsto_add_atTop_nat N)
  -- the limit coupling has the right marginals
  have hfst : (P₀ : Measure (X × X)).fst = μ := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (P ∘ φ) P₀ hP₀
      continuous_fst
    have e : ∀ n, ((P ∘ φ) n).map Prod.fst =
        (⟨μ, inferInstance⟩ : ProbabilityMeasure X) := fun n =>
      ProbabilityMeasure.toMeasure_injective (by
        rw [ProbabilityMeasure.toMeasure_map]; exact hπ₁ (φ n))
    simp only [e] at h
    exact (congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h tendsto_const_nhds))
  have hsnd : (P₀ : Measure (X × X)).snd = ν₀ := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (P ∘ φ) P₀ hP₀
      continuous_snd
    have e : ∀ n, ((P ∘ φ) n).map Prod.snd = ν (φ n + N) := fun n =>
      ProbabilityMeasure.toMeasure_injective (by
        rw [ProbabilityMeasure.toMeasure_map]; exact hπ₂ (φ n))
    simp only [e] at h
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique h (hν'.comp hφ.tendsto_atTop))
  refine (transportCost_le hfst hsnd).trans ?_
  have hsup : ∀ a b : X, edist a b = ⨆ M : ℕ, ((truncDist (X := X) M (a, b) : ℝ≥0) : ℝ≥0∞) := by
    intro a b
    refine le_antisymm ?_ (iSup_le fun M => ?_)
    · obtain ⟨M, hM⟩ := exists_nat_ge (nndist a b)
      refine le_iSup_of_le M ?_
      simp only [truncDist, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      rw [min_eq_left (by simpa using hM), edist_nndist]
    · simp only [truncDist, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      rw [edist_nndist]
      exact_mod_cast min_le_left _ _
  have hmeas : ∀ M : ℕ, Measurable fun p : X × X => ((truncDist (X := X) M p : ℝ≥0) : ℝ≥0∞) :=
    fun M => (ENNReal.continuous_coe.comp (truncDist (X := X) M).continuous).measurable
  have hmono : Monotone fun (M : ℕ) (p : X × X) => ((truncDist (X := X) M p : ℝ≥0) : ℝ≥0∞) :=
    fun M M' hMM' p => by
      simp only [truncDist, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact_mod_cast min_le_min_left _ (by exact_mod_cast hMM')
  have : ∫⁻ p, edist p.1 p.2 ∂(P₀ : Measure (X × X)) =
      ⨆ M : ℕ, ∫⁻ p, ((truncDist (X := X) M p : ℝ≥0) : ℝ≥0∞) ∂(P₀ : Measure (X × X)) := by
    rw [← lintegral_iSup hmeas hmono]
    exact lintegral_congr fun p => hsup p.1 p.2
  rw [this]
  refine iSup_le fun M => ?_
  have hM := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hP₀) (truncDist M)
  refine le_of_tendsto' hM fun n => ?_
  refine le_trans (lintegral_mono fun p => ?_) (hπc (φ n))
  simp only [truncDist, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
  rw [edist_nndist]
  exact_mod_cast min_le_left _ _


omit [BorelSpace X] in
/-- Two probability measures concentrated on a set `K` are at transport cost at most the diameter
of `K`: the product measure is a coupling. -/
theorem transportCost_edist_le_ediam {K : Set X} (hKm : MeasurableSet K)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ K = 1)
    (hν : ν K = 1) :
    transportCost (fun x y => edist x y) μ ν ≤ Metric.ediam K := by
  refine (transportCost_le (π := μ.prod ν) Measure.fst_prod Measure.snd_prod).trans ?_
  have hae : ∀ᵐ p ∂(μ.prod ν), p ∈ K ×ˢ K := by
    refine (prob_compl_eq_zero_iff (hKm.prod hKm)).2 ?_
    rw [Measure.prod_prod, hμ, hν, one_mul]
  calc ∫⁻ p, edist p.1 p.2 ∂(μ.prod ν) ≤ ∫⁻ _, Metric.ediam K ∂(μ.prod ν) :=
        lintegral_mono_ae (hae.mono fun p hp => Metric.edist_le_ediam_of_mem hp.1 hp.2)
    _ = Metric.ediam K := by simp


section Banach

variable [StandardBorelSpace X]

/-- **Banach fixed-point theorem for the transport distance on measures concentrated on a compact
set.** Let `T` map probability measures concentrated on a compact `K` to such measures, and
contract the transport cost of the distance by a ratio `q < 1`. Then `T` has exactly one fixed
point among the probability measures concentrated on `K`. The iterates of a Dirac mass are
Cauchy for the transport cost (the distance between any two such measures is at most the diameter
of `K`), the weak limit of a subsequence is a fixed point by lower semicontinuity, and uniqueness
follows from `eq_of_transportCost_edist_eq_zero`. -/
theorem existsUnique_isFixedPt_of_transportCost_contraction {K : Set X} (hK : IsCompact K)
    (hKne : K.Nonempty) {T : Measure X → Measure X} {q : ℝ≥0} (hq : q < 1)
    (hT : ∀ μ, IsProbabilityMeasure μ → μ K = 1 → IsProbabilityMeasure (T μ) ∧ T μ K = 1)
    (hcontr : ∀ μ ν, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ K = 1 → ν K = 1 →
      transportCost (fun x y => edist x y) (T μ) (T ν) ≤
        q * transportCost (fun x y => edist x y) μ ν) :
    ∃! μ : Measure X, (IsProbabilityMeasure μ ∧ μ K = 1) ∧ T μ = μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hdiam : Metric.ediam K ≠ ∞ := Metric.isBounded_iff_ediam_ne_top.1 hK.isBounded
  have : Nonempty X := ⟨hKne.some⟩
  set d : Measure X → Measure X → ℝ≥0∞ := transportCost (fun x y => edist x y) with hd
  have hdcomm : ∀ μ ν : Measure X, d μ ν = d ν μ := fun μ ν => by
    simp only [hd]
    rw [← transportCost_swap (fun x y : X => edist x y) ν μ]
    simp only [edist_comm]
  have hfin : ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ K = 1 →
      ν K = 1 → d μ ν ≠ ∞ := fun μ ν _ _ h1 h2 =>
    ((transportCost_edist_le_ediam hKm μ ν h1 h2).trans_lt hdiam.lt_top).ne
  -- a contraction ratio `q < 1` cannot hold with a positive finite distance
  have hlt : ∀ a : ℝ≥0∞, a ≠ ∞ → a ≤ q * a → a = 0 := fun a ha h => by
    lift a to ℝ≥0 using ha
    have h' : a ≤ q * a := by exact_mod_cast h
    by_contra hne
    have hpos : 0 < a := pos_iff_ne_zero.2 fun h0 => hne (by simp [h0])
    exact absurd h' (not_le.2 (mul_lt_of_lt_one_left hpos hq))
  have huniq : ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ K = 1 →
      ν K = 1 → T μ = μ → T ν = ν → μ = ν := by
    intro μ ν hμ hν h1 h2 hfμ hfν
    have h := hcontr μ ν hμ hν h1 h2
    rw [hfμ, hfν] at h
    exact eq_of_transportCost_edist_eq_zero (hlt _ (hfin μ ν hμ hν h1 h2) h)
  -- the Picard iterates from a Dirac mass
  let x₀ := hKne.some
  let m : ℕ → Measure X := fun n => T^[n] (Measure.dirac x₀)
  have hmT : ∀ n, m (n + 1) = T (m n) := fun n => Function.iterate_succ_apply' T n _
  have hm : ∀ n, IsProbabilityMeasure (m n) ∧ m n K = 1 := fun n => by
    induction n with
    | zero => exact ⟨(inferInstance : IsProbabilityMeasure (Measure.dirac x₀)),
        Measure.dirac_apply_of_mem hKne.some_mem⟩
    | succ n ih => rw [hmT]; exact hT _ ih.1 ih.2
  -- `d (m n) (m (n + k)) ≤ q ^ n * ediam K`
  have hcauchy : ∀ n k, d (m n) (m (n + k)) ≤ (q : ℝ≥0∞) ^ n * Metric.ediam K := fun n k => by
    induction n generalizing k with
    | zero =>
      have := (hm 0).1; have := (hm k).1
      simpa using transportCost_edist_le_ediam hKm (m 0) (m k) (hm 0).2 (hm k).2
    | succ n ih =>
      have := (hm (n + 1)).1; have := (hm (n + 1 + k)).1
      rw [show n + 1 + k = (n + k) + 1 by ring, hmT, hmT (n + k)]
      refine (hcontr _ _ (hm n).1 (hm (n + k)).1 (hm n).2 (hm (n + k)).2).trans ?_
      rw [pow_succ, mul_comm ((q : ℝ≥0∞) ^ n) q, mul_assoc]
      exact mul_le_mul' le_rfl (ih k)
  let P : ℕ → ProbabilityMeasure X := fun n => ⟨m n, (hm n).1⟩
  obtain ⟨φ, ρ, hφ, hρK, hlim⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hK P
    fun n => (hm n).2
  have hbound : ∀ n, d (m n) ρ ≤ (q : ℝ≥0∞) ^ n * Metric.ediam K := fun n => by
    have := (hm n).1
    refine transportCost_edist_le_of_tendsto hK (m n) (hm n).2 (P ∘ φ) ρ (fun l => (hm _).2) hlim
      (eventually_atTop.2 ⟨n, fun l hl => ?_⟩)
    have := hcauchy n (φ l - n)
    rwa [Nat.add_sub_cancel' (hl.trans (hφ.id_le l))] at this
  have hρp : IsProbabilityMeasure (ρ : Measure X) := inferInstance
  have hfix : T ρ = ρ := by
    obtain ⟨hTp, hTK⟩ := hT ρ hρp hρK
    have hle : ∀ n, d (T ρ) ρ ≤ ((q : ℝ≥0∞) ^ (n + 1) + (q : ℝ≥0∞) ^ (n + 1)) *
        Metric.ediam K := fun n => by
      have := (hm (n + 1)).1
      refine (transportCost_edist_triangle (T ρ) (m (n + 1)) ρ).trans ?_
      rw [add_mul]
      refine add_le_add ?_ (hbound (n + 1))
      rw [hmT]
      refine (hdcomm (T ρ) (T (m n))).le.trans ?_
      refine (hcontr _ _ (hm n).1 hρp (hm n).2 hρK).trans ?_
      rw [pow_succ, mul_comm ((q : ℝ≥0∞) ^ n) q, mul_assoc]
      exact mul_le_mul' le_rfl (hbound n)
    have hq' : (q : ℝ≥0∞) < 1 := by exact_mod_cast hq
    have ht : Tendsto (fun n : ℕ => ((q : ℝ≥0∞) ^ (n + 1) + (q : ℝ≥0∞) ^ (n + 1)) *
        Metric.ediam K) atTop (𝓝 ((0 + 0) * Metric.ediam K)) :=
      ENNReal.Tendsto.mul_const (((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq').comp
        (tendsto_add_atTop_nat 1)).add ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq').comp
        (tendsto_add_atTop_nat 1))) (Or.inr hdiam)
    have h0 : d (T ρ) ρ = 0 := le_antisymm (by simpa using ge_of_tendsto' ht hle) zero_le
    exact eq_of_transportCost_edist_eq_zero h0
  refine ⟨ρ, ⟨⟨hρp, hρK⟩, hfix⟩, ?_⟩
  rintro μ' ⟨⟨hp, hK'⟩, hf⟩
  exact huniq μ' ρ hp hρp hK' hρK hf hfix

end Banach

section Scaling

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- To bound a quantity `a` by `k` times the transport cost between two probability measures, it
suffices to bound it by `k ∫⁻ c dπ` for every coupling `π` (`k` finite). -/
theorem le_mul_transportCost_of_forall_coupling {c : α → β → ℝ≥0∞} {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a k : ℝ≥0∞} (hk : k ≠ ∞)
    (h : ∀ π : Measure (α × β), π.fst = μ → π.snd = ν → a ≤ k * ∫⁻ p, c p.1 p.2 ∂π) :
    a ≤ k * transportCost c μ ν := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using h (μ.prod ν) Measure.fst_prod Measure.snd_prod
  · rw [transportCost, ENNReal.mul_iInf_of_ne hk0 hk]
    refine le_iInf fun π => ?_
    rw [ENNReal.mul_iInf_of_ne hk0 hk]
    exact le_iInf fun hπ => h π hπ.1 hπ.2

end Scaling

end MeasureTheory
