/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostCompleteness

/-!
# Fixed points of transport-cost contractions on measures concentrated on a compact set

A map on the probability measures concentrated on a compact set `K` of a standard Borel metric
space that contracts the transport cost of the distance (the Wasserstein-1 distance) has a unique
fixed point (`existsUnique_isFixedPt_of_transportCost_contraction`), the Banach fixed-point
theorem used for Talagrand's Theorem 6.3.1. It is the case of a compact set of the fixed-point
theorem for a closed complete set of finite diameter
(`existsUnique_isFixedPt_of_transportCost_contraction_of_isComplete`), proved from the
completeness of the transport cost by gluing couplings. This file also keeps the compactness
route: a Cauchy sequence of measures concentrated on `K` has a weakly convergent subsequence
(Prokhorov, `ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one`), and the transport cost
is lower semicontinuous under weak convergence (`transportCost_edist_le_of_tendsto`).

## Main declarations

* `MeasureTheory.transportCost_edist_le_of_tendsto`: lower semicontinuity along a weakly convergent
  sequence concentrated on a compact set.
* `MeasureTheory.transportCost_edist_comm`: symmetry of the transport cost of the distance.
* `MeasureTheory.le_mul_transportCost_of_forall_coupling`: bounding by `k` times the transport
  cost reduces to bounding by `k` times the cost of every coupling.
* `MeasureTheory.existsUnique_isFixedPt_of_transportCost_contraction`: the Banach fixed-point
  theorem on a compact set.
* `MeasureTheory.existsUnique_isFixedPt_of_transportCost_iterate`: the same conclusion when only
  the iterates shrink the cost, uniformly over all starting measures, and the map is Lipschitz.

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
    ⟨fun p : X × X => min (nnDist p.1 p.2) M, by fun_prop⟩ M fun a b => by
      rw [NNReal.dist_eq]
      simp only [ContinuousMap.coe_mk]
      rw [abs_le]
      push_cast
      have h0 : ∀ p : X × X, 0 ≤ min (dist p.1 p.2) (M : ℝ) :=
          fun p => le_min dist_nonneg M.val_nonneg
      have h1 : ∀ p : X × X, min (dist p.1 p.2) (M : ℝ) ≤ M := fun p => min_le_right _ _
      constructor <;> linarith [h0 a, h0 b, h1 a, h1 b]


omit [BorelSpace X] [SecondCountableTopology X] in
private theorem exists_coupling_of_transportCost_le {μ ν : Measure X} {c : ℝ≥0∞}
    (h : transportCost (fun x y => edist x y) μ ν ≤ c) {ε : ℝ≥0} (hε : 0 < ε) (hc : c ≠ ∞) :
    ∃ π : Measure (X × X), π.fst = μ ∧ π.snd = ν ∧ ∫⁻ p, edist p.1 p.2 ∂π ≤ c + ε := by
  have hlt : transportCost (fun x y => edist x y) μ ν < c + ε :=
    h.trans_lt (ENNReal.lt_add_right hc (by simpa using hε.ne'))
  obtain ⟨π, h₁, h₂, hlt⟩ := exists_coupling_lt_of_transportCost_lt hlt
  exact ⟨π, h₁, h₂, hlt.le⟩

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
    · obtain ⟨M, hM⟩ := exists_nat_ge (nnDist a b)
      refine le_iSup_of_le M ?_
      simp only [truncDist, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      rw [min_eq_left (by simpa using hM), eDist_nnDist]
    · simp only [truncDist, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      rw [eDist_nnDist]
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
  rw [eDist_nnDist]
  exact_mod_cast min_le_left _ _


section Symmetry

variable {α : Type*} [MeasurableSpace α] [PseudoEMetricSpace α]

/-- The transport cost of the distance is symmetric. -/
theorem transportCost_edist_comm (μ ν : Measure α) :
    transportCost (fun x y => edist x y) μ ν = transportCost (fun x y => edist x y) ν μ := by
  rw [← transportCost_swap (fun x y : α => edist x y) ν μ]
  simp only [edist_comm]

end Symmetry

section Banach

variable [StandardBorelSpace X]

/-- **Banach fixed-point theorem for the transport distance on measures concentrated on a compact
set.** Let `T` map probability measures concentrated on a compact `K` to such measures, and
contract the transport cost of the distance by a ratio `q < 1`. Then `T` has exactly one fixed
point among the probability measures concentrated on `K`. This is the case of a compact set of
`existsUnique_isFixedPt_of_transportCost_contraction_of_isComplete`: a compact set is closed,
complete and of finite diameter. -/
theorem existsUnique_isFixedPt_of_transportCost_contraction {K : Set X} (hK : IsCompact K)
    (hKne : K.Nonempty) {T : Measure X → Measure X} {q : ℝ≥0} (hq : q < 1)
    (hT : ∀ μ, IsProbabilityMeasure μ → μ K = 1 → IsProbabilityMeasure (T μ) ∧ T μ K = 1)
    (hcontr : ∀ μ ν, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ K = 1 → ν K = 1 →
      transportCost (fun x y => edist x y) (T μ) (T ν) ≤
        q * transportCost (fun x y => edist x y) μ ν) :
    ∃! μ : Measure X, (IsProbabilityMeasure μ ∧ μ K = 1) ∧ T μ = μ :=
  existsUnique_isFixedPt_of_transportCost_contraction_of_isComplete hK.isClosed hK.isComplete hKne
    (Metric.isBounded_iff_ediam_ne_top.1 hK.isBounded) hq hT hcontr

end Banach

/-- **Fixed points from uniformly shrinking iterates.** Let `T` map the probability measures on a
compact `K` to themselves, be Lipschitz for the transport cost of the distance, and satisfy
`W (T^[n] μ) (T^[n] ν) ≤ ε n → 0` for all `μ`, `ν` on `K`. Then `T` has exactly one fixed point on
`K`. No single iterate need be a contraction. -/
theorem existsUnique_isFixedPt_of_transportCost_iterate [StandardBorelSpace X] {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) {T : Measure X → Measure X} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (hT : ∀ μ, IsProbabilityMeasure μ → μ K = 1 → IsProbabilityMeasure (T μ) ∧ T μ K = 1)
    (hlip : ∀ μ ν, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ K = 1 → ν K = 1 →
      transportCost (fun x y => edist x y) (T μ) (T ν) ≤
        C * transportCost (fun x y => edist x y) μ ν)
    (hiter : ∀ n μ ν, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ K = 1 → ν K = 1 →
      transportCost (fun x y => edist x y) (T^[n] μ) (T^[n] ν) ≤ ε n) :
    ∃! μ : Measure X, (IsProbabilityMeasure μ ∧ μ K = 1) ∧ T μ = μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hinv : ∀ n μ, IsProbabilityMeasure μ → μ K = 1 →
      IsProbabilityMeasure (T^[n] μ) ∧ T^[n] μ K = 1 := fun n μ h1 h2 => by
    induction n with
    | zero => exact ⟨h1, h2⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact hT _ ih.1 ih.2
  obtain ⟨x₀, hx₀⟩ := hKne
  have : Nonempty X := ⟨x₀⟩
  set δ := Measure.dirac x₀ with hδ
  have hδK : δ K = 1 := Measure.dirac_apply_of_mem hx₀
  have h := fun n => hinv n δ inferInstance hδK
  set P : ℕ → ProbabilityMeasure X := fun n => ⟨T^[n] δ, (h n).1⟩ with hP
  obtain ⟨φ, μ, hφ, hμK, hlim⟩ :=
    ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hK P fun n => (h n).2
  -- the limit of the subsequence is close to every iterate
  have hclose : ∀ m, transportCost (fun x y => edist x y) (T^[m] δ) μ ≤ ε m := fun m => by
    have := (h m).1
    refine transportCost_edist_le_of_tendsto hK _ (h m).2 (P ∘ φ) μ (fun n => (h _).2) hlim ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : m ≤ φ n := hn.trans hφ.le_apply
    have h' := h (φ n - m)
    change transportCost _ (T^[m] δ) (T^[φ n] δ) ≤ _
    rw [show T^[φ n] δ = T^[m] (T^[φ n - m] δ) by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn]]
    exact hiter m _ _ inferInstance h'.1 hδK h'.2
  have hfix : T μ = μ := by
    obtain ⟨hTμ, hTμK⟩ := hT μ inferInstance hμK
    refine eq_of_transportCost_edist_eq_zero (le_antisymm ?_ zero_le)
    have hbound : ∀ m, transportCost (fun x y => edist x y) (T μ) (μ : Measure X) ≤
        C * ε m + ε (m + 1) := fun m => by
      have := (h (m + 1)).1
      have := (h m).1
      refine (transportCost_edist_triangle _ (T^[m + 1] δ) _).trans
        (add_le_add ?_ (hclose (m + 1)))
      rw [Function.iterate_succ_apply']
      refine (hlip _ _ inferInstance (h m).1 hμK (h m).2).trans (mul_le_mul_right ?_ _)
      rw [transportCost_edist_comm]
      exact hclose m
    refine ge_of_tendsto' (f := fun m => C * ε m + ε (m + 1)) (x := atTop) ?_ hbound
    simpa using (ENNReal.Tendsto.const_mul hε (Or.inr hC)).add (hε.comp (tendsto_add_atTop_nat 1))
  refine ⟨μ, ⟨⟨inferInstance, hμK⟩, hfix⟩, fun ν ⟨⟨hν, hνK⟩, hνfix⟩ => ?_⟩
  have hν' : ∀ n, T^[n] ν = ν := fun n => Function.iterate_fixed hνfix n
  have hμ' : ∀ n, T^[n] (μ : Measure X) = μ := fun n => Function.iterate_fixed hfix n
  refine eq_of_transportCost_edist_eq_zero (le_antisymm ?_ zero_le)
  refine ge_of_tendsto' (x := atTop) hε fun n => ?_
  simpa only [hν', hμ'] using hiter n ν μ hν inferInstance hνK hμK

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
