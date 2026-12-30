/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostCompleteness
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
public import TauCeti.MeasureTheory.OptimalTransport.Compactness
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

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

open TauCeti

open Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem exists_coupling_of_transportCost_le {μ ν : Measure X} {c : ℝ≥0∞}
    (h : transportCost (fun z => edist z.1 z.2) μ ν ≤ c) {ε : ℝ≥0} (hε : 0 < ε) (hc : c ≠ ∞) :
    ∃ π : Measure (X × X), IsCoupling π μ ν ∧ ∫⁻ p, edist p.1 p.2 ∂π ≤ c + ε := by
  have hlt : transportCost (fun z => edist z.1 z.2) μ ν < c + ε :=
    h.trans_lt (ENNReal.lt_add_right hc (by simpa using hε.ne'))
  exact (transportCost_lt_iff.1 hlt).imp fun π h => ⟨h.1, h.2.le⟩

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
    (hc : ∀ᶠ n in atTop, transportCost (fun z => edist z.1 z.2) μ (ν n) ≤ c) :
    transportCost (fun z => edist z.1 z.2) μ ν₀ ≤ c := by
  by_cases hct : c = ∞
  · simp [hct]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  choose π hπ hπc using fun n : ℕ =>
    exists_coupling_of_transportCost_le (hN (n + N) (Nat.le_add_left _ _)) hε hct
  have : ∀ n, IsProbabilityMeasure (π n) := fun n => (hπ n).isProbabilityMeasure
  let P : ℕ → ProbabilityMeasure (X × X) := fun n => ⟨π n, inferInstance⟩
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hPK : ∀ n, (P n : Measure (X × X)) (K ×ˢ K) = 1 := fun n =>
    Measure.prod_set_eq_one_of_fst_snd hKm hKm ((hπ n).fst_eq ▸ hμ) ((hπ n).snd_eq ▸ hν _)
  obtain ⟨φ, P₀, hφ, -, hP₀⟩ :=
    ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one (hK.prod hK) P hPK
  -- the limit is a coupling, and the cost is lower semicontinuous
  have hcoup : IsCoupling (P₀ : Measure (X × X)) μ ν₀ :=
    isCoupling_of_tendsto (πs := P ∘ φ) (μs := fun _ => ⟨μ, inferInstance⟩)
      (νs := fun n => ν (φ n + N)) (μ := ⟨μ, inferInstance⟩)
      (Eventually.of_forall fun n => hπ (φ n)) hP₀ tendsto_const_nhds
      ((hlim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)
  refine (transportCost_le_lintegral hcoup _).trans
    ((le_liminf_lintegral_of_tendsto_probabilityMeasure continuous_edist.lowerSemicontinuous
      hP₀).trans ?_)
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hπc (φ n))

section Symmetry

variable {α : Type*} [MeasurableSpace α] [PseudoEMetricSpace α]

/-- The transport cost of the distance is symmetric. -/
theorem transportCost_edist_comm (μ ν : Measure α) :
    transportCost (fun z => edist z.1 z.2) μ ν = transportCost (fun z => edist z.1 z.2) ν μ :=
  transportCost_comm (fun x y => edist_comm x y) μ ν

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
      transportCost (fun z => edist z.1 z.2) (T μ) (T ν) ≤
        q * transportCost (fun z => edist z.1 z.2) μ ν) :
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
      transportCost (fun z => edist z.1 z.2) (T μ) (T ν) ≤
        C * transportCost (fun z => edist z.1 z.2) μ ν)
    (hiter : ∀ n μ ν, IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ K = 1 → ν K = 1 →
      transportCost (fun z => edist z.1 z.2) (T^[n] μ) (T^[n] ν) ≤ ε n) :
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
  have hclose : ∀ m, transportCost (fun z => edist z.1 z.2) (T^[m] δ) μ ≤ ε m := fun m => by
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
    have hbound : ∀ m, transportCost (fun z => edist z.1 z.2) (T μ) (μ : Measure X) ≤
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
theorem le_mul_transportCost_of_forall_coupling {c : α × β → ℝ≥0∞} {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a k : ℝ≥0∞} (hk : k ≠ ∞)
    (h : ∀ π : Measure (α × β), IsCoupling π μ ν → a ≤ k * ∫⁻ p, c p ∂π) :
    a ≤ k * transportCost c μ ν := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using h (μ.prod ν) (isCoupling_prod μ ν)
  · rw [← transportCost_const_mul hk0 hk]
    exact le_transportCost fun π hπ => (h π hπ).trans_eq (lintegral_const_mul' _ _ hk).symm

end Scaling

end MeasureTheory
