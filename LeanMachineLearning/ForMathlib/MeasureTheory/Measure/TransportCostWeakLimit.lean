/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import TauCeti.MeasureTheory.OptimalTransport.Cost.WeakConvergence

/-!
# Weak convergence implies convergence of the transport cost on a bounded space

For probability measures on a separable metric space whose distance is bounded, weak convergence
`μ i → ν` implies `W (μ i, ν) → 0` for the transport cost of the distance (Tau Ceti's
`TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure`). With Prokhorov's theorem this makes
every tight family of probability measures on a bounded Polish space sequentially compact for the
transport cost (Talagrand's sentence before (6.222), Section 6.7).

The file also contains the partition of a compact set into finitely many pieces of small diameter
whose frontiers are null, which underlies the portmanteau proof of that theorem.

## Main declarations

* `MeasureTheory.frontier_subset_iUnion_frontier_of_pattern`: the frontier of a set defined
  through the membership in finitely many open sets is in the union of their frontiers.
* `MeasureTheory.exists_null_frontier_partition`: the partition by balls.
* `MeasureTheory.ProbabilityMeasure.tendsto_transportCost_edist_of_tendsto`.
-/

@[expose] public section

open TauCeti

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MeasureTheory

section Frontier

variable {Y : Type*} [TopologicalSpace Y]

/-- **The frontier of a set defined by finitely many open sets.** If membership in `S` only
depends on the membership in finitely many open sets `B k`, then
`frontier S ⊆ ⋃ k, frontier (B k)`. -/
theorem frontier_subset_iUnion_frontier_of_pattern {m : ℕ} {B : Fin m → Set Y}
    (hB : ∀ k, IsOpen (B k)) (S : Set Y)
    (hS : ∀ x z, (∀ k, x ∈ B k ↔ z ∈ B k) → (x ∈ S ↔ z ∈ S)) :
    frontier S ⊆ ⋃ k, frontier (B k) := by
  intro x hx
  by_contra hxn
  simp only [mem_iUnion, not_exists] at hxn
  have hev : ∀ k, ∀ᶠ z in 𝓝 x, (x ∈ B k ↔ z ∈ B k) := fun k => by
    by_cases hk : x ∈ B k
    · filter_upwards [(hB k).mem_nhds hk] with z hz using ⟨fun _ => hz, fun _ => hk⟩
    · have hcl : x ∉ closure (B k) := fun hcl =>
        hxn k ⟨hcl, by rwa [(hB k).interior_eq]⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with z hz
      exact ⟨fun h => (hk h).elim, fun h => (hz (subset_closure h)).elim⟩
  have hall : ∀ᶠ z in 𝓝 x, (x ∈ S ↔ z ∈ S) := by
    filter_upwards [Filter.eventually_all.2 hev] with z hz using hS x z hz
  by_cases hxS : x ∈ S
  · exact hx.2 (mem_interior_iff_mem_nhds.2 (by
      filter_upwards [hall] with z hz using hz.1 hxS))
  · exact (mem_closure_iff_frequently.1 hx.1) (hall.mono fun z hz hzS => hxS (hz.2 hzS))

end Frontier

section Partition

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- **A partition by small pieces with null frontiers.** Given a compact set `K`, a radius `e > 0`
and a finite measure `ν`, there are finitely many centers `y j` and a measurable partition of the
space into pieces `P (some j)` of radius `< e` about `y j` and a remainder `P none` inside `Kᶜ`,
all with `ν`-null frontier. -/
theorem exists_null_frontier_partition (ν : Measure Y) [SFinite ν] {K : Set Y} (hK : IsCompact K)
    {e : ℝ} (he : 0 < e) :
    ∃ (m : ℕ) (y : Fin m → Y) (P : Option (Fin m) → Set Y), (∀ i, MeasurableSet (P i)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = univ ∧ (∀ i, ν (frontier (P i)) = 0) ∧
      (∀ j, ∀ x ∈ P (some j), dist x (y j) < e) ∧ P none ⊆ Kᶜ := by
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls (half_pos he)
  obtain ⟨m, f, hf⟩ := htf.fin_embedding
  have hr : ∀ j, ∃ r ∈ Ioo (e / 2) e, ν (frontier (thickening r {f j})) = 0 := fun j =>
    exists_null_frontier_thickening ν {f j} (half_lt_self he)
  choose r hrI hrn using hr
  set B : Fin m → Set Y := fun j => ball (f j) (r j) with hB
  have hBo : ∀ j, IsOpen (B j) := fun j => isOpen_ball
  have hBf : ∀ j, ν (frontier (B j)) = 0 := fun j => by
    simpa [hB, thickening_singleton] using hrn j
  have hKB : K ⊆ ⋃ j, B j := by
    intro x hx
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov hx)
    obtain ⟨j, rfl⟩ : z ∈ range f := hf ▸ hzt
    exact mem_iUnion.2 ⟨j, ball_subset_ball (hrI j).1.le hxz⟩
  refine ⟨m, f, fun i => Option.elim i (⋃ j, B j)ᶜ (disjointed B), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | j)
    · exact (MeasurableSet.iUnion fun j => (hBo j).measurableSet).compl
    · simp only [Option.elim, disjointed_eq_inter_compl]
      exact (hBo j).measurableSet.inter (MeasurableSet.biInter (to_countable _) fun k _ =>
        (hBo k).measurableSet.compl)
  · rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact disjoint_compl_left.mono_right (disjointed_subset B j |>.trans (subset_iUnion B j))
    · exact (disjoint_compl_left.mono_right (disjointed_subset B i |>.trans
        (subset_iUnion B i))).symm
    · exact disjoint_disjointed B (fun h => hij (by rw [h]))
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ ⋃ j, B j
    · rw [← iUnion_disjointed] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨some j, hj⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  · have hN : ν (⋃ k, frontier (B k)) = 0 := measure_iUnion_null hBf
    rintro (_ | j)
    · refine measure_mono_null (frontier_subset_iUnion_frontier_of_pattern hBo _ ?_) hN
      intro x z h
      change x ∈ (⋃ j, B j)ᶜ ↔ z ∈ (⋃ j, B j)ᶜ
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact forall_congr' fun k => not_congr (h k)
    · refine measure_mono_null (frontier_subset_iUnion_frontier_of_pattern hBo _ ?_) hN
      intro x z h
      simp only [Option.elim, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff]
      exact and_congr (h j) (forall₂_congr fun k _ => not_congr (h k))
  · intro j x hx
    exact (mem_ball.1 (disjointed_subset B j hx)).trans (hrI j).2
  · intro x hx hx'
    exact (show x ∈ (⋃ j, B j)ᶜ from hx) (hKB hx')

variable [SecondCountableTopology Y]

/-- **Weak convergence implies convergence of the transport cost** on a space with a bounded
distance (`edist ≤ D < ∞`). This is the bounded cost `edist` in Tau Ceti's
`TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure`. -/
theorem tendsto_transportCost_edist_of_tendsto {ι : Type*} {L : Filter ι} {D : ℝ≥0∞}
    (hD : ∀ x y : Y, edist x y ≤ D) (hDt : D ≠ ⊤) (μs : ι → ProbabilityMeasure Y)
    (ν : ProbabilityMeasure Y)
    (hlim : Tendsto μs L (𝓝 ν)) :
    Tendsto (fun i => transportCost (fun z : Y × Y => edist z.1 z.2) (μs i : Measure Y) ν) L
        (𝓝 0) :=
  TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure hDt (fun z => hD z.1 z.2)
    (fun ε hε => ⟨ε, hε, fun _ _ h => h.le⟩) hlim

/-- If `μ i → ν` weakly and `edist ≤ D`, then for every `x > 0` eventually
`W (μ i, ν) ≤ x (2 + 3 D)`. -/
theorem eventually_transportCost_edist_le {ι : Type*} {L : Filter ι} {D : ℝ≥0∞}
    (hD : ∀ x y : Y, edist x y ≤ D) (μs : ι → ProbabilityMeasure Y) (ν : ProbabilityMeasure Y)
    (hlim : Tendsto μs L (𝓝 ν)) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ i in L, transportCost (fun z : Y × Y => edist z.1 z.2) (μs i : Measure Y) ν ≤
      ENNReal.ofReal x * (2 + 3 * D) := by
  have hx' : ENNReal.ofReal x ≠ 0 := by simpa using hx
  by_cases hDt : D = ⊤
  · refine Eventually.of_forall fun _ => le_top.trans_eq ?_
    rw [hDt, ENNReal.mul_top (by norm_num), add_top, ENNReal.mul_top hx']
  refine ENNReal.tendsto_nhds_zero.1 (tendsto_transportCost_edist_of_tendsto hD hDt μs ν hlim) _
    (ENNReal.mul_pos hx' ?_)
  exact (lt_of_lt_of_le (by norm_num) le_self_add).ne'

variable [BorelSpace Y]

/-- **Tight families are sequentially compact for the transport cost** (on a space with a bounded
distance): a sequence of probability measures such that for every `ε` one compact set carries all
but `ε` of the mass of every term has a subsequence converging weakly, and for the transport cost
of the distance, to a probability measure. -/
theorem exists_tendsto_transportCost_subseq {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D)
    (hDt : D ≠ ⊤) (μ : ℕ → ProbabilityMeasure Y)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ n, (μ n : Measure Y) Kᶜ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure Y), StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧
      Tendsto (fun k => transportCost (fun z : Y × Y => edist z.1 z.2) (μ
          (φ k) : Measure Y) ν) atTop
        (𝓝 0) := by
  have htight' : IsTightMeasureSet {((ν : ProbabilityMeasure Y) : Measure Y) | ν ∈ range μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, h⟩ := htight ε hε
    exact ⟨K, hK, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact h n⟩
  obtain ⟨ν, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight').tendsto_subseq
    fun n => subset_closure ⟨n, rfl⟩
  exact ⟨φ, ν, hφ, hlim, tendsto_transportCost_edist_of_tendsto hD hDt (μ ∘ φ) ν hlim⟩

end Partition

end MeasureTheory
