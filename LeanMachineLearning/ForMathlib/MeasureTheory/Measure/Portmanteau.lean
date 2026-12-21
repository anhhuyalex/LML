/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.TietzeExtension

/-!
# Continuity sets, null-boundary thickenings, and finite partitions

Adapted from TauCeti's `TauCeti/MeasureTheory/Measure/Portmanteau.lean` and `SmallPartition.lean`:

* `MeasureTheory.null_frontier_disjointed`: `disjointed` preserves null frontiers.
* `MeasureTheory.Measure.exists_forall_null_frontier_thickening`: for countably many sets, a
  single thickening radius in any nonempty open interval gives null boundaries for all of them.
* `MeasureTheory.Measure.tendsto_measure_compl_biUnion_lt_ball`: the complement of the first `N`
  balls around a dense sequence has vanishing measure.
* `MeasureTheory.Measure.exists_partition_null_frontier_small_last`: a finite measure on a
  separable pseudometric space admits a finite measurable partition into null-boundary pieces, all
  but the last contained in balls of radius `r` and the last having measure at most `ε`.
* `MeasureTheory.FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto`: weak convergence of
  finite Borel measures implies convergence on every continuity set of the limit measure.
* `MeasureTheory.Measure.tendsto_measure_nndist_ge_atTop`,
  `MeasureTheory.ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto`,
  `MeasureTheory.ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support`: tail mass
  outside large balls and positivity on neighborhoods of points in the support.
* `MeasureTheory.ProbabilityMeasure.ae_mem_of_tendsto_of_isClosed`,
  `MeasureTheory.ProbabilityMeasure.tendsto_integral_of_ae_abs_le`,
  `MeasureTheory.ProbabilityMeasure.tendsto_integral_mul_comp_of_ae_mem_closed`,
  `MeasureTheory.ProbabilityMeasure.tendsto_integral_mul_comp_of_ae_mem_finset`:
  closed-support stability and convergence of integrals of continuous functions that are almost
  surely bounded or multiplied by functions continuous on a closed or finite support.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- The `disjointed` sets of a family of sets with null frontiers have null frontiers. Adapted
from TauCeti's `TauCeti.null_frontier_disjointed` in `MeasureTheory/Measure/SmallPartition.lean`. -/
theorem null_frontier_disjointed {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [Preorder ι] [LocallyFiniteOrderBot ι] {μ : Measure α} {f : ι → Set α}
    (h : ∀ i, μ (frontier (f i)) = 0) (i : ι) : μ (frontier (disjointed f i)) = 0 := by
  refine disjointedRec (p := fun s => μ (frontier s) = 0) (fun s j hs => ?_) (h i)
  rw [Set.sdiff_eq]
  exact null_frontier_inter hs (by rw [frontier_compl]; exact h j)

namespace Measure

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace Ω] [OpensMeasurableSpace Ω]

/-- For countably many sets `s k` and an s-finite measure `μ`, some radius in any nonempty open
interval gives thickenings whose boundaries are all `μ`-null. Adapted from TauCeti's
`MeasureTheory.Measure.exists_forall_null_frontier_thickening`. -/
theorem exists_forall_null_frontier_thickening (μ : Measure Ω) [SFinite μ] {ι : Type*}
    [Countable ι] (s : ι → Set Ω) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, ∀ k, μ (frontier (Metric.thickening r (s k))) = 0 := by
  have hcount (k : ι) : {r : ℝ | 0 < μ (frontier (Metric.thickening r (s k)))}.Countable :=
    countable_meas_pos_of_disjoint_iUnion (fun r => isClosed_frontier.measurableSet)
      (Metric.frontier_thickening_disjoint (s k))
  obtain ⟨r, hr, hr'⟩ :
      (Ioo a b \ ⋃ k, {r : ℝ | 0 < μ (frontier (Metric.thickening r (s k)))}).Nonempty := by
    refine nonempty_of_not_subset fun hsub => ?_
    exact (Cardinal.Real.Ioo_countable_iff.1 ((countable_iUnion hcount).mono hsub)).not_gt hab
  refine ⟨r, hr, fun k => ?_⟩
  by_contra hk
  exact hr' (mem_iUnion.2 ⟨k, pos_iff_ne_zero.2 hk⟩)

/-- For a dense sequence `u` and a radius `ρ > 0`, the complement of the union of the first `N`
balls of radius `ρ` around the points `u k` has measure tending to `0` as `N → ∞`. Adapted from
TauCeti's `MeasureTheory.Measure.tendsto_measure_compl_biUnion_lt_ball`. -/
theorem tendsto_measure_compl_biUnion_lt_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {u : ℕ → X} (hu : DenseRange u)
    {ρ : ℝ} (hρ0 : 0 < ρ) :
    Tendsto (fun N => μ (⋃ k < N, Metric.ball (u k) ρ)ᶜ) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun N => (⋃ k < N, Metric.ball (u k) ρ)ᶜ)
    (fun N => (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_ball).compl.nullMeasurableSet)
    (fun M N hMN => compl_subset_compl.2 <| iUnion_mono fun _ =>
      iUnion_subset_iUnion_const fun hk => lt_of_lt_of_le hk hMN) ⟨0, measure_ne_top _ _⟩
  have hempty : ⋂ N, (⋃ k < N, Metric.ball (u k) ρ)ᶜ = ∅ := by
    rw [← compl_iUnion, compl_empty_iff, eq_univ_iff_forall]
    intro x
    obtain ⟨k, hk⟩ := (Metric.denseRange_iff.1 hu) x ρ hρ0
    exact mem_iUnion.2 ⟨k + 1, mem_iUnion₂.2 ⟨k, Nat.lt_succ_self k, Metric.mem_ball.2 hk⟩⟩
  simpa only [Function.comp_def, hempty, measure_empty] using hlim

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- A finite partition of `X` into pieces of `μ`-null boundary: all but the last piece lie in
balls of radius `r`, and the last piece has `μ`-mass at most `ε`. Adapted from TauCeti's
`MeasureTheory.Measure.exists_partition_null_frontier_small_last`. -/
theorem exists_partition_null_frontier_small_last (μ : Measure X) [IsFiniteMeasure μ] {r : ℝ}
    (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (A : Fin (N + 1) → Set X), (∀ i, MeasurableSet (A i)) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧ (∀ i, μ (frontier (A i)) = 0) ∧
      (∀ i : Fin (N + 1), i ≠ Fin.last N → ∃ x, A i ⊆ Metric.ball x r) ∧
      μ (A (Fin.last N)) ≤ ε := by
  cases isEmpty_or_nonempty X
  · refine ⟨0, fun _ => univ, fun _ => .univ,
      fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim, iUnion_const _,
      fun _ => by simp, fun i hi => (hi (Subsingleton.elim (α := Fin 1) _ _)).elim, ?_⟩
    simp [univ_eq_empty_iff.2 ‹IsEmpty X›]
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨ρ, ⟨hρ0, hρr⟩, hρ⟩ := μ.exists_forall_null_frontier_thickening (fun k => {u k}) hr
  simp only [Metric.thickening_singleton] at hρ
  set G : ℕ → Set X := fun N => ⋃ k < N, Metric.ball (u k) ρ
  have hG : Tendsto (fun N => μ (G N)ᶜ) atTop (𝓝 0) :=
    tendsto_measure_compl_biUnion_lt_ball μ hu hρ0
  obtain ⟨N, hN⟩ := (hG.eventually (ge_mem_nhds hε)).exists
  set f : Fin (N + 1) → Set X := fun i =>
    if (i : ℕ) < N then Metric.ball (u i) ρ else univ with hf
  have hfm (i : Fin (N + 1)) : MeasurableSet (f i) := by
    simp only [hf]
    split_ifs
    exacts [measurableSet_ball, MeasurableSet.univ]
  have hff (i : Fin (N + 1)) : μ (frontier (f i)) = 0 := by
    simp only [hf]
    split_ifs
    exacts [hρ _, by simp]
  refine ⟨N, disjointed f, fun i => disjointedRec (p := MeasurableSet)
    (fun t j ht => ht.diff (hfm j)) (hfm i), disjoint_disjointed f, ?_, fun i => ?_, fun i hi => ?_,
    ?_⟩
  · rw [iUnion_disjointed, eq_univ_iff_forall]
    exact fun x => mem_iUnion.2 ⟨Fin.last N, by simp [hf]⟩
  · exact null_frontier_disjointed hff i
  · have hiN : (i : ℕ) < N := by simpa using Fin.val_lt_last hi
    refine ⟨u i, (disjointed_subset f i).trans ?_⟩
    simp only [hf, hiN, ite_true]
    exact Metric.ball_subset_ball hρr.le
  · refine le_trans (measure_mono fun x hx => ?_) hN
    rw [disjointed_eq_inter_compl] at hx
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff] at hx
    simp only [G, mem_compl_iff, mem_iUnion, not_exists]
    intro k hk hxk
    refine hx.2 ⟨k, by omega⟩ (Fin.mk_lt_of_lt_val (by simpa using hk)) ?_
    simp [hf, hk, hxk]

/-- The mass of the closed region at distance at least `n` from a basepoint tends to `0` as `n`
tends to infinity. Adapted from TauCeti's
`MeasureTheory.Measure.tendsto_measure_nndist_ge_atTop`. -/
theorem tendsto_measure_nndist_ge_atTop {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (x : Y) :
    Tendsto (fun n : ℕ => μ {y | (n : ℝ≥0) ≤ nnDist x y}) atTop (𝓝 0) := by
  have := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun n : ℕ => {y | (n : ℝ≥0) ≤ nnDist x y})
    (fun n => (isClosed_le continuous_const
      (continuous_const.nnDist continuous_id)).measurableSet.nullMeasurableSet)
    (fun m n hmn y hy => (Nat.cast_le.2 hmn).trans hy) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, {y | (n : ℝ≥0) ≤ nnDist x y}) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (nnDist x y)
    exact (not_le.2 hn) (mem_iInter.1 hy n)
  simpa [hempty, Function.comp_def] using this

end Measure

namespace FiniteMeasure

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter ι}
  {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}

/-- Weak convergence of finite measures gives convergence on every continuity set of the
limit measure. No measurability assumption on the set is needed. Adapted from TauCeti's
`MeasureTheory.FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto`. -/
theorem tendsto_measure_of_null_frontier_of_tendsto
    (h : Tendsto μs l (𝓝 μ)) {s : Set X} (hs : (μ : Measure X) (frontier s) = 0) :
    Tendsto (fun i => (μs i : Measure X) s) l (𝓝 ((μ : Measure X) s)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simpa only [Set.eq_empty_of_isEmpty s, measure_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (𝓝 0))
  by_cases hμ : μ = 0
  · subst μ
    simp only [toMeasure_zero, FunLike.coe_zero, Pi.zero_apply]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ennreal_mass, zero_mass, ENNReal.coe_zero] using
        (ENNReal.continuous_coe.tendsto _).comp h.mass)
      (fun _ => bot_le) (fun _ => measure_mono (subset_univ s))
  · have hn := tendsto_normalize_of_tendsto h hμ
    have hboundary : (μ.normalize : Measure X) (frontier s) = 0 := by
      simp [toMeasure_normalize_eq_of_ne_zero μ hμ, hs]
    have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hn
      (by simpa only [ProbabilityMeasure.null_iff_toMeasure_null] using hboundary)
    have hprod := h.mass.mul hp
    simp_rw [← self_eq_mass_mul_normalize] at hprod
    simpa only [Function.comp_def, ennreal_coeFn_eq_coeFn_toMeasure] using
      (ENNReal.continuous_coe.tendsto _).comp hprod

end FiniteMeasure

namespace ProbabilityMeasure

section Tail

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {γ : Type*} {L : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

/-- Along a weakly convergent family of probability measures, for every `ε > 0` there is a radius
`R` such that eventually the mass outside the ball of radius `R` about a basepoint is at most `ε`.
Adapted from TauCeti's
`MeasureTheory.ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto`. -/
theorem exists_measure_nndist_ge_le_of_tendsto (h : Tendsto μs L (𝓝 μ)) (x : X) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ᶠ i in L, (μs i : Measure X) {y | R ≤ nnDist x y} ≤ ε := by
  have hS (r : ℝ≥0) : IsClosed {y | r ≤ nnDist x y} :=
    isClosed_le continuous_const (continuous_const.nnDist continuous_id)
  obtain ⟨n, hn⟩ := ((Measure.tendsto_measure_nndist_ge_atTop (μ : Measure X) x).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨n, ?_⟩
  have hlt := lt_of_le_of_lt
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (hS n)) hn
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with i hi using hi.le

end Tail

section Support

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [HasOuterApproxClosed Ω] {L : Filter ι} {μs : ι → ProbabilityMeasure Ω}
  {μ : ProbabilityMeasure Ω}

/-- Along a weakly convergent family of probability measures, every neighbourhood of a point of
the support of the limit eventually has positive mass. Adapted from TauCeti's
`MeasureTheory.ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support`. -/
theorem eventually_measure_pos_of_tendsto_of_mem_support (h : Tendsto μs L (𝓝 μ)) {x : Ω}
    (hx : x ∈ (μ : Measure Ω).support) {U : Set Ω} (hU : U ∈ 𝓝 x) :
    ∀ᶠ i in L, 0 < (μs i : Measure Ω) U := by
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  have hpos := (Measure.mem_support_iff_forall x).1 hx V (hV.mem_nhds hxV)
  filter_upwards [eventually_lt_of_lt_liminf
    (hpos.trans_le (le_liminf_measure_open_of_tendsto h hV))] with i hi
  exact hi.trans_le (measure_mono hVU)

end Support

section Integral

/-- A closed set carrying `μ i` almost surely eventually also carries the weak limit `ν` almost
surely. -/
theorem ae_mem_of_tendsto_of_isClosed {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 ν)) {s : Set X}
    (hs : IsClosed s) (hmem : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), x ∈ s) :
    ∀ᵐ x ∂(ν : Measure X), x ∈ s := by
  have h1 := limsup_measure_closed_le_of_tendsto h hs
  rw [limsup_congr (hmem.mono fun i hi => (mem_ae_iff_prob_eq_one hs.measurableSet).1 hi),
    limsup_const] at h1
  exact (mem_ae_iff_prob_eq_one hs.measurableSet).2 (le_antisymm prob_le_one h1)

/-- **Weak convergence and unbounded test functions on a bounded range.**  Let `μ i → ν` weakly and
let `g` be a continuous function with `|g| ≤ K` almost surely for `μ i`, eventually in `i`.  Then
`|g| ≤ K` almost surely for `ν`, and the integrals of `g` converge, although `g` need not be
bounded. -/
theorem tendsto_integral_of_ae_abs_le {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 ν)) {g : X → ℝ}
    (hg : Continuous g) {K : ℝ} (hK : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), |g x| ≤ K) :
    (∀ᵐ x ∂(ν : Measure X), |g x| ≤ K) ∧
      Tendsto (fun i => ∫ x, g x ∂(μ i : Measure X)) l (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
  have hν : ∀ᵐ x ∂(ν : Measure X), |g x| ≤ K :=
    ae_mem_of_tendsto_of_isClosed h (isClosed_le hg.abs continuous_const) hK
  refine ⟨hν, ?_⟩
  -- the function `g`, cut off at `-K` and `K`
  let f : BoundedContinuousFunction X ℝ :=
    .ofNormedAddCommGroup (fun x => max (-K) (min K (g x))) (by fun_prop) |K|
    fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_of_le_left (neg_le_neg (le_abs_self K)), max_le (neg_le_abs K)
        ((min_le_left _ _).trans (le_abs_self K))⟩
  have hf : ∀ {m : Measure X}, (∀ᵐ x ∂m, |g x| ≤ K) → ∫ x, f x ∂m = ∫ x, g x ∂m := fun hm =>
    integral_congr_ae <| hm.mono fun x hx => by
      change max (-K) (min K (g x)) = g x
      rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
  rw [← hf hν]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h f).congr' (hK.mono fun i => hf)

/-- **Weak convergence with a factor continuous on a closed support.** Let `μ i → ν` weakly, let
`g₁` be continuous and eventually bounded by `K` almost surely, and let `g₂` be continuous and
eventually carried by a closed set `S` in a normal space. Then `S` carries `g₂` almost surely
under `ν`, and for every `φ` that is continuous and bounded by `M` on `S`,
`∫ g₁ * (φ ∘ g₂) d(μ i) → ∫ g₁ * (φ ∘ g₂) dν`. -/
theorem tendsto_integral_mul_comp_of_ae_mem_closed {X Y ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [NormalSpace Y] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 ν))
    {g₁ : X → ℝ} (hg₁ : Continuous g₁) {K : ℝ}
    (hK : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), |g₁ x| ≤ K)
    {g₂ : X → Y} (hg₂ : Continuous g₂) {S : Set Y} (hSc : IsClosed S)
    (hS : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), g₂ x ∈ S)
    {φ : Y → ℝ} (hφ : ContinuousOn φ S) {M : ℝ} (hM : ∀ y ∈ S, |φ y| ≤ M) :
    (∀ᵐ x ∂(ν : Measure X), g₂ x ∈ S) ∧
      Tendsto (fun i => ∫ x, g₁ x * φ (g₂ x) ∂(μ i : Measure X)) l
        (𝓝 (∫ x, g₁ x * φ (g₂ x) ∂(ν : Measure X))) := by
  have hνS : ∀ᵐ x ∂(ν : Measure X), g₂ x ∈ S :=
    ae_mem_of_tendsto_of_isClosed h (hSc.preimage hg₂) hS
  let φS : BoundedContinuousFunction S ℝ :=
    .ofNormedAddCommGroup (fun y => φ y.val) (continuousOn_iff_continuous_domRestrict.1 hφ) M
      fun y => by simpa [Real.norm_eq_abs] using hM y.val y.property
  obtain ⟨Φ, hΦn, hΦeq⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed φS hSc
  have hΦS : ∀ y ∈ S, Φ y = φ y := fun y hy => by
    have h := congrArg (fun f : BoundedContinuousFunction S ℝ => f ⟨y, hy⟩) hΦeq
    exact h
  have hΦb : ∀ y : Y, |Φ y| ≤ max M 0 := fun y =>
    calc |Φ y| = ‖Φ y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Φ‖ := Φ.norm_coe_le_norm y
      _ = ‖φS‖ := hΦn
      _ ≤ max M 0 := (BoundedContinuousFunction.norm_le (le_max_right M 0)).2 fun z => by
          change |φ z.val| ≤ max M 0
          exact (hM z.val z.property).trans (le_max_left M 0)
  have hmain := tendsto_integral_of_ae_abs_le h (hg₁.mul (Φ.continuous.comp hg₂))
    (K := max K 0 * max M 0) (hK.mono fun i hi => hi.mono fun x hx => by
      simp only [Pi.mul_apply, Function.comp_apply, abs_mul]
      exact mul_le_mul (hx.trans (le_max_left K 0)) (hΦb (g₂ x)) (abs_nonneg _) (le_max_right K 0))
  refine ⟨hνS, ?_⟩
  rw [integral_congr_ae (g := fun x => g₁ x * φ (g₂ x)) (hνS.mono fun x hx => by
    simp only [Pi.mul_apply, Function.comp_apply, hΦS (g₂ x) hx])] at hmain
  exact hmain.2.congr' (hS.mono fun i hi =>
    integral_congr_ae (hi.mono fun x hx => by
      simp only [Pi.mul_apply, Function.comp_apply, hΦS (g₂ x) hx]))

/-- **Weak convergence with a factor on a finite support.** In a normal `T1` space, every function
`φ : Y → ℝ` is continuous and bounded on any finite set `S : Finset Y`, so
`tendsto_integral_mul_comp_of_ae_mem_closed` applies with no regularity or bound on `φ`. -/
theorem tendsto_integral_mul_comp_of_ae_mem_finset {X Y ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [T1Space Y] [NormalSpace Y] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 ν))
    {g₁ : X → ℝ} (hg₁ : Continuous g₁) {K : ℝ}
    (hK : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), |g₁ x| ≤ K)
    {g₂ : X → Y} (hg₂ : Continuous g₂) {S : Finset Y}
    (hS : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), g₂ x ∈ (S : Set Y)) (φ : Y → ℝ) :
    (∀ᵐ x ∂(ν : Measure X), g₂ x ∈ (S : Set Y)) ∧
      Tendsto (fun i => ∫ x, g₁ x * φ (g₂ x) ∂(μ i : Measure X)) l
        (𝓝 (∫ x, g₁ x * φ (g₂ x) ∂(ν : Measure X))) := by
  have hM : ∀ y ∈ (S : Set Y), |φ y| ≤ ∑ z ∈ S, |φ z| := fun y hy =>
    Finset.single_le_sum (fun z _ => abs_nonneg (φ z)) hy
  exact tendsto_integral_mul_comp_of_ae_mem_closed h hg₁ hK hg₂ S.finite_toSet.isClosed hS
    (continuousOn_iff_continuous_domRestrict.2 continuous_of_discreteTopology) hM

end Integral

end ProbabilityMeasure

end MeasureTheory
