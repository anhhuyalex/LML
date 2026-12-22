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
public import TauCeti.MeasureTheory.Measure.Portmanteau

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
* `MeasureTheory.ProbabilityMeasure.integral_eq_of_tendsto_integral_sub`: identities between
  integrals of such functions, up to errors tending to `0`, pass to weak limits.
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



variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace.SeparableSpace X]



end Measure

namespace FiniteMeasure

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter ι}
  {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}


end FiniteMeasure

namespace ProbabilityMeasure

section Tail

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {γ : Type*} {L : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}


end Tail

section Support

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [HasOuterApproxClosed Ω] {L : Filter ι} {μs : ι → ProbabilityMeasure Ω}
  {μ : ProbabilityMeasure Ω}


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

/-- **Identities between integrals pass to weak limits.** Let `μ i → ν` weakly, and let `g₁`, `g₂`
be continuous and eventually almost surely bounded under `μ i`. If the difference of the integrals
of `g₁` and `g₂` under `μ i` tends to `0`, the integrals of `g₁` and `g₂` under `ν` are equal. The
functions need not be bounded outside the supports. -/
theorem integral_eq_of_tendsto_integral_sub {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 ν))
    {g₁ g₂ : X → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {K₁ K₂ : ℝ}
    (hK₁ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), |g₁ x| ≤ K₁)
    (hK₂ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), |g₂ x| ≤ K₂)
    (hsub : Tendsto (fun i => ∫ x, g₁ x ∂(μ i : Measure X) - ∫ x, g₂ x ∂(μ i : Measure X)) l
      (𝓝 0)) :
    ∫ x, g₁ x ∂(ν : Measure X) = ∫ x, g₂ x ∂(ν : Measure X) :=
  sub_eq_zero.1 (tendsto_nhds_unique
    ((tendsto_integral_of_ae_abs_le h hg₁ hK₁).2.sub (tendsto_integral_of_ae_abs_le h hg₂ hK₂).2)
    hsub)

end Integral

end ProbabilityMeasure

end MeasureTheory
