/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.TietzeExtension
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.MeasureTheory.Integral.IntegrableOn
public import TauCeti.MeasureTheory.Measure.Portmanteau
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Weak convergence of probability measures and almost surely supported integrands

Complements `TauCeti/MeasureTheory/Measure/Portmanteau.lean`, which has the continuity sets, the
null-boundary thickenings and the finite partitions.

## Main results

* `MeasureTheory.ProbabilityMeasure.ae_mem_of_tendsto_of_isClosed`,
  `MeasureTheory.ProbabilityMeasure.tendsto_integral_of_ae_abs_le`,
  `MeasureTheory.ProbabilityMeasure.tendsto_integral_mul_comp_of_ae_mem_closed`,
  `MeasureTheory.ProbabilityMeasure.tendsto_integral_mul_comp_of_ae_mem_finset`:
  closed-support stability and convergence of integrals of continuous functions that are almost
  surely bounded or multiplied by functions continuous on a closed or finite support.
* `MeasureTheory.ProbabilityMeasure.integral_eq_of_tendsto_integral_sub`: identities between
  integrals of such functions, up to errors tending to `0`, pass to weak limits.
* `MeasureTheory.ProbabilityMeasure.tendsto_integral_of_ae_continuousAt`: weak convergence gives the
  convergence of the integrals of bounded functions that are continuous almost everywhere for the
  limit.
* `MeasureTheory.ProbabilityMeasure.ae_eq_zero_of_tendsto_of_ae_abs_le`: a continuous function whose
  almost sure bounds tend to `0` vanishes almost surely in the limit.
* `MeasureTheory.tendsto_measureReal_setOf_le_of_ae_tendsto`: the measure of `{f i ≤ g i}`
  converges when `f i` and `g i` converge almost everywhere to limits which differ almost
  everywhere.
* `MeasureTheory.TendstoInDistribution.tendsto_measureReal_preimage_of_hasLaw`: the portmanteau
  theorem for convergence in distribution, in terms of the limit law.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

namespace ProbabilityMeasure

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

/-- Let `μ i → ν` weakly, and let `g` be a continuous function with `|g| ≤ b i` almost surely for
`μ i`, where `b i → 0`. Then `g = 0` almost surely for `ν`. -/
theorem ae_eq_zero_of_tendsto_of_ae_abs_le {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 ν)) {g : X → ℝ}
    (hg : Continuous g) {b : ι → ℝ} (hb : Tendsto b l (𝓝 0))
    (hgb : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure X), |g x| ≤ b i) : ∀ᵐ x ∂(ν : Measure X), g x = 0 := by
  have h1 (n : ℕ) : ∀ᵐ x ∂(ν : Measure X), |g x| ≤ 1 / ((n : ℝ) + 1) :=
    ae_mem_of_tendsto_of_isClosed h (isClosed_le hg.abs continuous_const) <| by
      filter_upwards [hgb, hb.eventually_le_const Nat.one_div_pos_of_nat] with i hi hbi
        using hi.mono fun x hx => hx.trans hbi
  filter_upwards [ae_all_iff.2 h1] with x hx
  exact abs_nonpos_iff.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hx)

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
    integral_congr_ae <| hm.mono fun _ => TauCeti.max_neg_min_eq_self_of_abs_le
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

/-- **Weak convergence and bounded test functions that are continuous almost everywhere.** -/
theorem tendsto_integral_of_ae_continuousAt {X ι : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {l : Filter ι}
    [l.IsCountablyGenerated] {P : ι → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (h : Tendsto P l (𝓝 Q)) {g : X → ℝ} (hg : ∀ i, AEStronglyMeasurable g (P i : Measure X))
    (hc : ∀ᵐ x ∂(Q : Measure X), ContinuousAt g x) {K : ℝ} (hK : ∀ x, |g x| ≤ K) :
    Tendsto (fun i => ∫ x, g x ∂(P i : Measure X)) l (𝓝 (∫ x, g x ∂(Q : Measure X))) := by
  rcases eq_or_neBot l with rfl | _
  · exact tendsto_bot
  have hgQ : AEMeasurable g (Q : Measure X) := TauCeti.aemeasurable_of_ae_continuousAt hc
  have h1 := (tendsto_integral_of_ae_abs_le
    (tendsto_map_of_ae_continuousAt h (fun i => (hg i).aemeasurable) hc)
    (g := fun y : ℝ => y) continuous_id (K := K) (.of_forall fun i => by
      rw [toMeasure_map]
      exact (ae_map_iff (hg i).aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).2
        (ae_of_all _ hK))).2
  simp only [toMeasure_map] at h1
  rw [integral_map (f := fun y : ℝ => y) hgQ continuous_id.aestronglyMeasurable] at h1
  exact h1.congr fun i =>
    integral_map (f := fun y : ℝ => y) (hg i).aemeasurable continuous_id.aestronglyMeasurable

end Integral

end ProbabilityMeasure

/-- Convergence on bounded Lipschitz tests gives eventual upper bounds on closed-set masses
along an arbitrary filter of finite measures. -/
theorem eventually_measureReal_lt_of_isClosed_of_tendsto_lipschitz_integral
    {ι X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μ : ι → Measure X} [∀ i, IsFiniteMeasure (μ i)]
    {ν : Measure X} [IsFiniteMeasure ν]
    (h : ∀ (f : X → ℝ) (L : ℝ≥0), LipschitzWith L f → (∀ x, |f x| ≤ 1) →
      Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)))
    {s : Set X} (hs : IsClosed s) {a : ℝ} (ha : ν.real s < a) :
    ∀ᶠ i in l, (μ i).real s < a := by
  have hr (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have hlim := tendsto_integral_thickenedIndicator_of_isClosed ν hs hr
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const ha).exists
  have htest := h (fun x => (thickenedIndicator (hr n) s x : ℝ)) _
    (lipschitzWith_thickenedIndicator (hr n) s) (fun x => by
      rw [NNReal.abs_eq]
      exact_mod_cast thickenedIndicator_le_one (hr n) s x)
  filter_upwards [htest.eventually_lt_const hn] with i hi
  refine lt_of_le_of_lt ?_ hi
  rw [← integral_indicator_one hs.measurableSet]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hs.measurableSet)
    (integrable_thickenedIndicator s (hr n)) ?_
  intro x
  change s.indicator (1 : X → ℝ) x ≤ (thickenedIndicator (hr n) s x : ℝ)
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, thickenedIndicator_one _ _ hx]
    simp
  · rw [indicator_of_notMem hx]
    exact NNReal.coe_nonneg _

/-- The real masses of continuity sets converge if the integrals of bounded Lipschitz tests
converge along an arbitrary filter of finite measures. -/
theorem tendsto_measureReal_of_null_frontier_of_tendsto_lipschitz_integral
    {ι X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μ : ι → Measure X} [∀ i, IsFiniteMeasure (μ i)]
    {ν : Measure X} [IsFiniteMeasure ν]
    (h : ∀ (f : X → ℝ) (L : ℝ≥0), LipschitzWith L f → (∀ x, |f x| ≤ 1) →
      Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)))
    {s : Set X} (hs : MeasurableSet s) (hfront : ν (frontier s) = 0) :
    Tendsto (fun i => (μ i).real s) l (𝓝 (ν.real s)) := by
  have upper {t : Set X} (ht : ν (frontier t) = 0) {a : ℝ} (ha : ν.real t < a) :
      ∀ᶠ i in l, (μ i).real t < a := by
    have heq : ν.real (closure t) = ν.real t := by
      simp only [measureReal_def, measure_closure_of_null_frontier ht]
    exact (eventually_measureReal_lt_of_isClosed_of_tendsto_lipschitz_integral
      h isClosed_closure (heq ▸ ha)).mono fun i hi =>
        (measureReal_mono subset_closure).trans_lt hi
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => upper hfront ha⟩
  have hc : ν (frontier sᶜ) = 0 := by rwa [frontier_compl]
  have hmass : Tendsto (fun i => (μ i).real univ) l (𝓝 (ν.real univ)) := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      h (fun _ => 1) 0 (LipschitzWith.const _) (fun _ => by norm_num)
  set δ := (ν.real s - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [upper hc (lt_add_of_pos_right (ν.real sᶜ) (half_pos hδ)),
    hmass.eventually_const_lt (sub_lt_self _ (half_pos hδ))] with i hi hmi
  rw [measureReal_compl (μ := μ i) hs, measureReal_compl (μ := ν) hs] at hi
  dsimp [δ] at hi hmi
  linarith

/-- **The probability of an inequality between convergent functions converges** when the limits
are almost everywhere different, so that the boundary of the limit event is a null set. -/
theorem tendsto_measureReal_setOf_le_of_ae_tendsto {α β ι : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [TopologicalSpace β] [LinearOrder β]
    [OrderClosedTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {l : Filter ι} [l.IsCountablyGenerated] {f g : ι → α → β} {F G : α → β}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (hF : Measurable F)
    (hG : Measurable G) (hfF : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (F x)))
    (hgG : ∀ᵐ x ∂μ, Tendsto (fun i => g i x) l (𝓝 (G x))) (hne : ∀ᵐ x ∂μ, F x ≠ G x) :
    Tendsto (fun i => μ.real {x | f i x ≤ g i x}) l (𝓝 (μ.real {x | F x ≤ G x})) := by
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure l (measurableSet_le hF hG)
      (fun i => measurableSet_le (hf i) (hg i)) ?_)
  filter_upwards [hfF, hgG, hne] with x hfx hgx hx
  rcases hx.lt_or_gt with h | h
  · exact (hfx.eventually_lt hgx h).mono fun i hi => iff_of_true hi.le h.le
  · exact (hgx.eventually_lt hfx h).mono fun i hi => iff_of_false hi.not_ge h.not_ge

/-- **Portmanteau theorem in terms of the limit law.** If `X i` converges in distribution to a
variable with law `ν`, then `P i (X i ∈ s)` converges to `ν s` when `ν (frontier s) = 0`. -/
theorem TendstoInDistribution.tendsto_measureReal_preimage_of_hasLaw {ι E Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] {P : (i : ι) → Measure (Ω i)}
    {Q : Measure Ω'} [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E} {ν : Measure E}
    (h : TendstoInDistribution X l Z P Q) (hZ : HasLaw Z ν Q) {s : Set E} (hsm : MeasurableSet s)
    (hs : ν (frontier s) = 0) :
    Tendsto (fun i => (P i).real (X i ⁻¹' s)) l (𝓝 (ν.real s)) := by
  have := hZ.isProbabilityMeasure_iff.1 ‹_›
  have h0 : Q (Z ⁻¹' frontier s) = 0 := by
    rwa [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable
      measurableSet_frontier] at hs
  have hl : Q (Z ⁻¹' s) = ν s := by
    rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable hsm]
  have hp := h.tendsto_measure_preimage_of_null_frontier h0
  rw [hl] at hp
  exact (ENNReal.tendsto_toReal (measure_ne_top ν s)).comp hp

end MeasureTheory
