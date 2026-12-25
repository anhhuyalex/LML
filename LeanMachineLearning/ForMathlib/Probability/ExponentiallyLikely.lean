/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exponentially likely events

Let `P i` be measures on spaces `Ω i` that depend on an index `i`, and let `n i : ℕ` be a size. An
event is a set of pairs `(i, ω)` with `ω : Ω i`. It is exponentially likely along a filter `l` of
indices if, for some `K > 0`, its complement has measure at most `K exp (-n i / K)` for all `i` in a
set of `l`. These events form a filter. So finitely many of them can be intersected, and limits of
random variables outside events of exponentially small probability are limits along this filter. The
events whose complement has measure tending to zero form a second filter, with more sets.

The usual case is `l = atTop` on `ℕ` with `n N = N`. For finite measures the bound then holds for
all `N` if it holds for all large `N`. The general index is used for conditioning: if `l` is itself
the filter of the exponentially likely events of a first family of measures, then the events that
are exponentially likely given the first variable are exponentially likely for the product
measures.

## Main definitions

* `ProbabilityTheory.exponentiallyLikely l n P`: the filter of the exponentially likely events.
* `ProbabilityTheory.asymptoticallyLikely l P`: the filter of the events whose complement has
  measure tending to zero.

## Main results

* `ProbabilityTheory.mem_exponentiallyLikely_atTop_iff`: for finite measures and indices in `ℕ`, the
  bound can be required for all indices.
* `ProbabilityTheory.tendsto_exponentiallyLikely_atTop_iff`: convergence along the filter, with
  explicit constants.
* `ProbabilityTheory.mem_exponentiallyLikely_of_forall_ultrafilter`: it is enough to consider
  ultrafilters.
* `ProbabilityTheory.asymptoticallyLikely_le_exponentiallyLikely`: exponentially likely events are
  asymptotically likely.
* `ProbabilityTheory.tendsto_asymptoticallyLikely_iff_tendstoInMeasure`: on one space, convergence
  along the second filter is convergence in measure.
* `ProbabilityTheory.eventually_exponentiallyLikely_prod`,
  `ProbabilityTheory.eventually_asymptoticallyLikely_prod`: conditioning on the first variable.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι : Type*} {Ω Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ω' i)]
  {l l' : Filter ι} {n : ι → ℕ} {P : ∀ i, Measure (Ω i)} {Q : ∀ i, Measure (Ω' i)}

/-! ### The two filters -/

/-- **The filter of exponentially likely events** of the measures `P i` along the filter `l` of
indices, for the sizes `n i`: the sets `A` of pairs `(i, ω)` for which there is `K > 0` such that
`P i {ω | (i, ω) ∉ A} ≤ K exp (-n i / K)` for all `i` in a set of `l`. -/
def exponentiallyLikely (l : Filter ι) (n : ι → ℕ) (P : ∀ i, Measure (Ω i)) :
    Filter (Σ i, Ω i) where
  sets := {A | ∃ K : ℝ, 0 < K ∧
    ∀ᶠ i in l, P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ A} ≤ ENNReal.ofReal (K * Real.exp (-n i / K))}
  univ_sets := ⟨1, one_pos, by simp⟩
  sets_of_superset := by
    rintro A B ⟨K, hK, h⟩ hAB
    exact ⟨K, hK, h.mono fun i hi => (measure_mono fun ω hω => mt (@hAB _) hω).trans hi⟩
  inter_sets := by
    rintro A B ⟨K, hK, hA⟩ ⟨L, hL, hB⟩
    refine ⟨K + L, by positivity, ?_⟩
    filter_upwards [hA, hB] with i h1 h2
    calc P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ A ∩ B}
        ≤ P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ A} + P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ B} := by
          refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
          exact not_and_or.1 hω
      _ ≤ _ := add_le_add h1 h2
      _ = ENNReal.ofReal (K * Real.exp (-n i / K) + L * Real.exp (-n i / L)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          (Real.mul_exp_neg_div_add_mul_exp_neg_div_le hK hL (Nat.cast_nonneg _))

/-- **The filter of asymptotically likely events** of the measures `P i` along the filter `l` of
indices: the sets `A` of pairs `(i, ω)` for which `P i {ω | (i, ω) ∉ A}` tends to zero. -/
def asymptoticallyLikely (l : Filter ι) (P : ∀ i, Measure (Ω i)) : Filter (Σ i, Ω i) where
  sets := {A | Tendsto (fun i => P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ A}) l (𝓝 0)}
  univ_sets := by simpa using tendsto_const_nhds
  sets_of_superset := fun h hAB => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) fun _ => measure_mono fun _ hω => mt (@hAB _) hω
  inter_sets := fun hA hB => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add hA hB) (fun _ => zero_le) fun _ =>
      (measure_mono fun _ hω => not_and_or.1 hω).trans (measure_union_le _ _)

/-- Membership in the filter of exponentially likely events. -/
theorem mem_exponentiallyLikely_iff {A : Set (Σ i, Ω i)} :
    A ∈ exponentiallyLikely l n P ↔ ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ A} ≤ ENNReal.ofReal (K * Real.exp (-n i / K)) :=
  Iff.rfl

/-- Membership in the filter of exponentially likely events, for a predicate. -/
theorem eventually_exponentiallyLikely_iff {p : (Σ i, Ω i) → Prop} :
    (∀ᶠ x in exponentiallyLikely l n P, p x) ↔ ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
      P i {ω | ¬p ⟨i, ω⟩} ≤ ENNReal.ofReal (K * Real.exp (-n i / K)) :=
  Iff.rfl

/-- A real bound gives an exponentially likely event, for finite measures. -/
theorem eventually_exponentiallyLikely_of_measureReal_le [∀ i, IsFiniteMeasure (P i)]
    {p : (Σ i, Ω i) → Prop} {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ i in l, (P i).real {ω | ¬p ⟨i, ω⟩} ≤ K * Real.exp (-n i / K)) :
    ∀ᶠ x in exponentiallyLikely l n P, p x :=
  ⟨K, hK, h.mono fun _ hi => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (mul_pos hK (Real.exp_pos _)).le).2 hi⟩

/-- Membership in the filter of asymptotically likely events. -/
theorem mem_asymptoticallyLikely_iff {A : Set (Σ i, Ω i)} :
    A ∈ asymptoticallyLikely l P ↔ Tendsto (fun i => P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ A}) l (𝓝 0) :=
  Iff.rfl

/-- Membership in the filter of asymptotically likely events, for a predicate. -/
theorem eventually_asymptoticallyLikely_iff {p : (Σ i, Ω i) → Prop} :
    (∀ᶠ x in asymptoticallyLikely l P, p x) ↔ Tendsto (fun i => P i {ω | ¬p ⟨i, ω⟩}) l (𝓝 0) :=
  Iff.rfl

/-- For finite measures, an event is asymptotically likely if and only if the real probability of
its complement tends to zero. -/
theorem eventually_asymptoticallyLikely_iff_measureReal [∀ i, IsFiniteMeasure (P i)]
    {p : (Σ i, Ω i) → Prop} :
    (∀ᶠ x in asymptoticallyLikely l P, p x) ↔
      Tendsto (fun i => (P i).real {ω | ¬p ⟨i, ω⟩}) l (𝓝 0) :=
  eventually_asymptoticallyLikely_iff.trans
    (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).symm

/-- Fewer indices give more exponentially likely events. -/
theorem exponentiallyLikely_mono (h : l ≤ l') :
    exponentiallyLikely l n P ≤ exponentiallyLikely l' n P := by
  rintro A ⟨K, hK, hA⟩
  exact ⟨K, hK, hA.filter_mono h⟩

/-- **Exponentially likely events by ultrafilters.** An event is exponentially likely along `l` if
it is so along every ultrafilter that is finer than `l`. The constant can depend on the ultrafilter.
So a compactness argument in the index gives a bound with one constant for all indices. -/
theorem mem_exponentiallyLikely_of_forall_ultrafilter {A : Set (Σ i, Ω i)}
    (h : ∀ U : Ultrafilter ι, ↑U ≤ l → A ∈ exponentiallyLikely (U : Filter ι) n P) :
    A ∈ exponentiallyLikely l n P := by
  by_contra hA
  -- the indices for which the bound with the constant `j + 1` fails
  set B : ℕ → Set ι := fun j => {i | ¬P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ A} ≤
    ENNReal.ofReal ((j + 1) * Real.exp (-n i / (j + 1)))}
  have hbound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (i : ι) :
      a * Real.exp (-n i / a) ≤ b * Real.exp (-n i / b) := by
    have hb := ha.le.trans hab
    rw [neg_div, neg_div]
    gcongr
  have hB : Antitone B := fun j k hjk i hi h1 => hi (h1.trans (ENNReal.ofReal_le_ofReal
    (hbound (by positivity) (by gcongr) i)))
  have hne : (⨅ j, l ⊓ 𝓟 (B j)).NeBot := by
    refine iInf_neBot_of_directed' (directed_of_isDirected_le fun j k hjk =>
      inf_le_inf_left _ (principal_mono.2 (hB hjk))) fun j => ?_
    refine frequently_mem_iff_neBot.1 fun hev => hA
      (mem_exponentiallyLikely_iff.2 ⟨j + 1, by positivity, ?_⟩)
    exact hev.mono fun i hi => not_not.1 hi
  obtain ⟨K, hK, hU⟩ := mem_exponentiallyLikely_iff.1 <| h (Ultrafilter.of (⨅ j, l ⊓ 𝓟 (B j)))
    ((Ultrafilter.of_le _).trans ((iInf_le _ 0).trans inf_le_left))
  obtain ⟨j, hj⟩ := exists_nat_ge K
  have h1 : B j ∈ Ultrafilter.of (⨅ j, l ⊓ 𝓟 (B j)) :=
    Ultrafilter.of_le _ (iInf_le (fun j => l ⊓ 𝓟 (B j)) j (mem_inf_of_right (mem_principal_self _)))
  obtain ⟨i, hi, hi'⟩ := (hU.and h1).exists
  exact hi' (hi.trans (ENNReal.ofReal_le_ofReal
    (hbound hK (hj.trans (le_add_of_nonneg_right zero_le_one)) i)))

/-- An event that depends on the index only is exponentially likely if it holds along `l`. -/
theorem tendsto_fst_exponentiallyLikely : Tendsto Sigma.fst (exponentiallyLikely l n P) l := by
  intro s hs
  refine ⟨1, one_pos, mem_of_superset hs fun i hi => ?_⟩
  simp [show i ∈ s from hi]

/-- An event that depends on the index only is asymptotically likely if it holds along `l`. -/
theorem tendsto_fst_asymptoticallyLikely : Tendsto Sigma.fst (asymptoticallyLikely l P) l := by
  intro s hs
  refine tendsto_const_nhds.congr' (mem_of_superset hs fun i hi => ?_)
  simp [show i ∈ s from hi]

/-- **Exponentially likely events are asymptotically likely**, if the size tends to infinity. -/
theorem asymptoticallyLikely_le_exponentiallyLikely (hn : Tendsto n l atTop) :
    asymptoticallyLikely l P ≤ exponentiallyLikely l n P := by
  rintro A ⟨K, hK, hA⟩
  have h1 : Tendsto (fun i => K * Real.exp (-n i / K)) l (𝓝 0) := by
    have h2 : Tendsto (fun i => (n i : ℝ) / K) l atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).atTop_div_const hK
    simpa only [neg_div, mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => zero_le) hA
  simpa using ENNReal.tendsto_ofReal h1

/-! ### Images and nontriviality -/

/-- Exponentially likely events for image measures give exponentially likely events for the original
measures. -/
theorem tendsto_map_exponentiallyLikely {φ : ∀ i, Ω i → Ω' i} (hφ : ∀ i, AEMeasurable (φ i) (P i)) :
    Tendsto (fun x : Σ i, Ω i => (⟨x.1, φ x.1 x.2⟩ : Σ i, Ω' i)) (exponentiallyLikely l n P)
      (exponentiallyLikely l n fun i => (P i).map (φ i)) := by
  rintro A ⟨K, hK, hA⟩
  exact ⟨K, hK, hA.mono fun i hi => (Measure.le_map_apply (hφ i) _).trans hi⟩

/-- Asymptotically likely events for image measures give asymptotically likely events for the
original measures. -/
theorem tendsto_map_asymptoticallyLikely {φ : ∀ i, Ω i → Ω' i}
    (hφ : ∀ i, AEMeasurable (φ i) (P i)) :
    Tendsto (fun x : Σ i, Ω i => (⟨x.1, φ x.1 x.2⟩ : Σ i, Ω' i)) (asymptoticallyLikely l P)
      (asymptoticallyLikely l fun i => (P i).map (φ i)) := fun A hA =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ => zero_le)
    fun i => Measure.le_map_apply (hφ i) {ω | (⟨i, ω⟩ : Σ i, Ω' i) ∉ A}

/-- For probability measures an asymptotically likely event is not empty. -/
instance neBot_asymptoticallyLikely [l.NeBot] [∀ i, IsProbabilityMeasure (P i)] :
    (asymptoticallyLikely l P).NeBot := by
  refine ⟨fun h => ?_⟩
  have h1 : Tendsto (fun i => P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉ (∅ : Set (Σ i, Ω i))}) l (𝓝 0) :=
    mem_asymptoticallyLikely_iff.1 (h ▸ mem_bot)
  simp only [mem_empty_iff_false, not_false_eq_true, ofPred_true, measure_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- For probability measures and sizes that tend to infinity an exponentially likely event is not
empty. -/
theorem neBot_exponentiallyLikely [l.NeBot] [∀ i, IsProbabilityMeasure (P i)]
    (hn : Tendsto n l atTop) : (exponentiallyLikely l n P).NeBot :=
  neBot_asymptoticallyLikely.mono (asymptoticallyLikely_le_exponentiallyLikely hn)

/-- For probability measures and sizes that tend to infinity, an event that depends on the index
only is exponentially likely if and only if it holds along `l`. -/
theorem eventually_fst_exponentiallyLikely_iff [∀ i, IsProbabilityMeasure (P i)]
    (hn : Tendsto n l atTop) {p : ι → Prop} :
    (∀ᶠ x in exponentiallyLikely l n P, p x.1) ↔ ∀ᶠ i in l, p i := by
  refine ⟨fun h => ?_, tendsto_fst_exponentiallyLikely.eventually⟩
  by_contra hcon
  have hf : ∃ᶠ i in l, ¬p i := not_eventually.1 hcon
  have : (l ⊓ 𝓟 {i | ¬p i}).NeBot := frequently_mem_iff_neBot.1 hf
  have : (exponentiallyLikely (l ⊓ 𝓟 {i | ¬p i}) n P).NeBot :=
    neBot_exponentiallyLikely (hn.mono_left inf_le_left)
  have h1 : ∀ᶠ x in exponentiallyLikely (l ⊓ 𝓟 {i | ¬p i}) n P, p x.1 :=
    exponentiallyLikely_mono inf_le_left h
  have h2 : ∀ᶠ x in exponentiallyLikely (l ⊓ 𝓟 {i | ¬p i}) n P, ¬p x.1 :=
    tendsto_fst_exponentiallyLikely.eventually
      (inf_le_right (a := l) (mem_principal_self {i | ¬p i}))
  obtain ⟨x, hx, hx'⟩ := (h1.and h2).exists
  exact hx' hx

/-! ### Explicit bounds for all indices -/

/-- **For finite measures the bound can be required for all indices** instead of all large ones. -/
theorem mem_exponentiallyLikely_atTop_iff {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {n : ℕ → ℕ} {P : ∀ N, Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)] {A : Set (Σ N, Ω N)} :
    A ∈ exponentiallyLikely atTop n P ↔ ∃ K : ℝ, 0 < K ∧ ∀ N,
      (P N).real {ω | (⟨N, ω⟩ : Σ N, Ω N) ∉ A} ≤ K * Real.exp (-n N / K) := by
  have hiff (N : ℕ) {K : ℝ} (hK : 0 < K) :
      P N {ω | (⟨N, ω⟩ : Σ N, Ω N) ∉ A} ≤ ENNReal.ofReal (K * Real.exp (-n N / K)) ↔
        (P N).real {ω | (⟨N, ω⟩ : Σ N, Ω N) ∉ A} ≤ K * Real.exp (-n N / K) :=
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (mul_pos hK (Real.exp_pos _)).le
  refine ⟨?_, fun ⟨K, hK, h⟩ => ⟨K, hK, Eventually.of_forall fun N => (hiff N hK).2 (h N)⟩⟩
  rintro ⟨K, hK, h⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  -- the finitely many remaining indices only increase the constant
  set B : ℕ → ℝ := fun N => (P N).real univ * Real.exp 1 + n N
  have hm (N : ℕ) : 0 ≤ (P N).real univ * Real.exp 1 :=
    mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  have hB (N : ℕ) : 0 ≤ B N := add_nonneg (hm N) (Nat.cast_nonneg _)
  have hS : 0 ≤ ∑ N ∈ Finset.range N₀, B N := Finset.sum_nonneg fun N _ => hB N
  refine ⟨K + ∑ N ∈ Finset.range N₀, B N, by positivity, fun N => ?_⟩
  rcases le_or_gt N₀ N with hN | hN
  · exact ((hiff N hK).1 (hN₀ N hN)).trans
      (Real.mul_exp_neg_div_le_mul_exp_neg_div hK (le_add_of_nonneg_right hS) (Nat.cast_nonneg _))
  set L := K + ∑ N ∈ Finset.range N₀, B N
  have hBL : B N ≤ L := (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_range.2 hN)).trans
    (le_add_of_nonneg_left hK.le)
  have hL : 0 < L := by positivity
  have h1 : Real.exp (-1) ≤ Real.exp (-n N / L) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, div_le_one hL]
    exact (le_add_of_nonneg_left (hm N)).trans hBL
  calc (P N).real {ω | (⟨N, ω⟩ : Σ N, Ω N) ∉ A}
      ≤ (P N).real univ := measureReal_mono (subset_univ _)
    _ = (P N).real univ * Real.exp 1 * Real.exp (-1) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ L * Real.exp (-n N / L) := mul_le_mul
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hBL) h1 (Real.exp_pos _).le hL.le

/-- **Convergence with exponentially small error probability**, with explicit constants. -/
theorem tendsto_exponentiallyLikely_atTop_iff {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {n : ℕ → ℕ} {P : ∀ N, Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)] {E : Type*}
    [PseudoMetricSpace E] {X : ∀ N, Ω N → E} {c : E} :
    Tendsto (fun x : Σ N, Ω N => X x.1 x.2) (exponentiallyLikely atTop n P) (𝓝 c) ↔
      ∀ ε > 0, ∃ K : ℝ, 0 < K ∧ ∀ N,
        (P N).real {ω | ε ≤ dist (X N ω) c} ≤ K * Real.exp (-n N / K) := by
  simp only [Metric.tendsto_nhds, Filter.Eventually, mem_exponentiallyLikely_atTop_iff,
    mem_ofPred_eq, not_lt]

/-- Convergence to a constant along asymptotically likely events, expressed using real distances
and real masses on varying finite measure spaces. -/
theorem tendsto_asymptoticallyLikely_iff_measureReal [∀ i, IsFiniteMeasure (P i)]
    {E : Type*} [PseudoMetricSpace E] {X : ∀ i, Ω i → E} {c : E} :
    Tendsto (fun x : Σ i, Ω i => X x.1 x.2) (asymptoticallyLikely l P) (𝓝 c) ↔
      ∀ ε > 0, Tendsto (fun i => (P i).real {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [eventually_asymptoticallyLikely_iff, not_lt]
  exact forall_congr' fun ε => imp_congr_right fun _ =>
    (ENNReal.tendsto_toReal_zero_iff (fun i => measure_ne_top (P i) _)).symm

/-- On one space, convergence along the asymptotically likely events is convergence in measure. -/
theorem tendsto_asymptoticallyLikely_iff_tendstoInMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [PseudoEMetricSpace E] {X : ι → α → E} {Y : α → E} :
    TendstoInMeasure μ X l Y ↔ ∀ ε > 0, ∀ᶠ x in asymptoticallyLikely (Ω := fun _ => α) l fun _ => μ,
      edist (X x.1 x.2) (Y x.2) < ε := by
  simp only [TendstoInMeasure, eventually_asymptoticallyLikely_iff, not_lt]

/-! ### Conditioning on the first variable -/

section Conditioning

variable [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {p : ∀ i, Ω i → Ω' i → Prop}

/-- **Conditioning, exponential form.** Suppose that `p i x y` is exponentially likely in `y` along
the exponentially likely `(i, x)`. Then it is exponentially likely for the product measures. -/
theorem eventually_exponentiallyLikely_prod
    (hp : ∀ i, NullMeasurableSet {z : Ω i × Ω' i | ¬p i z.1 z.2} ((P i).prod (Q i)))
    (h : ∀ᶠ z in exponentiallyLikely (Ω := fun x : Σ i, Ω i => Ω' x.1)
      (exponentiallyLikely l n P) (fun x => n x.1) fun x => Q x.1, p z.1.1 z.1.2 z.2) :
    ∀ᶠ z in exponentiallyLikely l n fun i => (P i).prod (Q i), p z.1 z.2.1 z.2.2 := by
  obtain ⟨K, hK, L, hL, h⟩ := h
  refine ⟨L + K, by positivity, h.mono fun i hi => ?_⟩
  refine (measure_prod_le_add (hp i)
    (E := {x | ¬Q i {y | ¬p i x y} ≤ ENNReal.ofReal (K * Real.exp (-n i / K))})
    fun x hx => not_not.1 hx).trans
    ((add_le_add_left hi _).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (Real.mul_exp_neg_div_add_mul_exp_neg_div_le hL hK (Nat.cast_nonneg _))

/-- **Conditioning, asymptotic form.** Suppose that `p i x y` is exponentially likely in `y` along
the asymptotically likely `(i, x)`. Then it is asymptotically likely for the product measures. -/
theorem eventually_asymptoticallyLikely_prod (hn : Tendsto n l atTop)
    (hp : ∀ i, NullMeasurableSet {z : Ω i × Ω' i | ¬p i z.1 z.2} ((P i).prod (Q i)))
    (h : ∀ᶠ z in exponentiallyLikely (Ω := fun x : Σ i, Ω i => Ω' x.1)
      (asymptoticallyLikely l P) (fun x => n x.1) fun x => Q x.1, p z.1.1 z.1.2 z.2) :
    ∀ᶠ z in asymptoticallyLikely l fun i => (P i).prod (Q i), p z.1 z.2.1 z.2.2 := by
  obtain ⟨K, hK, h⟩ := h
  have h1 : Tendsto (fun i => ENNReal.ofReal (K * Real.exp (-n i / K))) l (𝓝 0) := by
    have h2 : Tendsto (fun i => (n i : ℝ) / K) l atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).atTop_div_const hK
    simpa only [neg_div, mul_zero, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul K)
  have h2 := Tendsto.add h h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  exact measure_prod_le_add (hp i)
    (E := {x | ¬Q i {y | ¬p i x y} ≤ ENNReal.ofReal (K * Real.exp (-n i / K))})
    fun x hx => not_not.1 hx

end Conditioning

/-! ### Limits and changes of the probability space -/

section Limits

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {y : Y}

/-- A family of measurable functions that converges along the exponentially likely events after the
composition with `φ` converges along the exponentially likely events for the image measures. -/
theorem tendsto_exponentiallyLikely_map {φ : ∀ i, Ω i → Ω' i}
    (hφ : ∀ i, AEMeasurable (φ i) (P i)) {X : ∀ i, Ω' i → Y} (hX : ∀ i, Measurable (X i))
    (h : Tendsto (fun x : Σ i, Ω i => X x.1 (φ x.1 x.2)) (exponentiallyLikely l n P) (𝓝 y)) :
    Tendsto (fun x : Σ i, Ω' i => X x.1 x.2)
      (exponentiallyLikely l n fun i => (P i).map (φ i)) (𝓝 y) := by
  refine tendsto_nhds.2 fun s hs hy => ?_
  obtain ⟨K, hK, hA⟩ := tendsto_nhds.1 h s hs hy
  refine ⟨K, hK, hA.mono fun i hi => (Measure.map_apply_of_aemeasurable (hφ i) ?_).trans_le hi⟩
  exact (hX i hs.measurableSet).compl

/-- A family of measurable functions that converges along the asymptotically likely events after the
composition with `φ` converges along the asymptotically likely events for the image measures. -/
theorem tendsto_asymptoticallyLikely_map {φ : ∀ i, Ω i → Ω' i}
    (hφ : ∀ i, AEMeasurable (φ i) (P i)) {X : ∀ i, Ω' i → Y} (hX : ∀ i, Measurable (X i))
    (h : Tendsto (fun x : Σ i, Ω i => X x.1 (φ x.1 x.2)) (asymptoticallyLikely l P) (𝓝 y)) :
    Tendsto (fun x : Σ i, Ω' i => X x.1 x.2)
      (asymptoticallyLikely l fun i => (P i).map (φ i)) (𝓝 y) := by
  refine tendsto_nhds.2 fun s hs hy => ?_
  have hA : Tendsto (fun i => P i {ω | (⟨i, ω⟩ : Σ i, Ω i) ∉
      (fun x : Σ i, Ω i => X x.1 (φ x.1 x.2)) ⁻¹' s}) l (𝓝 0) := tendsto_nhds.1 h s hs hy
  refine hA.congr fun i => (Measure.map_apply_of_aemeasurable (hφ i) ?_).symm
  exact (hX i hs.measurableSet).compl

variable [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

/-- **Conditioning for limits, exponentially likely events.** If a measurable function converges for
the second variable along the likely values of the first one, then it converges for the product
measures. -/
theorem tendsto_exponentiallyLikely_prod {X : ∀ i, Ω i × Ω' i → Y} (hX : ∀ i, Measurable (X i))
    (h : Tendsto (fun z : Σ x : Σ i, Ω i, Ω' x.1 => X z.1.1 (z.1.2, z.2))
      (exponentiallyLikely (exponentiallyLikely l n P) (fun x => n x.1) fun x => Q x.1) (𝓝 y)) :
    Tendsto (fun z : Σ i, Ω i × Ω' i => X z.1 z.2)
      (exponentiallyLikely l n fun i => (P i).prod (Q i)) (𝓝 y) :=
  tendsto_nhds.2 fun s hs hy => eventually_exponentiallyLikely_prod
    (p := fun i ω ω' => X i (ω, ω') ∈ s)
    (fun i => (hX i hs.measurableSet).compl.nullMeasurableSet) (tendsto_nhds.1 h s hs hy)

/-- **Conditioning for limits, asymptotically likely events.** The first variable is only required
to have its likely values with probability tending to one. -/
theorem tendsto_asymptoticallyLikely_prod (hn : Tendsto n l atTop) {X : ∀ i, Ω i × Ω' i → Y}
    (hX : ∀ i, Measurable (X i))
    (h : Tendsto (fun z : Σ x : Σ i, Ω i, Ω' x.1 => X z.1.1 (z.1.2, z.2))
      (exponentiallyLikely (asymptoticallyLikely l P) (fun x => n x.1) fun x => Q x.1) (𝓝 y)) :
    Tendsto (fun z : Σ i, Ω i × Ω' i => X z.1 z.2)
      (asymptoticallyLikely l fun i => (P i).prod (Q i)) (𝓝 y) :=
  tendsto_nhds.2 fun s hs hy => eventually_asymptoticallyLikely_prod hn
    (p := fun i ω ω' => X i (ω, ω') ∈ s)
    (fun i => (hX i hs.measurableSet).compl.nullMeasurableSet) (tendsto_nhds.1 h s hs hy)

end Limits

end ProbabilityTheory
