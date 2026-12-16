/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.IntensityUniqueness

/-!
# Almost sure properties of the points of a Poisson process

Let `M` be the counting measure of independent blocks of points, with intensity `Λ = ∑ₙ rₙ νₙ`. The
points of `M` are indexed by the pairs `q = (n, l)` with `l < Nₙ`. This file collects what holds
almost surely for all points at the same time. The first three statements do not need independent
blocks.

## Main results

* `ProbabilityTheory.ae_forall_poissonBlocks`: every point has each property that holds
  `Λ`-almost everywhere.
* `ProbabilityTheory.ae_poissonCountingMeasure_apply_lt_top`: a set of finite intensity contains
  finitely many points.
* `ProbabilityTheory.ae_poissonCountingMeasure_apply_eq_top` and
  `ProbabilityTheory.ae_infinite_poissonBlocks`: a set of infinite intensity contains infinitely
  many points, and there are infinitely many points if `Λ` is infinite.
* `ProbabilityTheory.ae_injective_poissonBlocks`: the images of the points under `f` are distinct
  if the image of `Λ` has no atoms.

Absolute summability of a function over the points is
`ProbabilityTheory.ae_summable_norm_poissonBlocks` in `CharFun.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι S Ω : Type*} [Countable ι] [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
  {ν : ι → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0}
  {B : ι → Ω → ℕ × (ℕ → S)}

/-- Almost surely, a property that holds `Λ`-almost everywhere, where `Λ = ∑ₙ rₙ νₙ` is the
intensity, holds almost everywhere for the counting measure of the Poisson process. -/
theorem ae_ae_poissonCountingMeasure
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {p : S → Prop} (hp : ∀ᵐ s ∂Measure.sum fun n => (r n : ℝ≥0∞) • ν n, p s) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l), p s := by
  obtain ⟨t, hpt, ht, ht0⟩ := exists_measurable_superset_of_null hp
  have h := lintegral_poissonCountingMeasure ν r hlaw (measurable_one.indicator ht)
  simp only [lintegral_indicator_one ht, ht0] at h
  have hm : AEMeasurable (fun ω => poissonCountingMeasure (fun n => (B n ω).1)
      (fun n l => (B n ω).2 l) t) P :=
    (Measure.measurable_coe ht).comp_aemeasurable
      (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with ω hω
  exact measure_mono_null hpt hω

/-- Almost surely every point of the Poisson process has a property that holds almost everywhere for
the intensity. The property need not be measurable. -/
theorem ae_forall_poissonBlocks
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {p : S → Prop} (hp : ∀ᵐ s ∂Measure.sum fun n => (r n : ℝ≥0∞) • ν n, p s) :
    ∀ᵐ ω ∂P, ∀ q : {q : ι × ℕ // q.2 < (B q.1 ω).1}, p ((B q.1.1 ω).2 q.1.2) := by
  obtain ⟨t, hpt, ht, ht0⟩ := exists_measurable_superset_of_null hp
  filter_upwards [ae_ae_poissonCountingMeasure hlaw (measure_eq_zero_iff_ae_notMem.1 ht0)]
    with ω hω q
  rw [poissonCountingMeasure_eq_sum_dirac, Measure.ae_sum_iff] at hω
  by_contra hc
  exact (ae_dirac_iff ht.compl).1 (hω q) (hpt hc)

/-- A set of finite intensity contains finitely many points of the Poisson process, counted with
multiplicity, almost surely. -/
theorem ae_poissonCountingMeasure_apply_lt_top
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {A : Set S} (hA : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) A ≠ ∞) :
    ∀ᵐ ω ∂P, poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l) A < ∞ := by
  have hA' := measurableSet_toMeasurable (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) A
  have h := lintegral_poissonCountingMeasure ν r hlaw (measurable_one.indicator hA')
  simp only [lintegral_indicator_one hA', measure_toMeasurable] at h
  filter_upwards [ae_lt_top' ((Measure.measurable_coe hA').comp_aemeasurable
    (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)) (h ▸ hA)] with ω hω
  exact (measure_mono (subset_toMeasurable _ _)).trans_lt hω

/-- A measurable set of infinite intensity contains infinitely many points of the Poisson process,
counted with multiplicity, almost surely. -/
theorem ae_poissonCountingMeasure_apply_eq_top (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {A : Set S} (hA : MeasurableSet A) (htop : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) A = ∞) :
    ∀ᵐ ω ∂P, poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l) A = ∞ := by
  have := hB.isProbabilityMeasure
  have h := (iIndepFun_hasLaw_poissonCountingMeasure_apply ν r hB hlaw rfl (fun _ => rfl)
    (κ := Unit) (fun _ => hA) (Subsingleton.pairwise)).1 ()
  simp only [htop, ↓reduceIte] at h
  exact h.ae_eq_of_dirac

/-- If the intensity is an infinite measure, then almost surely there are infinitely many points. -/
theorem ae_infinite_poissonBlocks (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (htop : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) Set.univ = ∞) :
    ∀ᵐ ω ∂P, Infinite {q : ι × ℕ // q.2 < (B q.1 ω).1} := by
  filter_upwards [ae_poissonCountingMeasure_apply_eq_top hB hlaw MeasurableSet.univ htop]
    with ω hω
  rw [poissonCountingMeasure_apply_eq_encard_index _ _ MeasurableSet.univ] at hω
  simpa [Set.encard_eq_top_iff, Set.infinite_univ_iff] using hω

/-- If the image of the intensity under `f` has no atoms, then almost surely `f` takes distinct
values at the points of the Poisson process. -/
theorem ae_injective_poissonBlocks {T : Type*} [MeasurableSpace T] [MeasurableEq T]
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → T} (hf : Measurable f)
    (hna : NullSingletonClass ((Measure.sum fun n => (r n : ℝ≥0∞) • ν n).map f)) :
    ∀ᵐ ω ∂P, Function.Injective
      fun q : {q : ι × ℕ // q.2 < (B q.1 ω).1} => f ((B q.1.1 ω).2 q.1.2) := by
  have : ∀ n, IsProbabilityMeasure ((ν n).map f) := fun _ => inferInstance
  obtain ⟨hC, hClaw⟩ := poissonBlocks_map hB hlaw hf
  filter_upwards [ae_pairwise_ne_poissonBlocks (fun n => (ν n).map f) r hC hClaw
    fun n hn => nullSingletonClass_map_block ν r hf hna hn] with ω hω a b hab
  by_contra hne
  exact hω a.1 b.1 (fun h => hne (Subtype.ext h)) a.2 b.2 hab

end ProbabilityTheory
