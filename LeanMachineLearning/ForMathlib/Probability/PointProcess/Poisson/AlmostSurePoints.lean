/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.ProcessLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RandomMeasureLaw
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.BlockSampling
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Transform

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
  exact ae_ae_of_lintegral_apply_eq (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)
    (fun A hA => by simpa [lintegral_indicator_one hA] using
      lintegral_poissonCountingMeasure ν r hlaw (measurable_one.indicator hA)) hp

/-- Almost surely every point of the Poisson process has a property that holds almost everywhere for
the intensity. The property need not be measurable. -/
theorem ae_forall_poissonBlocks
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {p : S → Prop} (hp : ∀ᵐ s ∂Measure.sum fun n => (r n : ℝ≥0∞) • ν n, p s) :
    ∀ᵐ ω ∂P, ∀ q : {q : ι × ℕ // q.2 < (B q.1 ω).1}, p ((B q.val.1 ω).2 q.val.2) := by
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
  exact ae_apply_lt_top_of_lintegral_apply_eq (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)
    (fun A hA => by simpa [lintegral_indicator_one hA] using
      lintegral_poissonCountingMeasure ν r hlaw (measurable_one.indicator hA)) hA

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
      fun q : {q : ι × ℕ // q.2 < (B q.1 ω).1} => f ((B q.val.1 ω).2 q.val.2) := by
  have : ∀ n, IsProbabilityMeasure ((ν n).map f) := fun _ => inferInstance
  obtain ⟨hC, hClaw⟩ := poissonBlocks_map hB hlaw hf
  filter_upwards [ae_pairwise_ne_poissonBlocks (fun n => (ν n).map f) r hC hClaw
    fun n hn => nullSingletonClass_map_block ν r hf hna hn] with ω hω a b hab
  by_contra hne
  exact hω a.val b.val (fun h => hne (Subtype.ext h)) a.property b.property hab

/-! ### The same properties for a random measure with the law of the Poisson process -/

section ProcessLaw

variable {μ : Measure S} [SFinite μ] {M : Ω → Measure S}

/-- **Campbell's formula** for the Poisson process: `E ∫ f dM = ∫ f dμ`. -/
theorem HasLaw.lintegral_lintegral_poissonProcessLaw (hM : HasLaw M (poissonProcessLaw μ) P)
    {f : S → ℝ≥0∞} (hf : Measurable f) : ∫⁻ ω, ∫⁻ s, f s ∂M ω ∂P = ∫⁻ s, f s ∂μ := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [Subsingleton.elim μ 0, fun ω => Subsingleton.elim (M ω) 0]
  · obtain ⟨ν, r, Q, _, _, hμ, hB, hlaw, h⟩ := exists_poissonBlocks_hasLaw μ
    refine ((hM.identDistrib h).comp (Measure.measurable_lintegral hf)).lintegral_eq.trans ?_
    exact (lintegral_poissonCountingMeasure ν r hlaw hf).trans (by rw [hμ])

/-- Almost surely, a property that holds almost everywhere for the intensity holds almost
everywhere for the Poisson process. -/
theorem HasLaw.ae_ae_poissonProcessLaw (hM : HasLaw M (poissonProcessLaw μ) P) {p : S → Prop}
    (hp : ∀ᵐ s ∂μ, p s) : ∀ᵐ ω ∂P, ∀ᵐ s ∂M ω, p s := by
  exact ae_ae_of_lintegral_apply_eq hM.aemeasurable (fun A hA => by
    simpa [lintegral_indicator_one hA] using
      hM.lintegral_lintegral_poissonProcessLaw (measurable_one.indicator hA)) hp

/-- A set of finite intensity contains finitely many points of the Poisson process, almost
surely. -/
theorem HasLaw.ae_poissonProcessLaw_apply_lt_top (hM : HasLaw M (poissonProcessLaw μ) P)
    {A : Set S} (hA : μ A ≠ ∞) : ∀ᵐ ω ∂P, M ω A < ∞ := by
  exact ae_apply_lt_top_of_lintegral_apply_eq hM.aemeasurable (fun A hA => by
    simpa [lintegral_indicator_one hA] using
      hM.lintegral_lintegral_poissonProcessLaw (measurable_one.indicator hA)) hA

/-- A measurable set of infinite intensity contains infinitely many points of the Poisson process,
almost surely. -/
theorem HasLaw.ae_poissonProcessLaw_apply_eq_top (hM : HasLaw M (poissonProcessLaw μ) P)
    {A : Set S} (hA : MeasurableSet A) (htop : μ A = ∞) : ∀ᵐ ω ∂P, M ω A = ∞ := by
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Set.eq_empty_of_isEmpty A] at htop
  obtain ⟨ν, r, Q, _, _, hμ, hB, hlaw, h⟩ := exists_poissonBlocks_hasLaw μ
  exact (h.identDistrib hM).ae_snd (p := fun N => N A = ∞)
    (measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const)
    (ae_poissonCountingMeasure_apply_eq_top hB hlaw hA (hμ ▸ htop))

end ProcessLaw

end ProbabilityTheory
