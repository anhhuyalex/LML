/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Transform
import LeanMachineLearning.ForMathlib.Probability.HasCondDistrib
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Basic
public import Mathlib.Probability.HasCondDistrib
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundProduct
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Poisson blocks: conditional sampling, Campbell's formula and counts of disjoint sets

The conditional i.i.d. law is expressed on the block coordinates, without attempting to
canonically enumerate the points of an arbitrary counting measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- Conditionally on a Poisson block's count, its entire sample sequence is i.i.d.
This is stronger than the assertion concerning only the first `N` points. -/
theorem hasCondDistrib_poissonBlockSamples {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure S) [IsProbabilityMeasure ν] (r : ℝ≥0)
    {B : Ω → ℕ × (ℕ → S)}
    (hB : HasLaw B (Po(r).prod (Measure.infinitePi fun _ : ℕ => ν)) P) :
    HasCondDistrib (fun ω => (B ω).2) (fun ω => (B ω).1)
      (ProbabilityTheory.Kernel.const ℕ (Measure.infinitePi fun _ : ℕ => ν)) P := by
  obtain ⟨hN, hX, hNX⟩ := hB.fst_snd_indepFun_of_prod
  exact (indepFun_iff_hasCondDistrib_const_of_hasLaw hN.aemeasurable hX).1 hNX

/-- The expectation of a sum over the points of a single Poisson block is `r • ∫ f dν`. This is
Campbell's formula for a single compound Poisson block. -/
theorem lintegral_poissonBlock_sampleSum {P : Measure Ω}
    (ν : Measure S) [IsProbabilityMeasure ν] (r : ℝ≥0)
    {B : Ω → ℕ × (ℕ → S)}
    (hlaw : HasLaw B (Po(r).prod (Measure.infinitePi fun _ : ℕ => ν)) P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∑ l ∈ Finset.range (B ω).1, f ((B ω).2 l) ∂P =
      (r : ℝ≥0∞) • ∫⁻ s, f s ∂ν := by
  have hg := measurable_sum_range_block hf
  rw [hlaw.lintegral_comp hg.aemeasurable, lintegral_prod _ hg.aemeasurable]
  have hinner (k : ℕ) :
      (∫⁻ x : ℕ → S, ∑ l ∈ Finset.range k, f (x l) ∂
        Measure.infinitePi fun _ : ℕ => ν) =
        ∑ l ∈ Finset.range k, ∫⁻ s, f s ∂ν := by
    rw [lintegral_finsetSum (Finset.range k)
      (f := fun l (x : ℕ → S) => f (x l))
      (fun l _ => hf.comp (measurable_pi_apply l))]
    congr 1
    ext l
    exact (hasLaw_eval_infinitePi (fun _ : ℕ => ν) l).lintegral_comp hf.aemeasurable
  simp_rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [lintegral_mul_const (∫⁻ s, f s ∂ν) (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)),
    TauCeti.Probability.lintegral_natCast_poissonMeasure]
  rfl

/-- Campbell's formula for a family of independent Poisson blocks. No atomlessness or
independence is needed for this expectation identity once each block law is known. -/
theorem lintegral_poissonCountingMeasure [Countable ι] {P : Measure Ω}
    (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → S)}
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ s, f s ∂poissonCountingMeasure
      (fun n => (B n ω).1) (fun n l => (B n ω).2 l) ∂P =
      ∫⁻ s, f s ∂Measure.sum (fun n => (r n : ℝ≥0∞) • ν n) := by
  simp only [lintegral_poissonCountingMeasure_eq_tsum_sum _ _ hf, lintegral_sum_measure]
  refine (lintegral_tsum fun n => (measurable_sum_range_block hf).comp_aemeasurable
    (hlaw n).aemeasurable).trans (tsum_congr fun n => ?_)
  rw [lintegral_smul_measure]
  exact lintegral_poissonBlock_sampleSum (ν n) (r n) (hlaw n) hf

/-- If the points of block `n` lie in the cell `A n` of a pairwise disjoint family, the counting
measure restricted to that cell is exactly the counting measure of block `n`. -/
theorem poissonCountingMeasure_restrict_partition
    (N : ι → ℕ) (X : ι → ℕ → S) (A : ι → Set S)
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hX : ∀ n l, l < N n → X n l ∈ A n)
    (hA : ∀ n, MeasurableSet (A n)) (n : ι) :
    (poissonCountingMeasure N X).restrict (A n) =
      ∑ l ∈ Finset.range (N n), Measure.dirac (X n l) := by
  ext t ht
  rw [Measure.restrict_apply ht, poissonCountingMeasure_apply N X (ht.inter (hA n)),
    tsum_eq_single n, sum_apply]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hmem := hX n l (Finset.mem_range.mp hl)
    by_cases h : X n l ∈ t <;> simp [Measure.dirac_apply' _ ht, Set.indicator, h, hmem]
  · intro m hmn
    refine Finset.sum_eq_zero fun l hl => ?_
    have hnot : X m l ∉ t ∩ A n := fun h =>
      Set.disjoint_left.mp (hdisj hmn) (hX m l (Finset.mem_range.mp hl)) h.2
    simp [Set.indicator, hnot]

/-- A block construction supported on pairwise disjoint partition cells has exactly its
block horizon as the counting measure of each cell. This deterministic identity is valid
without atomlessness: repeated points are counted with multiplicity. -/
theorem poissonCountingMeasure_partition_apply
    (N : ι → ℕ) (X : ι → ℕ → S) (A : ι → Set S)
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hX : ∀ n l, l < N n → X n l ∈ A n)
    (hA : ∀ n, MeasurableSet (A n)) (n : ι) :
    (poissonCountingMeasure N X) (A n) = (N n : ℝ≥0∞) := by
  rw [← Measure.restrict_apply_univ,
    poissonCountingMeasure_restrict_partition N X A hdisj hX hA n, sum_apply]
  simp

/-- In the independent-block representation, the counts on partition cells have the
prescribed joint Poisson law. The full configuration law is the pushforward of these blocks;
this avoids choosing an enumeration of the atoms of a general random counting measure. -/
theorem hasLaw_partitionBlockCounts [Countable ι] {P : Measure Ω}
    (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → S)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) :
    HasLaw (fun ω n => (B n ω).1) (Measure.infinitePi fun n => Po(r n)) P := by
  have hi : iIndepFun (fun n ω => (B n ω).1) P :=
    hB.comp (fun _ b => b.1) fun _ => measurable_fst
  have hcount : ∀ n, HasLaw (fun ω => (B n ω).1) (Po(r n)) P :=
    fun n => measurePreserving_fst.hasLaw.comp (hlaw n)
  exact hi.hasLaw_infinitePi hcount
    (aemeasurable_pi_iff.2 fun n => (hcount n).aemeasurable)

/-- Counts of partition cells have the joint product-Poisson law when the block samples
are supported in their respective cells. This packages the deterministic evaluation
identity with the independent-block count theorem. -/
theorem hasLaw_poissonCountingMeasure_partition_apply [Countable ι] {P : Measure Ω}
    (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → S)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (A : ι → Set S) (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hsupport : ∀ ω n l, l < (B n ω).1 → (B n ω).2 l ∈ A n) :
    HasLaw (fun ω n => (poissonCountingMeasure (fun m => (B m ω).1)
      (fun m l => (B m ω).2 l)) (A n))
      (Measure.infinitePi fun n => (Po(r n)).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  have heq : (fun ω n => (poissonCountingMeasure (fun m => (B m ω).1)
      (fun m l => (B m ω).2 l)) (A n)) =
      (fun ω n => ((B n ω).1 : ℝ≥0∞)) := by
    funext ω n
    exact poissonCountingMeasure_partition_apply _ _ A hdisj (hsupport ω) hA n
  rw [heq]
  have hcast : HasLaw (fun x : ι → ℕ => fun n => (x n : ℝ≥0∞))
      (Measure.infinitePi fun n => (Po(r n)).map (Nat.cast : ℕ → ℝ≥0∞))
      (Measure.infinitePi fun n => Po(r n)) := by
    have hc : Measurable (Nat.cast : ℕ → ℝ≥0∞) := measurable_of_countable _
    exact ⟨(measurable_pi_iff.2 fun n => hc.comp (measurable_pi_apply n)).aemeasurable,
      Measure.infinitePi_map_pi (μ := fun n => Po(r n)) (fun _ => hc)⟩
  exact hcast.fun_comp (hasLaw_partitionBlockCounts ν r hB hlaw)

/-- Joint law of the evaluations on finitely many disjoint measurable sets: independent
Poisson counts, where a set of infinite intensity carries the point mass at `∞`. The law depends
on the construction only through the intensity `μ = ∑ₙ rₙ νₙ`. -/
theorem hasLaw_poissonCountingMeasure_disjoint [Countable ι] {κ : Type*} [Fintype κ]
    {P : Measure Ω}
    (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → S)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {μ : Measure S} (hμ : μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    {A : κ → Set S} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    HasLaw (fun ω i => (poissonCountingMeasure (fun n => (B n ω).1)
      (fun n l => (B n ω).2 l)) (A i))
      (Measure.pi fun i => if μ (A i) = ∞ then Measure.dirac ∞ else
        (Po((μ (A i)).toNNReal)).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  have := hB.isProbabilityMeasure
  obtain ⟨hlaws, hind⟩ := iIndepFun_hasLaw_poissonCountingMeasure_apply
    ν r hB hlaw hμ (M := fun ω => poissonCountingMeasure
      (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) (fun _ => rfl) hA hdisj
  exact (iIndepFun_iff_hasLaw_pi_pi hlaws).1 hind

end ProbabilityTheory
