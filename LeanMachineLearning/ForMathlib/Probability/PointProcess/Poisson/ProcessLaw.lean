/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RandomMeasureLaw
import LeanMachineLearning.ForMathlib.Probability.Independence.LaplaceTransform
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.BlockSampling
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Laplace
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.RandomMeasure.Determination -- shake: keep
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LaplaceTransformENNReal
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# The law of a Poisson process

For an s-finite measure `μ` on a measurable space `S`, `poissonProcessLaw μ` is the law of the
Poisson process with intensity `μ`, a probability measure on the space of measures on `S`. It is
determined by its Laplace functional `E exp(-∫ f dM) = exp(-∫ (1 - exp(-f)) dμ)`. A random measure
`M` is a Poisson process if `HasLaw M (poissonProcessLaw μ) P`. In this form the standard theorems
do not mention a construction of the process. For a measurable `M` this is the predicate
`TauCeti.Probability.IsPoissonRandomMeasure P M μ` of Tau Ceti, which is defined by the counts.

## Main results

* `ProbabilityTheory.hasLaw_poissonProcessLaw_iff`: the Laplace functional characterizes the law.
* `ProbabilityTheory.hasLaw_poissonProcessLaw_iff_isPoissonRandomMeasure`: comparison with Tau Ceti.
* `ProbabilityTheory.hasLaw_poissonCountingMeasure`: the construction from independent blocks.
* `ProbabilityTheory.hasLaw_poissonProcessLaw_of_counts`: independent Poisson counts on disjoint
  sets characterize the law.
* `ProbabilityTheory.poissonProcessLaw_map`, `ProbabilityTheory.hasLaw_sum_poissonProcessLaw`,
  `ProbabilityTheory.hasLaw_sum_dirac_compProd_marks`: the mapping, superposition and marking
  theorems. The law of a mark can depend on its point; `ProbabilityTheory.hasLaw_sum_dirac_marks`
  is the case of i.i.d. marks.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, 2013], Section 2.1.
* [J. F. C. Kingman, *Poisson Processes*, 1993], Sections 2.2, 2.3, 3.2 and 5.2.
-/

@[expose] public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {S T Ω : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure S} [SFinite μ] {M : Ω → Measure S}

/-- **Poisson blocks with a prescribed s-finite intensity.** Every s-finite measure `μ` on a
nonempty space is `∑ₙ rₙ νₙ` for probability measures `νₙ` and weights `rₙ ∈ ℝ≥0`; with
`exists_poissonBlocks` this gives a Poisson process with intensity `μ`. The s-finite measures are
the largest possible class, since every such sum is s-finite. -/
theorem exists_probabilityMeasure_sum_smul_eq [Nonempty S] (μ : Measure S) [SFinite μ] :
    ∃ (ν : ℕ → Measure S) (r : ℕ → ℝ≥0), (∀ n, IsProbabilityMeasure (ν n)) ∧
      μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n := by
  have h (m : Measure S) [IsFiniteMeasure m] :
      ∃ ν : Measure S, IsProbabilityMeasure ν ∧ m = ((m Set.univ).toNNReal : ℝ≥0∞) • ν := by
    rcases eq_zero_or_neZero m with rfl | _
    · exact ⟨Measure.dirac (Classical.arbitrary S), inferInstance, by simp⟩
    · refine ⟨(m Set.univ)⁻¹ • m, inferInstance, ?_⟩
      rw [ENNReal.coe_toNNReal (measure_ne_top m _), smul_smul,
        ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top m _), one_smul]
  choose ν hν hμ using fun n => h (sfiniteSeq μ n)
  exact ⟨ν, _, hν, (sum_sfiniteSeq μ).symm.trans (congrArg Measure.sum (funext hμ))⟩

/-- For every s-finite measure `μ` there is a random measure with the Laplace functional of the
Poisson process with intensity `μ`. -/
theorem exists_isProbabilityMeasure_laplace_poissonProcess (μ : Measure S) [SFinite μ] :
    ∃ Λ : Measure (Measure S), IsProbabilityMeasure Λ ∧ ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ M, EReal.exp (-((∫⁻ s, f s ∂M : ℝ≥0∞) : EReal)) ∂Λ =
        EReal.exp (-((∫⁻ s, (1 - EReal.exp (-(f s : EReal))) ∂μ : ℝ≥0∞) : EReal)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨Measure.dirac 0, inferInstance, fun f hf => by
      rw [lintegral_dirac' _ (EReal.measurable_exp_neg_coe_comp (Measure.measurable_lintegral hf)),
        Subsingleton.elim μ 0]
      simp⟩
  · obtain ⟨ν, r, _, hμ⟩ := exists_probabilityMeasure_sum_smul_eq μ
    obtain ⟨P, hP, hm, hB, hlaw⟩ := exists_poissonBlocks ν r
    have hc := measurable_poissonCountingMeasure_comp hm
    refine ⟨_, (Measure.isProbabilityMeasure_map_iff (μ := P) hc.aemeasurable).2 hP,
      fun f hf => ?_⟩
    rw [lintegral_map (EReal.measurable_exp_neg_coe_comp (Measure.measurable_lintegral hf)) hc,
      lintegral_exp_neg_lintegral_poissonCountingMeasure hB hlaw hf, hμ]

/-- **The law of the Poisson process** with an s-finite intensity `μ`, as a probability measure on
the space of measures on `S`. It is the only probability measure with the Laplace functional
`E exp(-∫ f dM) = exp(-∫ (1 - exp(-f)) dμ)`. If `μ` is not s-finite, the value is `0`. -/
noncomputable def poissonProcessLaw (μ : Measure S) : Measure (Measure S) :=
  open Classical in
  if _ : SFinite μ then (exists_isProbabilityMeasure_laplace_poissonProcess μ).choose else 0

private lemma poissonProcessLaw_spec : IsProbabilityMeasure (poissonProcessLaw μ) ∧
    ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ M, EReal.exp (-((∫⁻ s, f s ∂M : ℝ≥0∞) : EReal)) ∂poissonProcessLaw μ =
        EReal.exp (-((∫⁻ s, (1 - EReal.exp (-(f s : EReal))) ∂μ : ℝ≥0∞) : EReal)) := by
  rw [poissonProcessLaw, dite_eq_left ‹SFinite μ›]
  exact (exists_isProbabilityMeasure_laplace_poissonProcess μ).choose_spec

instance isProbabilityMeasure_poissonProcessLaw : IsProbabilityMeasure (poissonProcessLaw μ) :=
  poissonProcessLaw_spec.1

/-- **The Laplace functional of the Poisson process.** -/
theorem lintegral_exp_neg_lintegral_poissonProcessLaw {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ M, EReal.exp (-((∫⁻ s, f s ∂M : ℝ≥0∞) : EReal)) ∂poissonProcessLaw μ =
      EReal.exp (-((∫⁻ s, (1 - EReal.exp (-(f s : EReal))) ∂μ : ℝ≥0∞) : EReal)) :=
  poissonProcessLaw_spec.2 f hf

/-- **The Laplace functional characterizes the Poisson process.** -/
theorem hasLaw_poissonProcessLaw_iff [IsProbabilityMeasure P] (hM : AEMeasurable M P) :
    HasLaw M (poissonProcessLaw μ) P ↔ ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ ω, EReal.exp (-((∫⁻ s, f s ∂M ω : ℝ≥0∞) : EReal)) ∂P =
        EReal.exp (-((∫⁻ s, (1 - EReal.exp (-(f s : EReal))) ∂μ : ℝ≥0∞) : EReal)) := by
  have hm {f : S → ℝ≥0∞} (hf : Measurable f) : Measurable fun M : Measure S =>
      EReal.exp (-((∫⁻ s, f s ∂M : ℝ≥0∞) : EReal)) :=
    EReal.measurable_exp_neg_coe_comp (Measure.measurable_lintegral hf)
  refine ⟨fun h f hf => ?_, fun h => ⟨hM, ?_⟩⟩
  · rw [h.lintegral_comp (hm hf).aemeasurable, lintegral_exp_neg_lintegral_poissonProcessLaw hf]
  · refine (Measure.map_eq_of_laplaceFunctional_eq (Q := poissonProcessLaw μ) hM aemeasurable_id
      fun f hf => ?_).trans Measure.map_id
    simp only [Measure.laplaceFunctional_def, ENNReal.coe_expNeg, id_eq]
    rw [h f hf, lintegral_exp_neg_lintegral_poissonProcessLaw hf]

/-- A measurable random measure has the law of the Poisson process with intensity `μ` if and only if
it is a Poisson random measure in the sense of Tau Ceti: the counts of disjoint sets are independent
Poisson variables. -/
theorem hasLaw_poissonProcessLaw_iff_isPoissonRandomMeasure [IsProbabilityMeasure P]
    (hM : Measurable M) : HasLaw M (poissonProcessLaw μ) P ↔ IsPoissonRandomMeasure P M μ := by
  rw [hasLaw_poissonProcessLaw_iff hM.aemeasurable]
  simp only [← ENNReal.coe_expNeg, ← Measure.laplaceFunctional_def]
  exact ⟨isPoissonRandomMeasure_of_laplaceFunctional hM,
    fun h f hf => h.laplaceFunctional_eq_expNeg hf⟩

/-- **Void probabilities.** A Poisson process with intensity `μ` has no point in a measurable set
`A` with probability `exp (-μ A)`. -/
theorem HasLaw.measure_eq_zero_poissonProcessLaw (hM : HasLaw M (poissonProcessLaw μ) P)
    {A : Set S} (hA : MeasurableSet A) :
    P {ω | M ω A = 0} = EReal.exp (-(μ A : EReal)) := by
  have h := ((hasLaw_poissonProcessLaw_iff_isPoissonRandomMeasure measurable_id).1
    (HasLaw.id (μ := poissonProcessLaw μ))).measure_apply_eq_zero_eq_expNeg hA
  rw [← ENNReal.coe_expNeg, ← h, ← hM.map_eq]
  exact (Measure.map_apply_of_aemeasurable hM.aemeasurable
    (Measure.measurable_coe hA (measurableSet_singleton 0))).symm

/-- **The block construction gives the Poisson process.** The counting measure of independent
blocks has the law of the Poisson process with intensity `∑ₙ rₙ νₙ`. So the law does not depend on
the blocks (Panchenko, Theorem 2.4). -/
theorem hasLaw_poissonCountingMeasure {ι : Type*} [Countable ι] {ν : ι → Measure S}
    [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0} {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n) :
    HasLaw (fun ω => poissonCountingMeasure (fun n => (B n ω).1) fun n l => (B n ω).2 l)
      (poissonProcessLaw μ) P := by
  have := hB.isProbabilityMeasure
  refine (hasLaw_poissonProcessLaw_iff (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)).2
    fun f hf => ?_
  rw [lintegral_exp_neg_lintegral_poissonCountingMeasure hB hlaw hf, hμ]

/-- **Mapping theorem.** The image of a Poisson process under a measurable map is a Poisson process,
whose intensity is the image of the intensity. The map need not be injective, because points are
counted with multiplicity. -/
theorem poissonProcessLaw_map {f : S → T} (hf : Measurable f) :
    (poissonProcessLaw μ).map (Measure.map f) = poissonProcessLaw (μ.map f) := by
  refine (hasLaw_poissonProcessLaw_iff (Measure.measurable_map f hf).aemeasurable).2
    (fun g hg => ?_) |>.map_eq
  simp only [lintegral_map hg hf]
  rw [lintegral_map (f := fun x => 1 - EReal.exp (-(g x : EReal)))
    (measurable_const.sub (EReal.measurable_exp_neg_coe_comp hg)) hf]
  exact lintegral_exp_neg_lintegral_poissonProcessLaw (hg.comp hf)

/-- On a nonempty space, every Poisson process is the counting measure of independent blocks. -/
theorem exists_poissonBlocks_hasLaw [Nonempty S] (μ : Measure S) [SFinite μ] :
    ∃ (ν : ℕ → Measure S) (r : ℕ → ℝ≥0) (P : Measure (ℕ → ℕ × (ℕ → S))),
      (∀ n, IsProbabilityMeasure (ν n)) ∧ IsProbabilityMeasure P ∧
      (μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n) ∧ iIndepFun (fun n ω => ω n) P ∧
      (∀ n, HasLaw (fun ω => ω n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) ∧
      HasLaw (fun ω => poissonCountingMeasure (fun n => (ω n).1) fun n l => (ω n).2 l)
        (poissonProcessLaw μ) P := by
  obtain ⟨ν, r, hν, hμ⟩ := exists_probabilityMeasure_sum_smul_eq μ
  obtain ⟨P, hP, -, hB, hlaw⟩ := exists_poissonBlocks ν r
  exact ⟨ν, r, P, hν, hP, hμ, hB, hlaw, hasLaw_poissonCountingMeasure hB hlaw hμ⟩

/-- **Equivalence of constructions (Panchenko, Theorem 2.4).** Two constructions from independent
blocks with the same intensity give counting measures with the same law, even if the decompositions
into blocks differ. -/
theorem identDistrib_poissonCountingMeasure_of_intensity_eq {ι ι' Ω Ω' : Type*} [Countable ι]
    [Countable ι'] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {ν : ι → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0}
    {ν' : ι' → Measure S} [∀ n, IsProbabilityMeasure (ν' n)] {r' : ι' → ℝ≥0}
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {B' : ι' → Ω' → ℕ × (ℕ → S)} (hB' : iIndepFun B' Q)
    (hlaw' : ∀ n, HasLaw (B' n) (Po(r' n).prod (Measure.infinitePi fun _ : ℕ => ν' n)) Q)
    (hμ : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) =
      Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n) :
    IdentDistrib (fun ω => poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
      (fun ω => poissonCountingMeasure (fun n => (B' n ω).1) (fun n l => (B' n ω).2 l)) P Q :=
  (hasLaw_poissonCountingMeasure hB hlaw rfl).identDistrib
    (hasLaw_poissonCountingMeasure hB' hlaw' hμ)

/-- **Mapping theorem for two block constructions.** Let `f` map the intensity `∑ₙ rₙ νₙ` of one
Poisson process to the intensity `∑ₘ r'ₘ ν'ₘ` of another. Then the image of the first counting
measure under `f` has the law of the second counting measure. -/
theorem identDistrib_map_poissonCountingMeasure {ι ι' Ω Ω' T : Type*} [Countable ι]
    [Countable ι'] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace T] {P : Measure Ω}
    {Q : Measure Ω'} {ν : ι → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0}
    {ν' : ι' → Measure T} [∀ n, IsProbabilityMeasure (ν' n)] {r' : ι' → ℝ≥0}
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {B' : ι' → Ω' → ℕ × (ℕ → T)} (hB' : iIndepFun B' Q)
    (hlaw' : ∀ n, HasLaw (B' n) (Po(r' n).prod (Measure.infinitePi fun _ : ℕ => ν' n)) Q)
    {f : S → T} (hf : Measurable f)
    (hμ : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n).map f =
      Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n) :
    IdentDistrib
      (fun ω => (poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)).map f)
      (fun ω => poissonCountingMeasure (fun n => (B' n ω).1) (fun n l => (B' n ω).2 l)) P Q :=
  (HasLaw.comp ⟨(Measure.measurable_map f hf).aemeasurable, poissonProcessLaw_map hf⟩
    (hasLaw_poissonCountingMeasure hB hlaw rfl)).identDistrib
    (hasLaw_poissonCountingMeasure hB' hlaw' hμ)

/-- **A random measure with independent Poisson counts is a Poisson process.** The hypotheses are
that the count `M A` has the law `Po(μ A)` (the point mass at `∞` if `μ A = ∞`), and that the counts
of finitely many disjoint sets are independent. -/
theorem hasLaw_poissonProcessLaw_of_counts (hM : Measurable M)
    (hcount : ∀ A, MeasurableSet A → HasLaw (fun ω => M ω A) (if μ A = ∞ then Measure.dirac ∞ else
      Po((μ A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P)
    (hind : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → iIndepFun (fun i ω => M ω (A i)) P) :
    HasLaw M (poissonProcessLaw μ) P := by
  have h : IsPoissonRandomMeasure P M μ := isPoissonRandomMeasure_iff.2 ⟨hM,
    fun n A hA hd => ⟨hind n A (fun i => (hA i).1) hd, fun i => by
      simpa only [(hA i).2.ne, ite_false] using hcount (A i) (hA i).1⟩,
    fun A hA hμ => by
      have h := hcount A hA
      rw [ite_eq_left hμ] at h
      exact h.ae_eq_of_dirac⟩
  have := h.isProbabilityMeasure
  exact (hasLaw_poissonProcessLaw_iff_isPoissonRandomMeasure hM).2 h

/-- **Superposition theorem.** The sum of a countable family of independent Poisson processes is a
Poisson process, whose intensity is the sum of the intensities. -/
theorem hasLaw_sum_poissonProcessLaw {κ : Type*} [Countable κ] {μ : κ → Measure S}
    [∀ k, SFinite (μ k)] {M : κ → Ω → Measure S} (hM : iIndepFun M P)
    (hlaw : ∀ k, HasLaw (M k) (poissonProcessLaw (μ k)) P) :
    HasLaw (fun ω => Measure.sum fun k => M k ω) (poissonProcessLaw (Measure.sum μ)) P := by
  have := hM.isProbabilityMeasure
  have hm : AEMeasurable (fun ω => Measure.sum fun k => M k ω) P :=
    Measure.measurable_sum.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun k => (hlaw k).aemeasurable)
  refine (hasLaw_poissonProcessLaw_iff hm).2 fun f hf => ?_
  simp only [lintegral_sum_measure]
  exact (hM.comp _ fun _ => Measure.measurable_lintegral hf).lintegral_exp_neg_tsum
    (fun k => (Measure.measurable_lintegral hf).comp_aemeasurable (hlaw k).aemeasurable)
    fun k => (hasLaw_poissonProcessLaw_iff (hlaw k).aemeasurable).1 (hlaw k) f hf

/-- **Marking theorem for an enumerated process, with marks that depend on the points.** Let the
counting measure of the random points `ξ a`, `a ∈ α`, be a Poisson process with intensity `μ`. Given
the points, let the marks `Y a` be independent, with the law `κ (ξ a)`. Then the points `(ξ a, Y a)`
are a Poisson process with intensity `μ ⊗ₘ κ`. The enumeration is arbitrary and can depend on the
points; for example, it can be the decreasing order on the line. -/
theorem hasLaw_sum_dirac_compProd_marks {α : Type*} [Countable α] {ξ : Ω → α → S} {Y : Ω → α → T}
    (hξm : AEMeasurable ξ P)
    (hξ : HasLaw (fun ω => Measure.sum fun a => Measure.dirac (ξ ω a)) (poissonProcessLaw μ) P)
    {κ : Kernel S T} [IsMarkovKernel κ] {K : Kernel (α → S) (α → T)} [IsMarkovKernel K]
    (hK : ∀ x, K x = Measure.infinitePi fun a => κ (x a))
    (hY : HasLaw (fun ω => (ξ ω, Y ω)) (P.map ξ ⊗ₘ K) P) :
    HasLaw (fun ω => Measure.sum fun a => Measure.dirac (ξ ω a, Y ω a))
      (poissonProcessLaw (μ ⊗ₘ κ)) P := by
  have := hξ.isProbabilityMeasure
  have hzip : Measurable fun z : (α → S) × (α → T) =>
      Measure.sum fun a => Measure.dirac (z.1 a, z.2 a) :=
    TauCeti.MeasureTheory.measurable_sum_dirac.comp (by fun_prop)
  refine (hasLaw_poissonProcessLaw_iff (hzip.comp_aemeasurable hY.aemeasurable)).2 fun F hF => ?_
  simp only [Function.comp_def, lintegral_sum_measure, lintegral_dirac' _ hF]
  -- integrate over the marks first
  let g : S → ℝ≥0∞ := fun x =>
    (-ENNReal.log (∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂κ x)).toENNReal
  have hle : ∀ x, ∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂κ x ≤ 1 := fun x =>
    (lintegral_mono fun y => EReal.exp_neg_coe_le_one _).trans (by simp)
  have hg : ∀ x, ∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂κ x = EReal.exp (-(g x : EReal)) := by
    intro x
    rw [EReal.coe_toENNReal (EReal.neg_nonneg.2 (ENNReal.log_le_zero_iff.2 (hle x))), neg_neg,
      ENNReal.exp_log]
  have hgm : Measurable g := (EReal.measurable_exp_neg_coe_comp
    hF).lintegral_kernel_prod_right'.ennreal_log.neg.ereal_toENNReal
  have hinner (x : α → S) : ∫⁻ y, EReal.exp (-((∑' a, F (x a, y a) : ℝ≥0∞) : EReal)) ∂K x =
      EReal.exp (-((∑' a, g (x a) : ℝ≥0∞) : EReal)) := by
    have hFx : ∀ a, Measurable fun t => F (x a, t) := fun a => hF.comp measurable_prodMk_left
    rw [hK]
    refine (iIndepFun_infinitePi (P := fun a : α => κ (x a)) (X := fun a t => F (x a, t))
      hFx).lintegral_exp_neg_tsum
      (fun a => ((hFx a).comp (measurable_pi_apply a)).aemeasurable) fun a => ?_
    rw [← hg]
    exact (hasLaw_eval_infinitePi (fun a : α => κ (x a)) a).lintegral_comp
      (EReal.measurable_exp_neg_coe_comp (hFx a)).aemeasurable
  have hH : Measurable fun z : (α → S) × (α → T) =>
      EReal.exp (-((∑' a, F (z.1 a, z.2 a) : ℝ≥0∞) : EReal)) :=
    EReal.measurable_exp_neg_coe_comp (Measurable.tsum fun a => hF.comp (by fun_prop))
  calc ∫⁻ ω, EReal.exp (-((∑' a, F (ξ ω a, Y ω a) : ℝ≥0∞) : EReal)) ∂P
      = ∫⁻ ω, EReal.exp (-((∑' a, g (ξ ω a) : ℝ≥0∞) : EReal)) ∂P := by
        rw [hY.lintegral_comp hH.aemeasurable, Measure.lintegral_compProd hH,
          lintegral_map' hH.lintegral_kernel_prod_right'.aemeasurable hξm]
        exact lintegral_congr fun ω => hinner _
    _ = ∫⁻ ω, EReal.exp (-((∫⁻ s, g s ∂(Measure.sum fun a => Measure.dirac (ξ ω a)) : ℝ≥0∞) :
          EReal)) ∂P := by
        simp_rw [lintegral_sum_measure, lintegral_dirac' _ hgm]
    _ = _ := by
        rw [(hasLaw_poissonProcessLaw_iff hξ.aemeasurable).1 hξ g hgm,
          Measure.lintegral_compProd (f := fun z => 1 - EReal.exp (-(F z : EReal)))
            (measurable_const.sub (EReal.measurable_exp_neg_coe_comp hF))]
        refine congrArg (fun x : ℝ≥0∞ => EReal.exp (-(x : EReal))) (lintegral_congr fun x => ?_)
        have hx : Measurable fun y => F (x, y) := hF.comp measurable_prodMk_left
        rw [lintegral_sub (EReal.measurable_exp_neg_coe_comp hx)
          ((hle x).trans_lt ENNReal.one_lt_top).ne
          (ae_of_all _ fun y => EReal.exp_neg_coe_le_one _), hg]
        simp

/-- **Marking theorem for an enumerated process.** The case of i.i.d. marks `Y a` with law `τ`,
independent of the points. Then the points `(ξ a, Y a)` are a Poisson process with intensity
`μ ⊗ τ`. -/
theorem hasLaw_sum_dirac_marks {α : Type*} [Countable α] {ξ : Ω → α → S} {Y : Ω → α → T}
    (hξm : AEMeasurable ξ P)
    (hξ : HasLaw (fun ω => Measure.sum fun a => Measure.dirac (ξ ω a)) (poissonProcessLaw μ) P)
    {τ : Measure T} [IsProbabilityMeasure τ] (hY : HasLaw Y (Measure.infinitePi fun _ => τ) P)
    (hξY : IndepFun ξ Y P) :
    HasLaw (fun ω => Measure.sum fun a => Measure.dirac (ξ ω a, Y ω a))
      (poissonProcessLaw (μ.prod τ)) P := by
  have := hξ.isProbabilityMeasure
  rw [← Measure.compProd_const]
  refine hasLaw_sum_dirac_compProd_marks hξm hξ
    (K := Kernel.const _ (Measure.infinitePi fun _ : α => τ)) (fun _ => rfl) ?_
  rw [Measure.compProd_const]
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hξm) hY).1 hξY

end ProbabilityTheory
