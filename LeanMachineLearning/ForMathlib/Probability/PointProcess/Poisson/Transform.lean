/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Basic
public import Mathlib.Probability.Kernel.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Thinning

/-!
# Transformations of Poisson counting measures

Mapping acts pointwise on every Dirac mass. Superposition concatenates independent families of
Poisson blocks. For marking, a block of marked points has the product law of a Poisson horizon
and iid samples from the kernel-coupled measure. The blocks are indexed by any countable type.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι : Type*}

/-- Mapping every point of a counting measure commutes with its block construction.
This deterministic statement does not require the image intensity to be nonatomic: coincident
images are retained with their multiplicity. -/
theorem poissonCountingMeasure_map {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (N : ι → ℕ) (X : ι → ℕ → S) {f : S → T}
    (hf : Measurable f) :
    (poissonCountingMeasure N X).map f = poissonCountingMeasure N (fun n l => f (X n l)) := by
  ext A hA
  rw [Measure.map_apply hf hA, poissonCountingMeasure_apply _ _ (hf hA),
    poissonCountingMeasure_apply _ _ hA]
  refine tsum_congr fun n => Finset.sum_congr rfl fun l _ => ?_
  simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
  rfl

/-- Mapping the intensity of independent blocks commutes with their countable sum. -/
theorem poissonIntensity_map {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (ν : ι → Measure S) (r : ι → ℝ≥0)
    {f : S → T} (hf : Measurable f) :
    (Measure.sum fun n => (r n : ℝ≥0∞) • ν n).map f =
      Measure.sum fun n => (r n : ℝ≥0∞) • (ν n).map f := by
  ext A hA
  simp [Measure.map_apply hf hA, Measure.sum_apply _ hA,
    Measure.sum_apply _ (hf hA), smul_apply]

/-- Applying a measurable map to every sample of independent Poisson blocks gives independent
Poisson blocks with the mapped sample laws. -/
theorem poissonBlocks_map {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} {ν : ι → Measure S} [∀ n, IsProbabilityMeasure (ν n)]
    {r : ι → ℝ≥0} {B : ι → Ω → ℕ × (ℕ → S)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → T} (hf : Measurable f) :
    iIndepFun (fun n ω => ((B n ω).1, fun l => f ((B n ω).2 l))) P ∧
      ∀ n, HasLaw (fun ω => ((B n ω).1, fun l => f ((B n ω).2 l)))
        (Po(r n).prod (Measure.infinitePi fun _ : ℕ => (ν n).map f)) P :=
  ⟨hB.comp (fun _ b => (b.1, fun l => f (b.2 l))) (fun _ => by fun_prop),
    fun n => hasLaw_map_prod_infinitePi (hlaw n) hf⟩

/-- If the image intensity `(∑ rₙ νₙ) ∘ f⁻¹` has no atoms, then every block of positive intensity
has an atomless image law. -/
theorem nullSingletonClass_map_block {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass T]
    (ν : ι → Measure S) (r : ι → ℝ≥0) {f : S → T} (hf : Measurable f)
    (h : NullSingletonClass ((Measure.sum fun n => (r n : ℝ≥0∞) • ν n).map f)) {n : ι}
    (hn : r n ≠ 0) : NullSingletonClass ((ν n).map f) := by
  refine ⟨fun x => ?_⟩
  have hx := h.measure_singleton x
  rw [poissonIntensity_map ν r hf, Measure.sum_apply _ (measurableSet_singleton x)] at hx
  have := (tsum_eq_zero_iff.1 hx) n
  simpa [hn] using this

/-- **Mapping theorem (Panchenko, Theorem 2.1).** For pairwise disjoint measurable sets `A i`, the
counts `f_*M (A i)` of the mapped counting measure are independent, with the law `Po(f_*μ (A i))`,
where `μ = ∑ₙ rₙ νₙ`; if `f_*μ (A i) = ∞`, the count is almost surely infinite. No atomlessness
assumption is needed when points are counted with multiplicity; if one wants a *set* of points
instead, atomlessness gives simplicity separately. -/
theorem poissonProcess_map {Ω S T κ : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {μ : Measure S} (hμ : μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    {f : S → T} (hf : Measurable f)
    {A : κ → Set T} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    (∀ i, HasLaw (fun ω =>
        (poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)).map f (A i))
        (if μ.map f (A i) = ∞ then Measure.dirac ∞ else
          Po((μ.map f (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P) ∧
      iIndepFun (fun i ω =>
        (poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)).map f
          (A i)) P := by
  have : ∀ n, IsProbabilityMeasure ((ν n).map f) := fun _ => inferInstance
  obtain ⟨hCi, hClaw⟩ := poissonBlocks_map hB hlaw hf
  exact iIndepFun_hasLaw_poissonCountingMeasure_apply (fun n => (ν n).map f) r hCi hClaw
    (hμ ▸ poissonIntensity_map ν r hf) (fun _ => poissonCountingMeasure_map _ _ hf) hA hdisj

/-- Superposing block configurations is itself a block configuration, indexed by the pairs of
indices. This identity needs no probabilistic hypotheses. -/
theorem poissonCountingMeasure_superposition {ι' S : Type*} [MeasurableSpace S]
    (N : ι → ι' → ℕ) (X : ι → ι' → ℕ → S) :
    (Measure.sum fun m => poissonCountingMeasure (N m) (X m)) =
      poissonCountingMeasure (fun p : ι × ι' => N p.1 p.2) (fun p l => X p.1 p.2 l) := by
  simp only [poissonCountingMeasure, Measure.sum_sum]

/-- **Superposition theorem (Panchenko, Theorem 2.2), for independent Poisson blocks.** Let the
blocks `B m n` be jointly independent, and let `M m` be the counting measure of the family
`(B m n)ₙ`. For pairwise disjoint measurable sets `A i`, the counts `∑ₘ M m (A i)` are independent
and have the laws `Po(μ (A i))`, where `μ` is the sum of the intensities; if `μ (A i) = ∞`, the
count is almost surely infinite. -/
theorem poissonProcess_superposition {Ω ι' S κ : Type*} [MeasurableSpace Ω] [Countable ι]
    [Countable ι'] [MeasurableSpace S] {P : Measure Ω} (ν : ι → ι' → Measure S)
    [∀ m n, IsProbabilityMeasure (ν m n)] (r : ι → ι' → ℝ≥0)
    {B : ι → ι' → Ω → ℕ × (ℕ → S)} (hB : iIndepFun (fun p : ι × ι' => B p.1 p.2) P)
    (hlaw : ∀ m n, HasLaw (B m n)
      (Po(r m n).prod (Measure.infinitePi fun _ : ℕ => ν m n)) P)
    {μ : Measure S} (hμ : μ = Measure.sum fun m => Measure.sum fun n => (r m n : ℝ≥0∞) • ν m n)
    {A : κ → Set S} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    (∀ i, HasLaw (fun ω =>
        (Measure.sum fun m => poissonCountingMeasure (fun n => (B m n ω).1)
          (fun n l => (B m n ω).2 l)) (A i))
        (if μ (A i) = ∞ then Measure.dirac ∞ else
          Po((μ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P) ∧
      iIndepFun (fun i ω =>
        (Measure.sum fun m => poissonCountingMeasure (fun n => (B m n ω).1)
          (fun n l => (B m n ω).2 l)) (A i)) P :=
  iIndepFun_hasLaw_poissonCountingMeasure_apply (fun p : ι × ι' => ν p.1 p.2) (fun p => r p.1 p.2)
    (M := fun ω => Measure.sum fun m => poissonCountingMeasure (fun n => (B m n ω).1)
      (fun n l => (B m n ω).2 l)) hB (fun p => hlaw p.1 p.2) (by rw [hμ, Measure.sum_sum])
    (fun _ => poissonCountingMeasure_superposition _ _) hA hdisj

/-- **Marking theorem (Panchenko, Theorem 2.3), in block-law form.** Each block has a Poisson
horizon and iid marked pairs with law `νₙ ⊗ₘ K`. In particular this allows a position-dependent
mark kernel, not merely an independent common mark distribution. The marked counting measure has
independent Poisson counts with intensity `μ ⊗ₘ K`, where `μ = ∑ₙ rₙ νₙ`. A count for a set of
infinite intensity is almost surely infinite. -/
theorem poissonProcess_marking {Ω S T κ : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
    (K : Kernel S T) [IsMarkovKernel K]
    {B : ι → Ω → ℕ × (ℕ → S × T)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => (ν n) ⊗ₘ K)) P)
    {μ : Measure S} (hμ : μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    {A : κ → Set (S × T)} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    (∀ i, HasLaw (fun ω => poissonCountingMeasure
        (fun n => (B n ω).1) (fun n l => (B n ω).2 l) (A i))
        (if (μ ⊗ₘ K) (A i) = ∞ then Measure.dirac ∞ else
          Po(((μ ⊗ₘ K) (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P) ∧
      iIndepFun (fun i ω => poissonCountingMeasure
        (fun n => (B n ω).1) (fun n l => (B n ω).2 l) (A i)) P :=
  iIndepFun_hasLaw_poissonCountingMeasure_apply (fun n => ν n ⊗ₘ K) r hB hlaw
    (by simp only [hμ, Measure.compProd_sum_left, Measure.compProd_smul_left])
    (fun _ => rfl) hA hdisj

/-- **Mapping theorem with simplicity.** If the image intensity has no atoms, then almost surely
the mapped counting measure counts the points of the image set `f(Π)` without multiplicity. -/
theorem ae_poissonProcess_map_eq_encard {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableEq T] {P : Measure Ω}
    [Countable ι] (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod
      (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → T} (hf : Measurable f)
    (hnull : NullSingletonClass ((Measure.sum fun n => (r n : ℝ≥0∞) • ν n).map f)) :
    ∀ᵐ ω ∂P, ∀ A : Set T, MeasurableSet A →
      (poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)).map f A =
        (A ∩ {y | ∃ n, ∃ l < (B n ω).1, f ((B n ω).2 l) = y}).encard := by
  have : ∀ n, IsProbabilityMeasure ((ν n).map f) := fun _ => inferInstance
  obtain ⟨hCi, hClaw⟩ := poissonBlocks_map hB hlaw hf
  filter_upwards [ae_poissonCountingMeasure_eq_encard (fun n => (ν n).map f) r hCi hClaw
    (fun n hn => nullSingletonClass_map_block ν r hf hnull hn)] with ω hω A hA
  rw [poissonCountingMeasure_map _ _ hf]
  exact hω A hA

/-- Marking an atomless law with a Markov kernel keeps it atomless. -/
theorem nullSingletonClass_compProd {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass S]
    (ν : Measure S) [SFinite ν] [NullSingletonClass ν] (K : Kernel S T) [IsMarkovKernel K] :
    NullSingletonClass (ν ⊗ₘ K) := by
  refine ⟨fun x => measure_mono_null (t := Prod.fst ⁻¹' {x.1}) ?_ ?_⟩
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    simp [hy]
  · rw [← Measure.fst_apply (measurableSet_singleton x.1), Measure.fst_compProd]
    exact measure_singleton _

/-- **Marking theorem, construction.** Marked Poisson blocks with law `Po(rₙ) ⊗ (νₙ ⊗ₘ K)^{⊗ℕ}`
exist, and forgetting the marks gives unmarked blocks with law `Po(rₙ) ⊗ νₙ^{⊗ℕ}` on the same
probability space. Thus the marks of the Poisson process built from the unmarked blocks are
conditionally independent with laws `K (Xₙₗ, ·)`, as in Panchenko's marking construction. -/
theorem exists_markedPoissonBlocks {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0) (K : Kernel S T)
    [IsMarkovKernel K] :
    ∃ P : Measure (ι → ℕ × (ℕ → S × T)), IsProbabilityMeasure P ∧
      (∀ n, Measurable fun ω : ι → ℕ × (ℕ → S × T) => ω n) ∧
      iIndepFun (fun n (ω : ι → ℕ × (ℕ → S × T)) => ω n) P ∧
      (∀ n, HasLaw (fun ω : ι → ℕ × (ℕ → S × T) => ω n)
        (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n ⊗ₘ K)) P) ∧
      ∀ n, HasLaw (fun ω : ι → ℕ × (ℕ → S × T) => ((ω n).1, fun l => ((ω n).2 l).1))
        (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P := by
  obtain ⟨P, hP, hm, hi, hl⟩ := exists_poissonBlocks (fun n => ν n ⊗ₘ K) r
  refine ⟨P, hP, hm, hi, hl, fun n => ?_⟩
  have := hasLaw_map_prod_infinitePi (hl n) (f := Prod.fst) measurable_fst
  rwa [show (ν n ⊗ₘ K).map Prod.fst = ν n from Measure.fst_compProd _ _] at this

/-- **Marking with simplicity.** If the unmarked block laws of positive intensity have no atoms,
almost surely the marked counting measure counts the points of the marked set `Π*` without
multiplicity. -/
theorem ae_poissonProcess_marking_eq_encard {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableEq (S × T)]
    [MeasurableSingletonClass S] {P : Measure Ω} [Countable ι] (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0) (K : Kernel S T) [IsMarkovKernel K]
    {B : ι → Ω → ℕ × (ℕ → S × T)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => (ν n) ⊗ₘ K)) P)
    (hnull : ∀ n, r n ≠ 0 → NullSingletonClass (ν n)) :
    ∀ᵐ ω ∂P, ∀ A : Set (S × T), MeasurableSet A →
      poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l) A =
        (A ∩ {x | ∃ n, ∃ l < (B n ω).1, (B n ω).2 l = x}).encard :=
  ae_poissonCountingMeasure_eq_encard (fun n => ν n ⊗ₘ K) r hB hlaw fun n hn =>
    have := hnull n hn
    nullSingletonClass_compProd (ν n) K

/-- **Superposition with simplicity.** For atomless positive-rate block laws, the sum of
independent process measures counts points of the union without multiplicity, almost surely. -/
theorem ae_poissonProcess_superposition_eq_encard {Ω ι' S : Type*} [MeasurableSpace Ω]
    [Countable ι] [Countable ι'] [MeasurableSpace S] [MeasurableEq S] {P : Measure Ω}
    (ν : ι → ι' → Measure S) [∀ m n, IsProbabilityMeasure (ν m n)]
    (r : ι → ι' → ℝ≥0) {B : ι → ι' → Ω → ℕ × (ℕ → S)}
    (hB : iIndepFun (fun p : ι × ι' => B p.1 p.2) P)
    (hlaw : ∀ m n, HasLaw (B m n)
      (Po(r m n).prod (Measure.infinitePi fun _ : ℕ => ν m n)) P)
    (hnull : ∀ m n, r m n ≠ 0 → NullSingletonClass (ν m n)) :
    ∀ᵐ ω ∂P, ∀ A : Set S, MeasurableSet A →
      (Measure.sum fun m => poissonCountingMeasure (fun n => (B m n ω).1)
        (fun n l => (B m n ω).2 l)) A =
        (A ∩ {x | ∃ m n, ∃ l < (B m n ω).1, (B m n ω).2 l = x}).encard := by
  filter_upwards [ae_poissonCountingMeasure_eq_encard (fun p : ι × ι' => ν p.1 p.2)
    (fun p => r p.1 p.2) hB (fun p => hlaw p.1 p.2) fun p => hnull p.1 p.2] with ω hω A hA
  rw [poissonCountingMeasure_superposition, hω A hA]
  simp only [Prod.exists]

end ProbabilityTheory
