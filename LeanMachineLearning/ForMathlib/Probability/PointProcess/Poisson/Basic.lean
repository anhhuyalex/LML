/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Thinning
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CountableSumLaw
import LeanMachineLearning.ForMathlib.Probability.Independence.Nonatomic
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
import LeanMachineLearning.ForMathlib.Probability.HasLaw

/-!
# Poisson point processes: existence theorem (Panchenko, Theorem 2.5)

Following Panchenko, a Poisson process with mean measure `μ = ∑ₙ rₙ νₙ` is built from independent
blocks `Bₙ = (Nₙ, (Xₙₗ)ₗ)`: `Nₙ ~ Po(rₙ)` points sampled i.i.d. from the probability measure
`νₙ`. The point configuration is represented by its counting measure
`poissonCountingMeasure`, so overlapping atoms are counted with multiplicity.

The theorems are stated for an arbitrary probability space carrying independent blocks with the
prescribed laws, rather than for one canonical product space; `exists_poissonBlocks` shows that
such blocks exist. The blocks are indexed by any countable type `ι`; a superposition of processes
is then the case of a product index type. The blocks only need the prescribed laws, so they are
almost everywhere measurable, and the probability space is not assumed to have mass one, because
this follows from the laws.

## Main declarations

* `ProbabilityTheory.poissonCountingMeasure`: the counting measure of the first `N n` points of each
  block.
* `ProbabilityTheory.iIndepFun_hasLaw_poissonCountingMeasure_apply`: the counts of disjoint
  measurable sets are independent, and `M(A)` is `Po(μ A)`, or infinite if `μ A = ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι S : Type*} [MeasurableSpace S]

/-- The counting measure of the first `N n` points of each block. This definition is deterministic:
probability is imposed by a law on the block coordinates. -/
noncomputable def poissonCountingMeasure (N : ι → ℕ) (X : ι → ℕ → S) : Measure S :=
  Measure.sum fun n => ∑ l ∈ Finset.range (N n), Measure.dirac (X n l)

/-- The counting measure is measurable as a function of all the block coordinates, for the
Giry measurable structure on measures. -/
theorem measurable_poissonCountingMeasure [Countable ι] :
    Measurable fun q : (n : ι) → ℕ × (ℕ → S) =>
      poissonCountingMeasure (fun n => (q n).1) (fun n l => (q n).2 l) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [poissonCountingMeasure, Measure.sum_apply _ hs]
  apply Measurable.tsum
  intro n
  have hblock : Measurable fun q : ℕ × (ℕ → S) =>
      (∑ l ∈ Finset.range q.1, Measure.dirac (q.2 l)) s := by
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact measurable_sum_range_block ((Measure.measurable_coe hs).comp Measure.measurable_dirac)
  exact hblock.comp (measurable_pi_apply n)

/-- The counting measure of measurable random blocks is a measurable random measure. -/
theorem measurable_poissonCountingMeasure_comp [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    {B : ι → Ω → ℕ × (ℕ → S)} (hBm : ∀ n, Measurable (B n)) :
    Measurable fun ω => poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l) :=
  measurable_poissonCountingMeasure.comp (measurable_pi_iff.2 hBm)

/-- The counting measure of blocks with the prescribed laws is an almost everywhere measurable
random measure. -/
theorem aemeasurable_poissonCountingMeasure_of_hasLaw [Countable ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ν : ι → Measure S} {r : ι → ℝ≥0}
    {B : ι → Ω → ℕ × (ℕ → S)}
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) :
    AEMeasurable (fun ω => poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
      P :=
  measurable_poissonCountingMeasure.comp_aemeasurable
    (f := fun ω n => B n ω) (aemeasurable_pi_iff.2 fun n => (hlaw n).aemeasurable)

/-- Evaluation of the counting measure on a measurable set is the sum of the numbers of
sampled points in that set, counted with multiplicity. -/
theorem poissonCountingMeasure_apply (N : ι → ℕ) (X : ι → ℕ → S)
    {A : Set S} (hA : MeasurableSet A) :
    poissonCountingMeasure N X A =
      ∑' n, ∑ l ∈ Finset.range (N n), A.indicator 1 (X n l) := by
  simp only [poissonCountingMeasure, Measure.sum_apply _ hA, FunLike.coe_sum,
    Finset.sum_apply, Measure.dirac_apply' _ hA]

/-- The counting measure is the sum of Dirac masses at the sampled points `X n l`, `l < N n`,
indexed by the countable set of these pairs `(n, l)`. -/
theorem poissonCountingMeasure_eq_sum_dirac (N : ι → ℕ) (X : ι → ℕ → S) :
    poissonCountingMeasure N X =
      Measure.sum fun q : {q : ι × ℕ // q.2 < N q.1} => Measure.dirac (X q.val.1 q.val.2) := by
  ext s hs
  rw [poissonCountingMeasure_apply N X hs, Measure.sum_apply _ hs]
  simp only [Measure.dirac_apply' _ hs]
  refine Eq.trans ?_ (tsum_subtype {q : ι × ℕ | q.2 < N q.1}
    (fun q => s.indicator (1 : S → ℝ≥0∞) (X q.1 q.2))).symm
  rw [tsum_prod']
  refine tsum_congr fun n => ?_
  rw [tsum_eq_sum (s := Finset.range (N n))]
  · refine Finset.sum_congr rfl fun l hl => ?_
    simp [Set.indicator, Finset.mem_range.1 hl]
  · intro l hl
    simp [Set.indicator, Finset.mem_range.not.1 hl]

/-- Integrating against the counting measure sums over the sampled points. -/
theorem lintegral_poissonCountingMeasure_eq_tsum (N : ι → ℕ) (X : ι → ℕ → S) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂poissonCountingMeasure N X =
      ∑' q : {q : ι × ℕ // q.2 < N q.1}, f (X q.val.1 q.val.2) := by
  rw [poissonCountingMeasure_eq_sum_dirac, lintegral_sum_measure]
  exact tsum_congr fun q => lintegral_dirac' _ hf

/-- Integrating against the counting measure sums over the blocks and, in each block, over its
sampled points. -/
theorem lintegral_poissonCountingMeasure_eq_tsum_sum (N : ι → ℕ) (X : ι → ℕ → S) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂poissonCountingMeasure N X = ∑' n, ∑ l ∈ Finset.range (N n), f (X n l) := by
  simp only [poissonCountingMeasure, lintegral_sum_measure, lintegral_finsetSum_measure,
    lintegral_dirac' _ hf]

/-- The counting measure of a measurable set is the number of sampled points `(n, l)`, `l < N n`,
lying in it, counted with multiplicity. -/
theorem poissonCountingMeasure_apply_eq_encard_index (N : ι → ℕ) (X : ι → ℕ → S) {A : Set S}
    (hA : MeasurableSet A) :
    poissonCountingMeasure N X A =
      {q : {q : ι × ℕ // q.2 < N q.1} | X q.val.1 q.val.2 ∈ A}.encard := by
  rw [poissonCountingMeasure_eq_sum_dirac, Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA]
  rw [← ENNReal.tsum_set_one, tsum_subtype {q : {q : ι × ℕ // q.2 < N q.1} | X q.val.1 q.val.2 ∈ A}
    (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun q => ?_
  simp [Set.indicator]

/-- The counting measure of a measurable set is a natural number or `∞`. -/
theorem poissonCountingMeasure_apply_eq_top_or_natCast (N : ι → ℕ) (X : ι → ℕ → S) {A : Set S}
    (hA : MeasurableSet A) :
    poissonCountingMeasure N X A = ⊤ ∨ ∃ m : ℕ, poissonCountingMeasure N X A = m := by
  rw [poissonCountingMeasure_apply_eq_encard_index N X hA]
  generalize Set.encard _ = e
  induction e using ENat.recTopCoe with
  | top => exact Or.inl rfl
  | coe m => exact Or.inr ⟨m, rfl⟩

/-- If the points `X n l`, `l < N n`, are pairwise distinct, the counting measure of a measurable
set is the cardinality of the set of these points lying in it. -/
theorem poissonCountingMeasure_apply_eq_encard (N : ι → ℕ) (X : ι → ℕ → S)
    (hinj : ∀ a b : ι × ℕ, a ≠ b → a.2 < N a.1 → b.2 < N b.1 → X a.1 a.2 ≠ X b.1 b.2)
    {A : Set S}
    (hA : MeasurableSet A) :
    poissonCountingMeasure N X A =
      (A ∩ {x | ∃ n, ∃ l < N n, X n l = x}).encard := by
  have h2 : (fun q : {q : ι × ℕ // q.2 < N q.1} => X q.val.1 q.val.2) ''
      {q | X q.val.1 q.val.2 ∈ A} = A ∩ {x | ∃ n, ∃ l < N n, X n l = x} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.val.1, q.val.2, q.property, rfl⟩
    · rintro ⟨hx, n, l, hl, rfl⟩
      exact ⟨⟨(n, l), hl⟩, hx, rfl⟩
  have hinj' : Set.InjOn (fun q : {q : ι × ℕ // q.2 < N q.1} => X q.val.1 q.val.2)
      {q | X q.val.1 q.val.2 ∈ A} := fun a _ b _ hab =>
    Subtype.ext (by_contra fun hne => hinj a.val b.val hne a.property b.property hab)
  rw [poissonCountingMeasure_apply_eq_encard_index N X hA, ← h2, hinj'.encard_image]

omit [MeasurableSpace S] in
/-- Sorting the points of `S` into the disjoint sets `A i`, with one extra category for the
complement. -/
private noncomputable def cellOf {κ : Type*} (A : κ → Set S) (x : S) : Option κ :=
  open Classical in if h : ∃ i, x ∈ A i then some h.choose else none

omit [MeasurableSpace S] in
/-- The defining formula of `cellOf`, for rewriting. -/
private theorem cellOf_def {κ : Type*} (A : κ → Set S) (x : S) :
    cellOf A x =
      open Classical in if h : ∃ i, x ∈ A i then some h.choose else none := rfl

omit [MeasurableSpace S] in
private lemma cellOf_eq_some_iff {κ : Type*} {A : κ → Set S}
    (hdisj : Pairwise (Function.onFun Disjoint A)) (x : S) (i : κ) :
    cellOf A x = some i ↔ x ∈ A i := by
  simp only [cellOf_def]
  constructor
  · intro h
    by_cases hx : ∃ j, x ∈ A j
    · simp only [hx, ↓reduceDIte, Option.some.injEq] at h
      exact h ▸ hx.choose_spec
    · simp [hx] at h
  · intro hi
    have hx : ∃ j, x ∈ A j := ⟨i, hi⟩
    simp only [hx, ↓reduceDIte, Option.some.injEq]
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) hx.choose_spec hi

private lemma measurable_cellOf {κ : Type*} [Finite κ] {A : κ → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Function.onFun Disjoint A)) :
    @Measurable S (Option κ) _ ⊤ (cellOf A) := by
  have := Fintype.ofFinite κ
  let _ : MeasurableSpace (Option κ) := ⊤
  have : MeasurableSingletonClass (Option κ) := ⟨fun _ => trivial⟩
  refine measurable_to_countable' fun o => ?_
  rcases o with _ | i
  · have : cellOf A ⁻¹' {none} = (⋃ i, A i)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      constructor
      · intro h i hi
        have := (cellOf_eq_some_iff hdisj x i).2 hi
        simp_all
      · intro h
        by_contra hne
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hne
        exact h i ((cellOf_eq_some_iff hdisj x i).1 hi)
    rw [this]
    exact (MeasurableSet.iUnion hA).compl
  · have : cellOf A ⁻¹' {some i} = A i := by
      ext x; simpa using cellOf_eq_some_iff hdisj x i
    rw [this]; exact hA i

open Classical in
omit [MeasurableSpace S] in
/-- The number of the first `N` points that fall in the cell `o`. -/
private lemma indicator_cell_count {κ : Type*} {A : κ → Set S}
    (hdisj : Pairwise (Function.onFun Disjoint A)) (N : ℕ) (X : ℕ → S) (i : κ) :
    (∑ l ∈ Finset.range N, (A i).indicator (1 : S → ℝ≥0∞) (X l)) =
      ((∑ l ∈ Finset.range N, if cellOf A (X l) = some i then 1 else 0 : ℕ) : ℝ≥0∞) := by
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : X l ∈ A i
  · simp [h, (cellOf_eq_some_iff hdisj _ i).2 h]
  · simp [h, mt (cellOf_eq_some_iff hdisj _ i).1 h]

/-- Sort the points of independent Poisson blocks into finitely many categories. The numbers of the
points of the category `o` in the block `n` are independent for all pairs `(n, o)`, and they are
Poisson variables. -/
private theorem iIndepFun_hasLaw_categoryCounts {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {ν : ι → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0} {B : ι → Ω → ℕ × (ℕ → S)}
    (hBm : ∀ n, Measurable (B n)) (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {c : S → κ} (hc : Measurable c) :
    (∀ n o, HasLaw (fun ω => ∑ l ∈ Finset.range (B n ω).1, if c ((B n ω).2 l) = o then 1 else 0)
      Po(r n * (ν n (c ⁻¹' {o})).toNNReal) P) ∧
    iIndepFun (fun (q : ι × κ) ω =>
      ∑ l ∈ Finset.range (B q.1 ω).1, if c ((B q.1 ω).2 l) = q.2 then 1 else 0) P := by
  have := hB.isProbabilityMeasure
  have := Fintype.ofFinite κ
  have hth := fun n => iIndepFun_hasLaw_counts_poisson_thinning_of_hasLaw_prod (ν n) (r n) hc
    (fun o => (ν n (c ⁻¹' {o})).toNNReal)
    (fun o => (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm)
    (hlaw n)
  have hG : Measurable fun b : ℕ × (ℕ → S) => fun o : κ =>
      ∑ l ∈ Finset.range b.1, if c (b.2 l) = o then 1 else 0 :=
    measurable_categoryCounts.comp (by fun_prop : Measurable fun b : ℕ × (ℕ → S) =>
      (b.1, fun l => c (b.2 l)))
  exact ⟨fun n => (hth n).1, iIndepFun_uncurry'
    (fun n o => (measurable_pi_apply o).comp (hG.comp (hBm n)))
    (hB.comp (fun _ b => fun o : κ => ∑ l ∈ Finset.range b.1, if c (b.2 l) = o then 1 else 0)
      fun _ => hG) fun n => (hth n).2⟩

/-- The case of finitely many sets and everywhere measurable blocks of
`iIndepFun_hasLaw_poissonCountingMeasure_apply`. -/
private theorem iIndepFun_hasLaw_poissonCountingMeasure_apply_of_finite {Ω κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Countable ι] [Finite κ] (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0) {B : ι → Ω → ℕ × (ℕ → S)}
    (hBm : ∀ n, Measurable (B n)) (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {μ : Measure S} (hμ : μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    {M : Ω → Measure S}
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
    {A : κ → Set S} (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Function.onFun Disjoint A)) :
    (∀ i, HasLaw (fun ω => M ω (A i)) (if μ (A i) = ∞ then Measure.dirac ∞ else
      Po((μ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P) ∧
      iIndepFun (fun i ω => M ω (A i)) P := by
  classical
  have := hB.isProbabilityMeasure
  have := Fintype.ofFinite κ
  let _ : MeasurableSpace (Option κ) := ⊤
  have : MeasurableSingletonClass (Option κ) := ⟨fun _ => trivial⟩
  set c : S → Option κ := cellOf A
  have hc : Measurable c := measurable_cellOf hA hdisj
  obtain ⟨hYo, hall⟩ := iIndepFun_hasLaw_categoryCounts hBm hB hlaw hc
  -- the numbers of points of each block in each cell
  set Y : ι × Option κ → Ω → ℕ := fun q ω =>
    ∑ l ∈ Finset.range (B q.1 ω).1, if c ((B q.1 ω).2 l) = q.2 then 1 else 0
  have hmeasY (q : ι × Option κ) : Measurable (Y q) :=
    (measurable_pi_apply q.2).comp (measurable_categoryCounts.comp
      (f := fun ω => ((B q.1 ω).1, fun l => c ((B q.1 ω).2 l)))
      ((hBm q.1).fst.prodMk (measurable_pi_iff.2 fun l =>
        hc.comp ((measurable_pi_apply l).comp (hBm q.1).snd))))
  -- the series over blocks, one cell at a time
  have hrows : iIndepFun (fun o ω => (fun n => Y (n, o) ω)) P :=
    iIndepFun.curry' (X := fun o n ω => Y (n, o) ω) (fun o n => hmeasY (n, o))
      (hall.precomp (g := Prod.swap) Prod.swap_injective)
  have hK : iIndepFun (fun (i : κ) ω => ∑' n, (Y (n, some i) ω : ℝ≥0∞)) P :=
    (hrows.precomp (g := some) (Option.some_injective κ)).comp
      (fun _ v => ∑' n, (v n : ℝ≥0∞))
      (fun _ => Measurable.tsum fun n =>
        (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_pi_apply n))
  have hMeq (i : κ) (ω : Ω) : M ω (A i) = ∑' n, (Y (n, some i) ω : ℝ≥0∞) := by
    rw [hM, poissonCountingMeasure_apply _ _ (hA i)]
    exact tsum_congr fun n => indicator_cell_count hdisj _ _ i
  refine ⟨fun i => ?_, iIndepFun.congr (fun i => ae_of_all P fun ω => (hMeq i ω).symm) hK⟩
  -- the laws
  have hcA : c ⁻¹' {some i} = A i := by
    ext x
    simpa using cellOf_eq_some_iff hdisj x i
  have h := (hall.precomp (g := fun n => (n, some i))
    fun a b hab => by simpa using hab).hasLaw_tsum_natCast_poissonMeasure_of_tsum_eq
      (fun n => hYo n (some i)) (R := μ (A i)) (by
        rw [hμ, Measure.sum_apply _ (hA i)]
        refine tsum_congr fun n => ?_
        simp only [hcA, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _), smul_apply,
          smul_eq_mul])
  simpa only [hMeq] using h

/-- Blocks with the prescribed laws are almost surely equal to everywhere measurable blocks, which
are again independent and have the same laws. -/
theorem exists_measurable_poissonBlocks_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Countable ι] {ν : ι → Measure S} {r : ι → ℝ≥0} {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) :
    ∃ C : ι → Ω → ℕ × (ℕ → S), (∀ n, Measurable (C n)) ∧ iIndepFun C P ∧
      (∀ n, HasLaw (C n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) ∧
      ∀ᵐ ω ∂P, ∀ n, B n ω = C n ω := by
  have hC : ∀ n, B n =ᵐ[P] (hlaw n).aemeasurable.mk (B n) := fun n => (hlaw n).aemeasurable.ae_eq_mk
  exact ⟨_, fun n => (hlaw n).aemeasurable.measurable_mk, hB.congr hC,
    fun n => (hlaw n).congr (hC n).symm, ae_all_iff.2 hC⟩

/-- **Existence theorem for Poisson processes (Panchenko, Theorem 2.5).** Let `B n = (Nₙ, (Xₙₗ)ₗ)`
be independent random blocks, for `n` in a countable index type, with `Nₙ ~ Po(rₙ)` independent of
the i.i.d. sequence `Xₙₗ ~ νₙ`, and let `M` be the counting measure of all the points `Xₙₗ`,
`l < Nₙ`. Let `μ = ∑ₙ rₙ νₙ`. For pairwise disjoint measurable sets `A i`, the counts `M (A i)` are
mutually independent, `M (A i) ~ Po(μ (A i))` if `μ (A i) < ∞`, and `M (A i) = ∞` almost surely if
`μ (A i) = ∞`. The family of sets may be infinite. -/
theorem iIndepFun_hasLaw_poissonCountingMeasure_apply {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable ι] (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0) {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {μ : Measure S} (hμ : μ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    {M : Ω → Measure S}
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
    {A : κ → Set S} (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Function.onFun Disjoint A)) :
    (∀ i, HasLaw (fun ω => M ω (A i)) (if μ (A i) = ∞ then Measure.dirac ∞ else
      Po((μ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P) ∧
      iIndepFun (fun i ω => M ω (A i)) P := by
  obtain ⟨C, hCm, hC, hClaw, hBC⟩ := exists_measurable_poissonBlocks_ae_eq hB hlaw
  have he : ∀ i, (fun ω => M ω (A i)) =ᵐ[P] fun ω => poissonCountingMeasure (fun n => (C n ω).1)
      (fun n l => (C n ω).2 l) (A i) := fun i => hBC.mono fun ω h => by simp only [hM, h]
  exact ⟨fun i => ((iIndepFun_hasLaw_poissonCountingMeasure_apply_of_finite (κ := Unit) ν r hCm hC
      hClaw hμ (fun _ => rfl) (fun _ => hA i) Subsingleton.pairwise).1 ()).congr (he i),
    iIndepFun.congr (fun i => (he i).symm) (iIndepFun_iff_finset.2 fun s =>
      (iIndepFun_hasLaw_poissonCountingMeasure_apply_of_finite ν r hCm hC hClaw hμ (fun _ => rfl)
        (A := fun i : s => A i) (fun i => hA i)
        fun _ _ h => hdisj (Subtype.val_injective.ne h)).2)⟩

/-- Independent Poisson blocks exist: on the product space `ι → ℕ × (ℕ → S)` with the product of
the laws `Po(rₙ) ⊗ νₙ^{⊗ℕ}`, the coordinate maps are measurable, independent, and have these
laws. -/
theorem exists_poissonBlocks (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)]
    (r : ι → ℝ≥0) :
    ∃ P : Measure (ι → ℕ × (ℕ → S)), IsProbabilityMeasure P ∧
      (∀ n, Measurable fun ω : ι → ℕ × (ℕ → S) => ω n) ∧
      iIndepFun (fun n (ω : ι → ℕ × (ℕ → S)) => ω n) P ∧
      ∀ n, HasLaw (fun ω : ι → ℕ × (ℕ → S) => ω n)
        (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P :=
  ⟨Measure.infinitePi fun n => Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n),
    inferInstance, fun n => measurable_pi_apply n,
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id,
    fun n => hasLaw_eval_infinitePi
      (fun n => Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) n⟩

/-- **Simplicity.** If the laws `νₙ` of the blocks that actually carry mass (`rₙ ≠ 0`) have no
atoms, then almost surely all the sampled points `Xₙₗ`, `l < Nₙ`, are pairwise distinct, so the
counting measure counts each point of the random set only once. Blocks of zero intensity are
a.s. empty and may have arbitrary law. -/
theorem ae_pairwise_ne_poissonBlocks [MeasurableEq S] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable ι] (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0) {B : ι → Ω → ℕ × (ℕ → S)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hnull : ∀ n, r n ≠ 0 → NullSingletonClass (ν n)) :
    ∀ᵐ ω ∂P, ∀ a b : ι × ℕ, a ≠ b → a.2 < (B a.1 ω).1 → b.2 < (B b.1 ω).1 →
      (B a.1 ω).2 a.2 ≠ (B b.1 ω).2 b.2 := by
  have := hB.isProbabilityMeasure
  obtain ⟨C, hCm, hC, hlaw, hBC⟩ := exists_measurable_poissonBlocks_ae_eq hB hlaw
  suffices h : ∀ᵐ ω ∂P, ∀ a b : ι × ℕ, a ≠ b → a.2 < (C a.1 ω).1 → b.2 < (C b.1 ω).1 →
      (C a.1 ω).2 a.2 ≠ (C b.1 ω).2 b.2 by
    filter_upwards [h, hBC] with ω h hω
    simpa only [hω] using h
  have hsamp : ∀ n, HasLaw (fun ω => (C n ω).2) (Measure.infinitePi fun _ : ℕ => ν n) P :=
    fun n => measurePreserving_snd.hasLaw.comp (hlaw n)
  have hpoint : ∀ n l, HasLaw (fun ω => (C n ω).2 l) (ν n) P := fun n l =>
    (hasLaw_eval_infinitePi (fun _ : ℕ => ν n) l).comp (hsamp n)
  have hmeas : ∀ n l, Measurable fun ω => (C n ω).2 l := fun n l =>
    (measurable_pi_apply l).comp (measurable_snd.comp (hCm n))
  have h2 : ∀ n, iIndepFun (fun l ω => (C n ω).2 l) P := fun n =>
    (iIndepFun_iff_hasLaw_Pi_infinitePi (hpoint n) (hsamp n).aemeasurable).2 (hsamp n)
  have h1 : iIndepFun (fun n ω => fun l => (C n ω).2 l) P :=
    hC.comp (fun _ b => b.2) fun _ => measurable_snd
  have hall := iIndepFun_uncurry' (X := fun n l ω => (C n ω).2 l) hmeas h1 h2
  -- blocks of zero intensity are empty
  have hempty : ∀ᵐ ω ∂P, ∀ n, r n = 0 → (C n ω).1 = 0 := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : r n = 0
    · have hN : HasLaw (fun ω => (C n ω).1) Po(0) P := by
        have h := measurePreserving_fst.hasLaw.comp (hlaw n)
        rwa [hn] at h
      filter_upwards [hN.ae_eq_zero_of_poisson_zero] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hn
  -- distinctness among the blocks that carry mass
  let I := {q : ι × ℕ // r q.1 ≠ 0}
  have hsub := (hall.precomp (g := fun q : I => q.val) Subtype.val_injective).ae_pairwise_ne
    (fun q => (hmeas q.val.1 q.val.2).aemeasurable) fun q => by
      have := hnull q.val.1 q.property
      rw [(hpoint q.val.1 q.val.2).map_eq]; exact this
  filter_upwards [hsub, hempty] with ω hω hz a b hab ha hb
  have hra : r a.1 ≠ 0 := fun h => by simp [hz _ h] at ha
  have hrb : r b.1 ≠ 0 := fun h => by simp [hz _ h] at hb
  exact hω (i := ⟨a, hra⟩) (j := ⟨b, hrb⟩) (fun h => hab (congrArg Subtype.val h))

/-- Almost surely, the counting measure of every measurable set is the number of points of the
random set `Π = {Xₙₗ : l < Nₙ}` lying in it. -/
theorem ae_poissonCountingMeasure_eq_encard [MeasurableEq S] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable ι] (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0) {B : ι → Ω → ℕ × (ℕ → S)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hnull : ∀ n, r n ≠ 0 → NullSingletonClass (ν n)) :
    ∀ᵐ ω ∂P, ∀ A : Set S, MeasurableSet A →
      poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l) A =
        (A ∩ {x | ∃ n, ∃ l < (B n ω).1, (B n ω).2 l = x}).encard := by
  filter_upwards [ae_pairwise_ne_poissonBlocks ν r hB hlaw hnull] with ω hω A hA
  exact poissonCountingMeasure_apply_eq_encard _ _ hω hA

/-- The full random counting measure has the same law as the canonical block construction.
Unlike the finite-dimensional count statement, this compares measures in the Giry space. -/
theorem identDistrib_poissonCountingMeasure_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable ι] (ν : ι → Measure S) (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) :
    IdentDistrib (fun ω => poissonCountingMeasure (fun n => (B n ω).1)
        (fun n l => (B n ω).2 l))
      (fun q : ι → ℕ × (ℕ → S) => poissonCountingMeasure
        (fun n => (q n).1) (fun n l => (q n).2 l)) P
      (Measure.infinitePi fun n =>
        Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) := by
  have hπ : HasLaw (fun ω n => B n ω)
      (Measure.infinitePi fun n =>
        Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P :=
    hB.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.2 fun n => (hlaw n).aemeasurable)
  exact (hπ.identDistrib .id).comp measurable_poissonCountingMeasure

end ProbabilityTheory
