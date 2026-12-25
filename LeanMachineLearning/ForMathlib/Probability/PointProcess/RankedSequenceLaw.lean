/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.NthLargestAtomRank
public import LeanMachineLearning.ForMathlib.Topology.Order.CountableThresholds
public import Mathlib.Probability.IdentDistrib

/-!
# The law of a point process and the law of its ranked points

Let `h : X → E` give a height in a linear order to every point of a measurable space `X`.  The
counting measure `∑ n, δ (z n)` of a sequence of points forgets the order of the points.  If the
heights `h (z 0) > h (z 1) > …` are strictly decreasing, the order can be read off from the measure.
This file proves the version for laws.

## Main statements

* `MeasureTheory.exists_measurableSet_sum_dirac_mem_iff`: every event for a sequence with strictly
  decreasing heights is an event for its counting measure.
* `MeasureTheory.exists_measurableSet_strictAnti_equiv`: the decreasing enumeration of a countable
  family is a measurable function of the family.
* `ProbabilityTheory.identDistrib_of_identDistrib_sum_dirac`: if the counting measures of two random
  sequences with strictly decreasing heights have the same law, so do the sequences.
* `ProbabilityTheory.exists_equiv_identDistrib_of_identDistrib_sum_dirac`: if only the second
  sequence is ranked, the first one can be put in decreasing order by a random permutation, and then
  it has the law of the second one.

## Proof

Let `N` be the counting measure.  If `q` is a threshold with `N {x | q < h x} = n`, the points above
`q` are the first `n` points.  So `N ({x | q < h x} ∩ A)` is the number of the first `n` points in
`A`.  The comparison of `n` and `n + 1` shows whether `z n ∈ A`.  Countably many thresholds are
enough, so this is a measurable condition on `N`.  Nothing is assumed about the measurable space
`X`, and the heights do not have to tend to a limit.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.2, the step from
  Eq. (2.23) to Eq. (2.24).
-/

@[expose] public section

open Set Function
open scoped ENNReal

namespace MeasureTheory

section Counts

variable {X E : Type*} [MeasurableSpace X] [LinearOrder E] {h : X → E}

omit [MeasurableSpace X] in
/-- Let the points `z 0, z 1, …` have strictly decreasing heights. If exactly `n` of them have a
height above `q`, these are the first `n` points. -/
theorem setOf_lt_eq_Iio_of_encard_eq {z : ℕ → X} (hz : StrictAnti fun n => h (z n)) {q : E} {n : ℕ}
    (hn : {k | q < h (z k)}.encard = n) : {k | q < h (z k)} = Iio n := by
  have hlow : IsLowerSet {k | q < h (z k)} := fun a b hba ha => lt_of_lt_of_le ha (hz.antitone hba)
  have hsub : ∀ m, m ∈ {k | q < h (z k)} → m < n := fun m hm => by
    have h1 : (Iic m).encard ≤ {k | q < h (z k)}.encard :=
      encard_le_encard fun k hk => hlow hk hm
    rw [hn, ← (finite_Iic m).cast_ncard_eq, ncard_Iic_nat] at h1
    exact_mod_cast h1
  refine eq_of_subset_of_ncard_le hsub ?_ (finite_Iio n)
  rw [ncard_Iio_nat, ncard, hn, ENat.toNat_natCast]

omit [MeasurableSpace X] in
/-- If a threshold `q` is between the heights of the points `n` and `n + 1`, exactly the points
`z 0, …, z n` have a height above `q`. -/
theorem setOf_lt_eq_Iio_of_le_of_lt {z : ℕ → X} (hz : StrictAnti fun n => h (z n)) {q : E} {n : ℕ}
    (h1 : h (z (n + 1)) ≤ q) (h2 : q < h (z n)) : {k | q < h (z k)} = Iio (n + 1) := by
  ext k
  simp only [mem_ofPred_eq, mem_Iio]
  refine ⟨fun hk => ?_, fun hk => h2.trans_le (hz.antitone (Nat.lt_succ_iff.1 hk))⟩
  by_contra! hle
  exact (hk.trans_le ((hz.antitone hle).trans h1)).false

variable [TopologicalSpace E] [OrderTopology E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

omit [SecondCountableTopology E] in
/-- **The counting measure of ranked points counts the first `n` points in a set.**  The number of
the points among `z 0, …, z (n - 1)` in `A` is read off from the counting measure with thresholds in
a countable set `D`. -/
theorem iSup_sum_dirac_inter_eq_sum_indicator (hh : Measurable h) {D : Set E}
    (hD : ∀ a b, a < b → ∃ q ∈ D, a ≤ q ∧ q < b) {z : ℕ → X} (hz : StrictAnti fun n => h (z n))
    {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    (⨆ q ∈ D, {N : Measure X | N {x | q < h x} = n}.indicator (fun N => N ({x | q < h x} ∩ A))
      (Measure.sum fun k => Measure.dirac (z k))) =
      ∑ k ∈ Finset.range n, A.indicator 1 (z k) := by
  have hm : ∀ q, MeasurableSet {x | q < h x} := fun q => hh measurableSet_Ioi
  have key : ∀ q, {k | q < h (z k)} = Iio n → (Measure.sum fun k => Measure.dirac (z k))
      ({x | q < h x} ∩ A) = ∑ k ∈ Finset.range n, A.indicator 1 (z k) := fun q hq => by
    have h0 : ∀ k ∉ Finset.range n, Measure.dirac (z k) ({x | q < h x} ∩ A) = 0 := fun k hk => by
      have : k ∉ {k | q < h (z k)} := by rw [hq]; simpa using hk
      rw [Measure.dirac_apply' _ ((hm q).inter hA)]
      exact indicator_of_notMem (fun hx : z k ∈ _ ∩ A => this hx.1) _
    rw [Measure.sum_apply _ ((hm q).inter hA), tsum_eq_sum h0]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k ∈ {k | q < h (z k)} := by rw [hq]; simpa using hk
    rw [Measure.dirac_apply' _ ((hm q).inter hA), inter_indicator_one]
    simp [show z k ∈ {x | q < h x} from this]
  apply le_antisymm
  · refine iSup₂_le fun q _ => ?_
    by_cases hN : (Measure.sum fun k => Measure.dirac (z k)) {x | q < h x} = n
    · rw [indicator_of_mem hN]
      exact (key q (setOf_lt_eq_Iio_of_encard_eq hz
        ((sum_dirac_apply_eq_natCast_iff z (hm q) n).1 hN))).le
    · rw [indicator_of_notMem hN]; exact zero_le
  · rcases n with _ | m
    · simp
    · obtain ⟨q, hqD, h1, h2⟩ := hD _ _ (hz m.lt_succ_self)
      have hq := setOf_lt_eq_Iio_of_le_of_lt hz h1 h2
      refine le_iSup₂_of_le q hqD ?_
      rw [indicator_of_mem, key q hq]
      refine (sum_dirac_apply_eq_natCast_iff z (hm q) _).2 ?_
      rw [← ncard_Iio_nat (m + 1), (finite_Iio _).cast_ncard_eq]
      exact congrArg encard hq

/-- **The counting measure determines the ranked sequence.**  Every event for a sequence of points
with strictly decreasing heights is an event for the counting measure of the points. -/
theorem exists_measurableSet_sum_dirac_mem_iff (hh : Measurable h) {B : Set (ℕ → X)}
    (hB : MeasurableSet B) : ∃ M : Set (Measure X), MeasurableSet M ∧ ∀ z : ℕ → X,
      StrictAnti (fun n => h (z n)) → ((Measure.sum fun n => Measure.dirac (z n)) ∈ M ↔ z ∈ B) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_forall_lt_exists_le_lt E
  rw [MeasurableSpace.pi_eq_generateFrom_projections] at hB
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC B hB _ =>
    obtain ⟨n, A, hA, rfl⟩ := hB
    let c : ℕ → Measure X → ℝ≥0∞ := fun n N => ⨆ q ∈ D,
      {N : Measure X | N {x | q < h x} = n}.indicator (fun N => N ({x | q < h x} ∩ A)) N
    have hm : ∀ q, MeasurableSet {x | q < h x} := fun q => hh measurableSet_Ioi
    have hc : ∀ n, Measurable (c n) := fun n => .biSup D hDc fun q _ =>
      (Measure.measurable_coe ((hm q).inter hA)).indicator
        (measurableSet_eq_fun (Measure.measurable_coe (hm q)) measurable_const)
    refine ⟨{N | c n N < c (n + 1) N}, measurableSet_lt (hc n) (hc (n + 1)), fun z hz => ?_⟩
    change c n _ < c (n + 1) _ ↔ z n ∈ A
    simp only [c, iSup_sum_dirac_inter_eq_sum_indicator hh hD hz hA, Finset.sum_range_succ]
    have hne : ∑ k ∈ Finset.range n, A.indicator (1 : X → ℝ≥0∞) (z k) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun k _ => by by_cases hk : z k ∈ A <;> simp [hk]
    by_cases hn : z n ∈ A
    · simpa [hn] using ENNReal.lt_add_right hne one_ne_zero
    · simp [hn]
  | empty => exact ⟨∅, .empty, fun z _ => by simp⟩
  | compl B _ hB =>
    obtain ⟨M, hM, h⟩ := hB
    exact ⟨Mᶜ, hM.compl, fun z hz => not_congr (h z hz)⟩
  | iUnion B _ hB =>
    choose M hM h using hB
    exact ⟨⋃ i, M i, .iUnion hM, fun z hz => by simp only [mem_iUnion, h _ z hz]⟩

end Counts

/-- In a decreasing enumeration `e` of `x`, exactly `n` terms are larger than the term `x (e n)`. -/
private theorem tsum_indicator_lt_eq_natCast {α E : Type*} [LinearOrder E] {x : α → E} {e : ℕ ≃ α}
    (he : StrictAnti (x ∘ e)) (n : ℕ) :
    ∑' b, {x : α → E | x (e n) < x b}.indicator (1 : (α → E) → ℝ≥0∞) x = n := by
  rw [← e.tsum_eq, tsum_eq_sum (s := Finset.range n) fun m hm => ?_]
  · rw [Finset.sum_congr rfl fun m hm => indicator_of_mem
      (show x ∈ {x : α → E | x (e n) < x (e m)} from he (Finset.mem_range.1 hm)) _]
    simp
  · exact indicator_of_notMem (fun h => hm (Finset.mem_range.2 (he.lt_iff_gt.1 h))) _

/-- If every natural number is the rank of a point and every point is the only one with its rank,
which is a natural number, then the points can be enumerated by their rank. -/
private theorem exists_equiv_apply_eq_iff_rank_eq {α : Type*} {c : α → ℝ≥0∞}
    (h1 : ∀ n : ℕ, ∃ a, c a = n) (h2 : ∀ a, ∃ n : ℕ, c a = n ∧ ∀ b, c b = n → b = a) :
    ∃ e : ℕ ≃ α, ∀ n a, e n = a ↔ c a = n := by
  choose f hf using h1
  have key (n : ℕ) (a : α) : f n = a ↔ c a = n := by
    refine ⟨fun h => h ▸ hf n, fun h => ?_⟩
    obtain ⟨m, hm, hm'⟩ := h2 a
    rw [h, Nat.cast_inj] at hm
    exact hm' _ (hm ▸ hf n)
  refine ⟨Equiv.ofBijective f ⟨fun m n h => ?_, fun a => ?_⟩, key⟩
  · exact Nat.cast_injective (((key m _).1 h).symm.trans (hf n))
  · obtain ⟨n, hn, -⟩ := h2 a
    exact ⟨n, (key n a).2 hn⟩

/-- **The decreasing enumeration is a measurable function of the family.** There is a map `σ` from
the families `x : α → E` to the enumerations of `α`, measurable in the sense that every set
`{x | σ x n = a}` is measurable, such that `σ x` is the decreasing enumeration of `x` whenever `x`
has one. -/
theorem exists_measurableSet_strictAnti_equiv {α E : Type*} [Countable α] [Infinite α]
    [LinearOrder E] [TopologicalSpace E] [OrderClosedTopology E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    ∃ σ : (α → E) → ℕ ≃ α, (∀ n a, MeasurableSet {x | σ x n = a}) ∧
      ∀ (x : α → E) (e : ℕ ≃ α), StrictAnti (x ∘ e) → σ x = e := by
  obtain ⟨e₀⟩ : Nonempty (ℕ ≃ α) := nonempty_equiv_of_countable
  -- the number of the larger terms
  let c : α → (α → E) → ℝ≥0∞ := fun a x => ∑' b, {x : α → E | x a < x b}.indicator 1 x
  have hcm (a : α) (n : ℕ) : MeasurableSet {x | c a x = n} :=
    (Measurable.tsum fun b => measurable_one.indicator (measurableSet_lt (measurable_pi_apply a)
      (measurable_pi_apply b)) : Measurable (c a)) (measurableSet_singleton _)
  -- a family with a decreasing enumeration is one in which every rank occurs once
  let S : Set (α → E) := {x | (∀ n : ℕ, ∃ a, c a x = n) ∧ ∀ a, ∃ n : ℕ, c a x = n ∧
    ∀ b, c b x = n → b = a}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_and, ofPred_forall, ofPred_exists]
    refine .inter (.iInter fun n => .iUnion fun a => hcm a n) (.iInter fun a => .iUnion fun n =>
      .inter (hcm a n) (.iInter fun b => ?_))
    by_cases h : b = a
    · simp [h]
    · simp only [h, imp_false]
      exact (hcm b n).compl
  have hex (x : α → E) : ∃ e : ℕ ≃ α, (x ∈ S → ∀ n a, e n = a ↔ c a x = n) ∧
      (x ∉ S → e = e₀) := by
    by_cases hx : x ∈ S
    · obtain ⟨e, he⟩ := exists_equiv_apply_eq_iff_rank_eq hx.1 hx.2
      exact ⟨e, fun _ => he, fun h => absurd hx h⟩
    · exact ⟨e₀, fun h => absurd h hx, fun _ => rfl⟩
  choose σ hσ hσ' using hex
  refine ⟨σ, fun n a => ?_, fun x e he => ?_⟩
  · have : {x | σ x n = a} = S ∩ {x | c a x = n} ∪ Sᶜ ∩ {_x | e₀ n = a} := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx, hσ x hx n a]
      · simp [hx, hσ' x hx]
    rw [this]
    exact (hS.inter (hcm a n)).union (hS.compl.inter (.const _))
  · have hce (n : ℕ) : c (e n) x = n := tsum_indicator_lt_eq_natCast he n
    have hxS : x ∈ S := by
      refine ⟨fun n => ⟨e n, hce n⟩, e.surjective.forall.2 fun n => ⟨n, hce n, ?_⟩⟩
      exact e.surjective.forall.2 fun m hm => by rw [Nat.cast_injective ((hce m).symm.trans hm)]
    exact Equiv.ext fun n => (hσ x hxS n (e n)).2 (hce n)

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {Ω Ω' X E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [LinearOrder E] [TopologicalSpace E] [OrderTopology E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {Q : Measure Ω'} {h : X → E}

/-- **The law of a point process determines the law of its ranked points.**  Let `z 0, z 1, …` and
`z' 0, z' 1, …` be random points of a measurable space with strictly decreasing heights `h`.  If the
counting measures of the two families have the same law, then so do the two sequences. -/
theorem identDistrib_of_identDistrib_sum_dirac (hh : Measurable h) {z : ℕ → Ω → X}
    {z' : ℕ → Ω' → X} (hz : ∀ n, AEMeasurable (z n) P) (hz' : ∀ n, AEMeasurable (z' n) Q)
    (hs : ∀ᵐ ω ∂P, StrictAnti fun n => h (z n ω)) (hs' : ∀ᵐ ω ∂Q, StrictAnti fun n => h (z' n ω))
    (H : IdentDistrib (fun ω => Measure.sum fun n => Measure.dirac (z n ω))
      (fun ω => Measure.sum fun n => Measure.dirac (z' n ω)) P Q) :
    IdentDistrib (fun ω n => z n ω) (fun ω n => z' n ω) P Q := by
  have hm : AEMeasurable (fun ω n => z n ω) P := .of_eval hz
  have hm' : AEMeasurable (fun ω n => z' n ω) Q := .of_eval hz'
  refine ⟨hm, hm', Measure.ext fun B hB => ?_⟩
  obtain ⟨M, hM, hMB⟩ := exists_measurableSet_sum_dirac_mem_iff hh hB
  rw [Measure.map_apply_of_aemeasurable hm hB, Measure.map_apply_of_aemeasurable hm' hB]
  calc P ((fun ω n => z n ω) ⁻¹' B)
      = P ((fun ω => Measure.sum fun n => Measure.dirac (z n ω)) ⁻¹' M) :=
        measure_congr (hs.mono fun ω hω => (hMB _ hω).symm)
    _ = _ := H.measure_mem_eq hM
    _ = Q ((fun ω n => z' n ω) ⁻¹' B) :=
        measure_congr (hs'.mono fun ω hω => hMB (fun n => z' n ω) hω)

/-- **The random order of the points.**  Let `z a`, `a ∈ α`, be random points with finitely many
points at least as high as any of them, and let `z' 0, z' 1, …` be random points with strictly
decreasing heights.  If the two counting measures have the same law, then the points `z a` have
different heights, and their decreasing enumeration has the law of the sequence `z'`. -/
theorem exists_equiv_identDistrib_of_identDistrib_sum_dirac {α : Type*} [Countable α] [Infinite α]
    (hh : Measurable h) {z : α → Ω → X} {z' : ℕ → Ω' → X} (hz : ∀ a, AEMeasurable (z a) P)
    (hz' : ∀ n, AEMeasurable (z' n) Q) (hfin : ∀ᵐ ω ∂P, ∀ a, {b | h (z a ω) ≤ h (z b ω)}.Finite)
    (hs' : ∀ᵐ ω ∂Q, StrictAnti fun n => h (z' n ω))
    (H : IdentDistrib (fun ω => Measure.sum fun a => Measure.dirac (z a ω))
      (fun ω => Measure.sum fun n => Measure.dirac (z' n ω)) P Q) :
    ∃ e : Ω → ℕ ≃ α, (∀ n a, MeasurableSet {ω | e ω n = a}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => h (z (e ω n) ω)) ∧
      IdentDistrib (fun ω n => z (e ω n) ω) (fun ω n => z' n ω) P Q := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_forall_lt_exists_le_lt E
  have hm : ∀ q, MeasurableSet {x | q < h x} := fun q => hh measurableSet_Ioi
  -- the points have different heights, because this can be seen from the counting measure
  have hinj : ∀ᵐ ω ∂P, Injective fun a => h (z a ω) := by
    have hJ : MeasurableSet {N : Measure X | ∀ n : ℕ, ∃ q ∈ D, N {x | q < h x} = (n + 1 : ℕ)} := by
      have : {N : Measure X | ∀ n : ℕ, ∃ q ∈ D, N {x | q < h x} = (n + 1 : ℕ)} =
          ⋂ n : ℕ, ⋃ q ∈ D, {N : Measure X | N {x | q < h x} = ((n + 1 : ℕ) : ℝ≥0∞)} := by
        ext; simp
      rw [this]
      exact .iInter fun n => .biUnion hDc fun q _ =>
        measurableSet_eq_fun (Measure.measurable_coe (hm q)) measurable_const
    have hJ' := H.symm.ae_snd hJ (hs'.mono fun ω hω n => by
      obtain ⟨q, hqD, h1, h2⟩ := hD _ _ (hω n.lt_succ_self)
      refine ⟨q, hqD, (sum_dirac_apply_eq_natCast_iff _ (hm q) _).2 ?_⟩
      rw [← ncard_Iio_nat (n + 1), (finite_Iio _).cast_ncard_eq]
      exact congrArg encard (setOf_lt_eq_Iio_of_le_of_lt hω h1 h2))
    filter_upwards [hfin, hJ'] with ω h1 h2
    refine injective_of_forall_exists_encard_eq h1 fun n => ?_
    obtain ⟨q, _, hq⟩ := h2 n
    exact ⟨q, (sum_dirac_apply_eq_natCast_iff _ (hm q) _).1 hq⟩
  -- the decreasing enumeration is a measurable function of the heights
  let w : α → Ω → X := fun a => (hz a).mk
  have hw : ∀ a, Measurable (w a) := fun a => (hz a).measurable_mk
  have hzw : ∀ᵐ ω ∂P, ∀ a, z a ω = w a ω := ae_all_iff.2 fun a => (hz a).ae_eq_mk
  obtain ⟨σ, hσm, hσ⟩ := exists_measurableSet_strictAnti_equiv (α := α) (E := E)
  let e : Ω → ℕ ≃ α := fun ω => σ fun a => h (w a ω)
  have hem : ∀ n a, MeasurableSet {ω | e ω n = a} := fun n a =>
    (measurable_pi_iff.2 fun a => hh.comp (hw a) : Measurable fun ω a => h (w a ω)) (hσm n a)
  have he : ∀ᵐ ω ∂P, StrictAnti fun n => h (z (e ω n) ω) := by
    filter_upwards [hinj, hfin, hzw] with ω h1 h2 h3
    obtain ⟨e', he', -⟩ := exists_equiv_strictAnti h1 h2
    have : e ω = e' := hσ _ _ (by simpa only [h3] using he')
    rw [this]
    exact he'
  refine ⟨e, hem, he, identDistrib_of_identDistrib_sum_dirac hh (fun n => ?_) hz' he hs' ?_⟩
  · refine ⟨fun ω => w (e ω n) ω, fun B hB => ?_, ?_⟩
    · have : (fun ω => w (e ω n) ω) ⁻¹' B = ⋃ a, {ω | e ω n = a} ∩ w a ⁻¹' B := by ext; simp
      rw [this]
      exact .iUnion fun a => (hem n a).inter (hw a hB)
    · filter_upwards [hzw] with ω hω using hω _
  · have : (fun ω => Measure.sum fun n => Measure.dirac (z (e ω n) ω)) =
        fun ω => Measure.sum fun a => Measure.dirac (z a ω) :=
      funext fun ω => Measure.sum_comp_equiv (e ω) fun a => Measure.dirac (z a ω)
    rwa [this]

end ProbabilityTheory
