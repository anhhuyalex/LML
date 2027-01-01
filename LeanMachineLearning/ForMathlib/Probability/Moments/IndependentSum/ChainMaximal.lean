/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Order.Disjointed
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Function.LpSeminorm.TailComparison
import TauCeti.MeasureTheory.Measure.DisjointUnion
import TauCeti.Probability.Independence.Sign

/-!
# Lévy's maximal inequality for a chain of index sets

Let `X i`, `i ∈ u`, be independent symmetric random vectors in a normed space, and let `𝒞` be a
family of subsets of `u` that is totally ordered by inclusion. Then
`P(∃ B ∈ 𝒞, t < ‖∑ i ∈ B, X i‖) ≤ 2 P(t < ‖∑ i ∈ u, X i‖)`. For the sets `{0, …, k - 1}` this is
Lévy's inequality for partial sums, which is
`ProbabilityTheory.iIndepFun.measure_exists_lt_norm_partialSum_le` in Tau Ceti. The proof is the
same reflection: at the smallest set `B` of the chain whose sum exceeds `t`, change the signs of the
vectors outside `B`. No enumeration of the indices is needed.

## Main results

* `ProbabilityTheory.iIndepFun.measure_exists_mem_lt_norm_sum_le_of_isChain`: the inequality.
* `ProbabilityTheory.iIndepFun.eLpNorm_iSup_norm_sum_le_of_isChain`: the bound in `Lᵖ`.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991, Proposition 2.3.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 11.12.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {ι E Ω : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → E} [NormedSpace ℝ E]
  [MeasurableNeg E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]

/-- In a chain of finite sets, a set is contained in every set of the chain which has at least as
many elements. -/
private lemma subset_of_isChain_of_card_le {𝒞 : Set (Finset ι)} (h𝒞 : IsChain (· ⊆ ·) 𝒞)
    {B C : Finset ι} (hC : C ∈ 𝒞) (hB : B ∈ 𝒞) (h : #C ≤ #B) : C ⊆ B := by
  rcases h𝒞.total hC hB with h1 | h1
  · exact h1
  · exact (eq_of_subset_of_card_le h1 h).ge

omit [NormedSpace ℝ E] [OpensMeasurableSpace E] [MeasurableAdd₂ E] in
/-- Changing the signs of the vectors with an index outside `B` keeps their joint law. -/
private lemma measurePreserving_neg_of_notMem [Countable ι] [DecidableEq ι] (hind : iIndepFun X μ)
    (hsymm : ∀ i, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (B : Finset ι) :
    MeasurePreserving (fun (y : ι → E) i ↦ if i ∉ B then -y i else y i)
      (μ.map fun ω i ↦ X i ω) (μ.map fun ω i ↦ X i ω) := by
  have hm : Measurable fun (y : ι → E) i ↦ if i ∉ B then -y i else y i :=
    Measurable.of_eval fun i ↦ by
      by_cases h : i ∈ B <;>
        simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> fun_prop
  refine ⟨hm, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
    (.of_eval fun i ↦ (hsymm i).aemeasurable_snd)]
  exact (hind.identDistrib_pi_neg_ite hsymm (· ∉ B)).map_eq

/-- The inequality for a family all of whose vectors are symmetric. -/
private theorem measure_exists_mem_lt_norm_sum_le_of_forall [Countable ι] (hind : iIndepFun X μ)
    (hsymm : ∀ i, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) {u : Finset ι} {𝒞 : Set (Finset ι)}
    (h𝒞 : IsChain (· ⊆ ·) 𝒞) (hu : ∀ B ∈ 𝒞, B ⊆ u) (t : ℝ) :
    μ {ω | ∃ B ∈ 𝒞, t < ‖∑ i ∈ B, X i ω‖} ≤ 2 * μ {ω | t < ‖∑ i ∈ u, X i ω‖} := by
  classical
  let Y : Ω → ι → E := fun ω i ↦ X i ω
  have hY : AEMeasurable Y μ := .of_eval fun i ↦ (hsymm i).aemeasurable_snd
  have hm (B : Finset ι) : MeasurableSet {y : ι → E | t < ‖∑ i ∈ B, y i‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hfin : 𝒞.Finite := u.powerset.finite_toSet.subset fun B hB ↦ by simpa using hu B hB
  -- `A k`: the sum over the set of the chain with `k` elements exceeds `t` in norm.
  let A (k : ℕ) : Set (ι → E) := {y | ∃ B ∈ 𝒞, #B = k ∧ t < ‖∑ i ∈ B, y i‖}
  have hA (k : ℕ) : MeasurableSet (A k) := by
    have : A k = ⋃ B ∈ {B ∈ 𝒞 | #B = k}, {y : ι → E | t < ‖∑ i ∈ B, y i‖} :=
      Set.ext fun y ↦ by simp [A, and_assoc]
    rw [this]
    exact .biUnion (hfin.subset (Set.sep_subset _ _)).countable fun B _ ↦ hm B
  refine le_of_eq_of_le ?_ ((measure_biUnion_range_le_of_disjointed (μ := μ.map Y)
    (C := {y | t < ‖∑ i ∈ u, y i‖}) (c := 2) (n := #u + 1) hA fun k _ ↦ ?_).trans_eq ?_)
  · rw [Measure.map_apply_of_aemeasurable hY (.biUnion (Set.to_countable _) fun k _ ↦ hA k)]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, A, Y, mem_range,
      Nat.lt_succ_iff]
    exact ⟨fun ⟨B, hB, h⟩ ↦ ⟨#B, card_le_card (hu B hB), B, hB, rfl, h⟩,
      fun ⟨_, _, B, hB, _, h⟩ ↦ ⟨B, hB, h⟩⟩
  · rcases (disjointed A k).eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
    · simp [h0]
    -- The chain contains exactly one set `B` with `k` elements. Flip the signs outside `B`.
    obtain ⟨B, hB, hBk, -⟩ := disjointed_subset A k hy₀
    let r (y : ι → E) (i : ι) : E := if i ∉ B then -y i else y i
    have hr : MeasurePreserving r (μ.map Y) (μ.map Y) :=
      measurePreserving_neg_of_notMem hind hsymm B
    have hsum {C : Finset ι} (hC : C ⊆ B) (y : ι → E) : ∑ i ∈ C, r y i = ∑ i ∈ C, y i :=
      sum_congr rfl fun i hi ↦ by simp [r, hC hi]
    have hsub {C : Finset ι} (hC : C ∈ 𝒞) (hCk : #C ≤ k) : C ⊆ B :=
      subset_of_isChain_of_card_le h𝒞 hC hB (hCk.trans hBk.ge)
    refine hr.measure_le_two_mul_measure_inter (fun y hy ↦ ?_) fun y hy ↦ ?_
    · simp only [disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        A, Set.mem_ofPred_eq, not_exists, not_and] at hy ⊢
      obtain ⟨⟨C, hC, hCk, hCt⟩, hlt⟩ := hy
      refine ⟨⟨C, hC, hCk, by rwa [hsum (hsub hC hCk.le)]⟩, fun j hj D hD hDj ↦ ?_⟩
      rw [hsum (hsub hD (hDj.trans_le hj.le))]
      exact hlt j hj D hD hDj
    · obtain ⟨C, hC, hCk, hCt⟩ := disjointed_subset A k hy
      have hCB : C = B := eq_of_subset_of_card_le (hsub hC hCk.le) (hBk.trans hCk.symm).le
      refine TauCeti.lt_norm_or_lt_norm_of_add_eq (v := ∑ i ∈ B, y i) ?_ (hCB ▸ hCt)
      rw [← sum_sdiff (hu B hB), ← sum_sdiff (f := r y) (hu B hB), hsum subset_rfl]
      have : ∑ i ∈ u \ B, r y i = -∑ i ∈ u \ B, y i := (sum_congr rfl fun i hi ↦ by
        simp [r, (mem_sdiff.1 hi).2]).trans (sum_neg_distrib _)
      rw [this]
      abel
  · rw [Measure.map_apply_of_aemeasurable hY (hm u)]
    rfl

/-- **Lévy's inequality for a chain of index sets.** Let `X` be an independent family of random
vectors in a real normed space, symmetric for `i ∈ u`, and let `𝒞` be a family of subsets of `u`
that is totally ordered by inclusion. Then
`P(∃ B ∈ 𝒞, t < ‖∑ i ∈ B, X i‖) ≤ 2 P(t < ‖∑ i ∈ u, X i‖)` for every real `t`. -/
theorem measure_exists_mem_lt_norm_sum_le_of_isChain [Countable ι] (hind : iIndepFun X μ)
    {u : Finset ι} (hsymm : ∀ i ∈ u, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ)
    {𝒞 : Set (Finset ι)} (h𝒞 : IsChain (· ⊆ ·) 𝒞) (hu : ∀ B ∈ 𝒞, B ⊆ u) (t : ℝ) :
    μ {ω | ∃ B ∈ 𝒞, t < ‖∑ i ∈ B, X i ω‖} ≤ 2 * μ {ω | t < ‖∑ i ∈ u, X i ω‖} := by
  classical
  -- Replace the vectors outside `u` by zero.
  have hind' : iIndepFun (fun i ω ↦ if i ∈ u then X i ω else 0) μ :=
    hind.comp (fun i (x : E) ↦ if i ∈ u then x else 0) fun i ↦ by
      by_cases hi : i ∈ u <;> simp [hi, measurable_id', measurable_const]
  have hsymm' (i : ι) : IdentDistrib (fun ω ↦ -(if i ∈ u then X i ω else 0))
      (fun ω ↦ if i ∈ u then X i ω else 0) μ μ := by
    by_cases hi : i ∈ u
    · simpa [hi] using hsymm i hi
    · simpa [hi] using IdentDistrib.refl (μ := μ) (aemeasurable_const (b := (0 : E)))
  have hsum {B : Finset ι} (hB : B ⊆ u) (ω : Ω) :
      ∑ i ∈ B, (if i ∈ u then X i ω else 0) = ∑ i ∈ B, X i ω :=
    sum_congr rfl fun i hi ↦ ite_eq_left (hB hi)
  have h := measure_exists_mem_lt_norm_sum_le_of_forall hind' hsymm' h𝒞 hu t
  have hset : {ω | ∃ B ∈ 𝒞, t < ‖∑ i ∈ B, if i ∈ u then X i ω else 0‖} =
      {ω | ∃ B ∈ 𝒞, t < ‖∑ i ∈ B, X i ω‖} := Set.ext fun ω ↦ exists_congr fun B ↦
    and_congr_right fun hB ↦ by rw [hsum (hu B hB)]
  simpa only [hset, hsum subset_rfl] using h

/-- **The maximal sum over a chain of index sets in `Lᵖ`.** For independent symmetric random vectors
`X i`, `i ∈ u`, and subsets `B t` of `u` that are totally ordered by inclusion,
`‖⨆ t, ‖∑ i ∈ B t, X i‖‖_p ≤ 2 ^ (1 / p) ‖∑ i ∈ u, X i‖_p`. -/
theorem eLpNorm_iSup_norm_sum_le_of_isChain {T : Type*} [Countable ι] (hind : iIndepFun X μ)
    {u : Finset ι} (hsymm : ∀ i ∈ u, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ)
    (hX : ∀ i ∈ u, AEStronglyMeasurable (X i) μ) {B : T → Finset ι}
    (hB : IsChain (· ⊆ ·) (Set.range B)) (hu : ∀ t, B t ⊆ u) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ⨆ t, ‖∑ i ∈ B t, X i ω‖) p μ ≤
      2 ^ p.toReal⁻¹ * eLpNorm (fun ω ↦ ∑ i ∈ u, X i ω) p μ := by
  have hfin : (Set.range B).Finite :=
    u.powerset.finite_toSet.subset (Set.range_subset_iff.2 fun t ↦ by simpa using hu t)
  have hsum {C : Finset ι} (hC : C ⊆ u) : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ C, X i ω) μ :=
    C.aestronglyMeasurable_fun_sum fun i hi ↦ hX i (hC hi)
  have hsup (ω : Ω) : ⨆ t, ‖∑ i ∈ B t, X i ω‖ = ⨆ C : Set.range B, ‖∑ i ∈ C.val, X i ω‖ :=
    (Set.rangeFactorization_surjective.iSup_comp fun C : Set.range B ↦ ‖∑ i ∈ C.val, X i ω‖)
  have : Countable (Set.range B) := hfin.countable
  have hm : AEMeasurable (fun ω ↦ ⨆ t, ‖∑ i ∈ B t, X i ω‖) μ := by
    simp only [hsup]
    refine .iSup fun C ↦ ?_
    obtain ⟨t, ht⟩ := C.property
    exact (ht ▸ hsum (hu t)).norm.aemeasurable
  refine TauCeti.eLpNorm_le_rpow_inv_mul_of_measure_lt_le hm.aestronglyMeasurable
    (hsum subset_rfl) (fun t ht ↦ (measure_mono fun ω hω ↦ ?_).trans
      (hind.measure_exists_mem_lt_norm_sum_le_of_isChain hsymm hB
        (Set.forall_mem_range.2 hu) t)) p
  rw [Set.mem_ofPred_eq, Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)] at hω
  rcases isEmpty_or_nonempty T with hT | hT
  · simp only [Real.iSup_of_isEmpty] at hω
    exact absurd hω ht.not_gt
  · obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup hω
    exact ⟨B s, ⟨s, rfl⟩, hs⟩

end ProbabilityTheory.iIndepFun
