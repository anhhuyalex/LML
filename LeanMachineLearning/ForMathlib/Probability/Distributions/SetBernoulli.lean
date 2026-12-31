/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
import LeanMachineLearning.ForMathlib.Probability.IndependentUnion
import TauCeti.Probability.Distributions.SetBernoulli

/-!
# Images of a random subset

## Main results

* `ProbabilityTheory.map_image_setBernoulli`: the image of the random subset of `u` under an
  injective map `f` is the random subset of `f '' u` with the same parameter.
* `ProbabilityTheory.map_sdiff_setBernoulli`: the complement of the random subset of `u` in `u` is
  the random subset of `u` with the parameter `1 - p`.
* `ProbabilityTheory.setBernoulli_real_eq_sum_powerset`: the probability of a family of subsets of a
  finite set as a polynomial in the parameter.
* `ProbabilityTheory.iIndepSet_setBernoulli_setOf_subset`: for disjoint finite sets `F i`, the
  events that the random set contains `F i` are independent.
* `ProbabilityTheory.setBernoulli_real_setOf_exists_subset`: the probability that the random set
  contains one of these sets.
-/

public section

open Finset Function MeasureTheory MeasureTheory.Measure Set unitInterval

namespace ProbabilityTheory

variable {ι κ : Type*}

/-- Pushing independent `False`-or-`True` coordinates along an injection gives independent
coordinates, which are `False` outside the range. -/
private theorem map_exists_infinitePi {f : ι → κ} (hf : Injective f) (u : Set ι) (p : I)
    (hg : Measurable fun (q : ι → Prop) (k : κ) => ∃ i, f i = k ∧ q i) :
    (infinitePi fun i => Ber(i ∈ u, False, p)).map (fun q k => ∃ i, f i = k ∧ q i) =
      infinitePi fun k => Ber(k ∈ f '' u, False, p) := by
  classical
  refine eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hg (.pi s.countable_toSet fun k hk => ht k hk)]
  set g : (ι → Prop) → κ → Prop := fun q k => ∃ i, f i = k ∧ q i with hgdef
  have hval (q : ι → Prop) (i : ι) : g q (f i) = q i := propext (by simp [g, hf.eq_iff])
  have hnot (k : κ) (hk : k ∉ range f) (q : ι → Prop) : g q k = False :=
    eq_false fun ⟨i, hi, _⟩ => hk ⟨i, hi⟩
  have hber (k : κ) (hk : k ∈ s) (hr : k ∉ range f) :
      Ber(k ∈ f '' u, False, p) (t k) = (t k).indicator 1 False := by
    rw [eq_false fun h => hr (image_subset_range f u h), bernoulliMeasure_self_eq_dirac,
      dirac_apply' _ (ht k hk)]
  by_cases h : ∀ k ∈ s, k ∉ range f → False ∈ t k
  · have hpre : g ⁻¹' Set.pi s t = Set.pi (s.preimage f hf.injOn) fun i => t (f i) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_preimage, mem_coe]
      refine ⟨fun H i hi => hval q i ▸ H (f i) hi, fun H k hk => ?_⟩
      by_cases hr : k ∈ range f
      · obtain ⟨i, rfl⟩ := hr
        exact (hval q i).symm ▸ H i hk
      · exact (hnot k hr q).symm ▸ h k hk hr
    rw [hpre, infinitePi_pi _ fun i _ => .of_discrete,
      ← prod_preimage f s hf.injOn fun k => Ber(k ∈ f '' u, False, p) (t k)]
    · exact prod_congr rfl fun i _ => by simp only [hf.mem_set_image]
    · intro k hk hr
      rw [hber k hk hr, indicator_of_mem (h k hk hr), Pi.one_apply]
  · push Not at h
    obtain ⟨k, hk, hr, hF⟩ := h
    have hpre : g ⁻¹' Set.pi s t = ∅ :=
      eq_empty_of_forall_notMem fun q H => hF (hnot k hr q ▸ H k hk)
    rw [hpre, measure_empty, eq_comm]
    exact prod_eq_zero hk (by rw [hber k hk hr, indicator_of_notMem hF])

/-- The image of the random subset of `u` under an injective map `f` is the random subset of
`f '' u` with the same parameter. -/
theorem map_image_setBernoulli {f : ι → κ} (hf : Injective f) (u : Set ι) (p : I) :
    (setBer(u, p)).map (Set.image f) = setBer(f '' u, p) := by
  have himg : Measurable (Set.image f : Set ι → Set κ) := by
    refine measurable_set_iff.2 fun k => ?_
    by_cases hk : k ∈ range f
    · obtain ⟨i, rfl⟩ := hk
      simpa only [hf.mem_set_image] using measurable_set_mem i
    · have h : (fun s : Set ι => k ∈ f '' s) = fun _ => False :=
        funext fun s => eq_false fun h => hk (image_subset_range f s h)
      exact h ▸ measurable_const
  have hι : Measurable fun q : ι → Prop => {i | q i} := MeasurableEquiv.setOfPred.measurable
  have hκ : Measurable fun q : κ → Prop => {k | q k} := MeasurableEquiv.setOfPred.measurable
  have hcomp : Set.image f ∘ (fun q : ι → Prop => {i | q i}) =
      (fun q : κ → Prop => {k | q k}) ∘ fun q k => ∃ i, f i = k ∧ q i := by
    funext q
    ext k
    simp [and_comm]
  have hg : Measurable fun (q : ι → Prop) (k : κ) => ∃ i, f i = k ∧ q i :=
    MeasurableEquiv.setOfPred.symm.measurable.comp (hcomp ▸ himg.comp hι :)
  rw [setBernoulli_eq_map, setBernoulli_eq_map, Measure.map_map himg hι]
  rw [hcomp, ← Measure.map_map hκ hg, map_exists_infinitePi hf u p hg]

open scoped Classical in
/-- The probability of a family of subsets of a finite set is a polynomial in the parameter. -/
theorem setBernoulli_real_eq_sum_powerset [Countable ι] (u : Finset ι) (S : Set (Set ι)) (p : I) :
    setBer((u : Set ι), p).real S =
      ∑ t ∈ u.powerset.filter fun t : Finset ι => (t : Set ι) ∈ S,
        (p : ℝ) ^ #t * (1 - p) ^ (#u - #t) := by
  have hae : S =ᵐ[setBer((u : Set ι), p)]
      (((u.powerset.filter fun t : Finset ι => (t : Set ι) ∈ S).image
        fun t : Finset ι => (t : Set ι) : Finset (Set ι)) : Set (Set ι)) := by
    filter_upwards [setBernoulli_ae_subset] with s hs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨t, rfl⟩ := (u.finite_toSet.subset hs).exists_finset_coe
      exact mem_coe.2 (Finset.mem_image_of_mem _
        (mem_filter.2 ⟨Finset.mem_powerset.2 (coe_subset.1 hs), h⟩))
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (mem_coe.1 h)
      exact (mem_filter.1 ht).2
  rw [measureReal_congr hae, ← sum_measureReal_singleton,
    Finset.sum_image Finset.coe_injective.injOn]
  refine sum_congr rfl fun t ht => ?_
  have hsub := Finset.mem_powerset.1 (mem_filter.1 ht).1
  rw [setBernoulli_real_singleton p (coe_subset.2 hsub) u.finite_toSet, ← coe_sdiff]
  simp only [Set.ncard_coe_finset, card_sdiff_of_subset hsub]

/-- The event that a random set contains a given finite set is measurable. -/
theorem measurableSet_setOf_coe_subset (F : Finset ι) :
    MeasurableSet {s : Set ι | (F : Set ι) ⊆ s} := by
  have h : {s : Set ι | (F : Set ι) ⊆ s} = ⋂ i ∈ F, {s | i ∈ s} := by
    ext s
    simp [Set.subset_def]
  rw [h]
  exact F.measurableSet_biInter fun i _ => measurableSet_setOfPred.2 (measurable_set_mem i)

/-- **Disjoint blocks are independent**: for pairwise disjoint finite sets `F i ⊆ u`, the events
that the Bernoulli random subset of `u` contains `F i` are independent. -/
theorem iIndepSet_setBernoulli_setOf_subset {u : Set ι} {F : κ → Finset ι}
    (hF : ∀ k, (F k : Set ι) ⊆ u) (hd : Pairwise (Disjoint on F)) (p : I) :
    iIndepSet (fun k => {s : Set ι | (F k : Set ι) ⊆ s}) setBer(u, p) := by
  classical
  refine (iIndepSet_iff_meas_biInter fun k => measurableSet_setOf_coe_subset (F k)).2 fun K => ?_
  have h : ⋂ k ∈ K, {s : Set ι | (F k : Set ι) ⊆ s} = {s | (K.biUnion F : Set ι) ⊆ s} := by
    ext s
    simp [Set.subset_def]
    grind
  rw [h, setBernoulli_setOf_subset p (by simpa using fun k _ => hF k),
    card_biUnion fun i _ j _ hij => hd hij, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun k _ => (setBernoulli_setOf_subset p (hF k)).symm

/-- **The probability to contain one of several disjoint blocks**: for pairwise disjoint finite sets
`F i ⊆ u`, the Bernoulli random subset of `u` contains one of them with probability
`1 - ∏ i, (1 - p ^ |F i|)`. -/
theorem setBernoulli_real_setOf_exists_subset [Fintype κ] {u : Set ι} {F : κ → Finset ι}
    (hF : ∀ k, (F k : Set ι) ⊆ u) (hd : Pairwise (Disjoint on F)) (p : I) :
    setBer(u, p).real {s | ∃ k, (F k : Set ι) ⊆ s} = 1 - ∏ k, (1 - (p : ℝ) ^ #(F k)) := by
  have h := iIndep.measureReal_biUnion_eq_one_sub_prod (s := Finset.univ)
    (iIndepSet_setBernoulli_setOf_subset hF hd p)
    (fun _ _ => MeasurableSpace.measurableSet_generateFrom rfl)
    fun k _ => (measurableSet_setOf_coe_subset (F k)).nullMeasurableSet
  simp only [setBernoulli_real_setOf_subset p (hF _), Finset.mem_univ, iUnion_true] at h
  rw [← h]
  congr 1
  ext s
  simp

/-- The complement in `u` of the random subset of `u` with parameter `p` is the random subset of `u`
with parameter `1 - p`. -/
theorem map_sdiff_setBernoulli (u : Set ι) (p : I) :
    setBer(u, p).map (u \ ·) = setBer(u, σ p) := by
  have hf (i : ι) : Measurable fun x : Prop => i ∈ u ∧ ¬x := measurable_const.and measurable_id.not
  have hcomp : (fun s : Set ι => u \ s) ∘ (fun P : ι → Prop => {i | P i}) =
      (fun P : ι → Prop => {i | P i}) ∘ fun P i => i ∈ u ∧ ¬P i := rfl
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    map_map (f := fun P : ι → Prop => {i | P i}) (measurable_const.sdiff measurable_id')
      MeasurableEquiv.setOfPred.measurable, hcomp]
  rw [← map_map (g := fun P : ι → Prop => {i | P i}) MeasurableEquiv.setOfPred.measurable
      (measurable_pi_iff.2 fun i => measurable_const.and (measurable_pi_apply i).not),
    infinitePi_map_pi (μ := fun i : ι => Ber(i ∈ u, False, p)) hf]
  congr 2
  funext i
  rw [map_bernoulliMeasure' _ _ (hf i)]
  by_cases hi : i ∈ u
  · simp [hi, bernoulliMeasure_def, add_comm]
  · simp [hi]

/-- Every family `S` of sets is measurable up to a null set, since the random subset of a finite set
has only finitely many values. -/
theorem nullMeasurableSet_setBernoulli [Countable ι] (u : Finset ι) (S : Set (Set ι)) (p : I) :
    NullMeasurableSet S setBer((u : Set ι), p) := by
  have h : ({s ∈ S | s ⊆ (u : Set ι)}).Finite :=
    u.finite_toSet.finite_subsets.subset fun s hs => hs.2
  exact h.measurableSet.nullMeasurableSet.congr <| Filter.eventuallyEqSet_iff.2 <|
    setBernoulli_ae_subset.mono fun s hs => and_iff_left hs

/-- The probability that the complement in `u` of the random set does not belong to a family. -/
theorem setBernoulli_symm_real_setOf_sdiff_notMem [Countable ι] (u : Finset ι)
    (S : Set (Set ι)) (p : I) : setBer((u : Set ι), σ p).real {t | (u : Set ι) \ t ∉ S} =
      1 - setBer((u : Set ι), p).real S := by
  have hu : Measurable fun s : Set ι => (u : Set ι) \ s := measurable_const.sdiff measurable_id'
  have hae : (fun s : Set ι => (u : Set ι) \ s) ⁻¹' {t | (u : Set ι) \ t ∉ S}
      =ᵐ[setBer((u : Set ι), p)] Sᶜ := Filter.eventuallyEqSet_iff.2 <|
    setBernoulli_ae_subset.mono fun s hs => by
      rw [Set.mem_preimage, Set.mem_ofPred_eq, sdiff_sdiff_cancel_left hs, Set.mem_compl_iff]
  rw [← map_sdiff_setBernoulli, measureReal_def, map_apply₀ hu.aemeasurable
    (map_sdiff_setBernoulli (u : Set ι) p ▸ nullMeasurableSet_setBernoulli _ _ _),
    ← measureReal_def]
  refine (measureReal_congr hae).trans ?_
  exact probReal_compl_eq_one_sub₀ (nullMeasurableSet_setBernoulli _ _ _)

end ProbabilityTheory
