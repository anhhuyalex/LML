/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Images and traces of a random subset

## Main results

* `ProbabilityTheory.map_image_setBernoulli`: the image of the random subset of `u` under an
  injective map `f` is the random subset of `f '' u` with the same parameter.
* `ProbabilityTheory.map_inter_setBernoulli`: the trace of a Bernoulli random set on a set `s`
  is a Bernoulli random set.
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

/-- **The trace of a Bernoulli random set** on `s` is a Bernoulli random set on `u ∩ s`. -/
theorem map_inter_setBernoulli (u s : Set ι) (p : I) :
    (setBer(u, p)).map (· ∩ s) = setBer(u ∩ s, p) := by
  have hm : Measurable fun q : ι → Prop => fun i => q i ∧ i ∈ s :=
    .of_eval fun i =>
      (Measurable.of_discrete (f := fun P : Prop => P ∧ i ∈ s)).comp (measurable_pi_apply i)
  have hof : Measurable fun q : ι → Prop => {i | q i} := MeasurableEquiv.setOfPred.measurable
  have hint : Measurable fun t : Set ι => t ∩ s :=
    measurable_inter.comp (measurable_id.prodMk measurable_const)
  have hcomp : (fun t : Set ι => t ∩ s) ∘ (fun q : ι → Prop => {i | q i}) =
      (fun q : ι → Prop => {i | q i}) ∘ fun q i => q i ∧ i ∈ s := rfl
  simp only [setBernoulli_eq_map]
  rw [Measure.map_map hint hof, hcomp, ← Measure.map_map hof hm,
    Measure.infinitePi_map_pi _ (f := fun i (P : Prop) => P ∧ i ∈ s) fun i => .of_discrete]
  congr 2
  funext i
  rw [map_bernoulliMeasure' _ _ .of_discrete]
  simp [Set.mem_inter_iff]

end ProbabilityTheory
