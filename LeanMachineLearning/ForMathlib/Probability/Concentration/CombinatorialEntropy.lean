/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestConfiguration
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
import LeanMachineLearning.ForMathlib.Combinatorics.LoomisWhitney
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Combinatorial entropies

Let `T x` be a finite set of vectors with coordinates indexed by `ι`, for every point `x` of a
product space with the same index set. Suppose that the projection of `T x` that forgets the
coordinate `i` does not depend on `x i`. Then the entropy `log_b |T x|` is self-bounding, if a
projection is smaller by at most the factor `b`. This is the Loomis–Whitney inequality. So the
entropy concentrates around its mean, for independent coordinates.

There are two examples. The first is the logarithm of the number of traces `(f (x i))_i` of the
members `f` of a class of functions with finitely many values. For classes of sets this is the
Vapnik–Chervonenkis entropy. The second is the logarithm of the number of sets of indices with a
hereditary property, for example of increasing subsequences.

## Main results

* `ProbabilityTheory.isSelfBounding_logb_card`: combinatorial entropies are self-bounding.
* `TauCeti.IsSelfBounding.integral_le_logb_integral_rpow` and
  `TauCeti.IsSelfBounding.logb_integral_rpow_le`: the mean of `log_b N` and `log_b E N`, for a
  self-bounding `log_b N`, agree up to a constant factor.
* `ProbabilityTheory.isSelfBounding_logb_ncard_image_comp`,
  `ProbabilityTheory.variance_logb_ncard_image_comp_le`: traces of a class of functions.
* `ProbabilityTheory.isSelfBounding_logb_ncard_setOf_mem`,
  `ProbabilityTheory.variance_logb_ncard_setOf_mem_le`: sets with a hereditary property.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 4.5 and Theorem 6.14.
-/

public section

open Finset MeasureTheory

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Combinatorial entropies are self-bounding** (Boucheron, Lugosi and Massart, Lemma 4.5 and
Theorem 4.7). Let `T x` be finite sets of vectors, such that the projection of `T x` that forgets
the coordinate `i` does not depend on `x i`, and such that this projection has at least `|T x| / b`
elements. Then `log_b |T x|` is self-bounding. -/
theorem isSelfBounding_logb_card {α β : ι → Type*} [∀ i, DecidableEq (β i)] {b : ℝ} (hb : 1 < b)
    {T : (∀ i, α i) → Finset (∀ i, β i)}
    (hT : ∀ i x y, (T (Function.update x i y)).image (univ.erase i).restrict =
      (T x).image (univ.erase i).restrict)
    (hcard : ∀ i x, (#(T x) : ℝ) ≤ b * #((T x).image (univ.erase i).restrict)) :
    TauCeti.IsSelfBounding (fun x ↦ Real.logb b #(T x))
      (fun i x ↦ Real.logb b #((T x).image (univ.erase i).restrict)) := by
  refine TauCeti.isSelfBounding_def.2 ⟨fun i x y ↦ by simp only [hT], fun i x ↦ ?_, fun x ↦ ?_⟩
  · rcases (T x).eq_empty_or_nonempty with h | h
    · simp [h]
    have h0 : (0 : ℝ) < #((T x).image (univ.erase i).restrict) :=
      Nat.cast_pos.2 (h.image _).card_pos
    refine ⟨sub_nonneg.2 (Real.logb_le_logb_of_le hb h0 (Nat.cast_le.2 card_image_le)), ?_⟩
    have h1 := Real.logb_le_logb_of_le hb (Nat.cast_pos.2 h.card_pos) (hcard i x)
    rw [Real.logb_mul (by positivity) h0.ne', Real.logb_self_eq_one hb] at h1
    linarith
  · simp only [Real.logb, ← sub_div, ← sum_div]
    exact div_le_div_of_nonneg_right (sum_log_card_sub_log_card_image_restrict_erase_le (T x))
      (Real.log_pos hb).le

section Mean

variable {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i))
  [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- Jensen's inequality `E f ≤ log_b E b ^ f` for a self-bounding function `f`. -/
theorem _root_.TauCeti.IsSelfBounding.integral_le_logb_integral_rpow
    (h : TauCeti.IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P)) {b : ℝ} (hb : 1 < b) :
    ∫ x, f x ∂Measure.pi P ≤ Real.logb b (∫ x, b ^ f x ∂Measure.pi P) := by
  have hb0 := zero_lt_one.trans hb
  have h1 := convexOn_exp.map_integral_le (μ := Measure.pi P) (f := fun x ↦ Real.log b * f x)
    Real.continuous_exp.continuousOn isClosed_univ (by simp) ((h.integrable hf).const_mul _)
    (h.integrable_exp_mul hf _)
  rw [integral_const_mul] at h1
  simp only [Real.rpow_def_of_pos hb0]
  rw [Real.logb, le_div_iff₀ (Real.log_pos hb), mul_comm]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).2 h1

/-- **The mean of the entropy and the logarithm of the mean** (Boucheron, Lugosi and Massart,
Theorem 6.14): if `f` is self-bounding, then `log_b E b ^ f ≤ (b - 1) / log b * E f`. -/
theorem _root_.TauCeti.IsSelfBounding.logb_integral_rpow_le
    (h : TauCeti.IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) {b : ℝ} (hb : 1 < b) :
    Real.logb b (∫ x, b ^ f x ∂Measure.pi P) ≤
      (b - 1) / Real.log b * ∫ x, f x ∂Measure.pi P := by
  have hb0 := zero_lt_one.trans hb
  have h1 := h.cgf_le hf hg (Real.log b)
  rw [Real.exp_log hb0] at h1
  simp only [Real.rpow_def_of_pos hb0]
  rw [Real.logb, div_mul_eq_mul_div, mul_comm (b - 1)]
  exact div_le_div_of_nonneg_right h1 (Real.log_pos hb).le

end Mean

section Traces

variable {X β : Type*} [Fintype β] {b : ℝ}

/-- **The entropy of the traces of a class of functions is self-bounding** (Boucheron, Lugosi and
Massart, Lemma 4.5, for classes of sets). Let `𝓕` be a class of functions with at most `b` values.
The number of the vectors `(f (x i))_i` for `f ∈ 𝓕` has a self-bounding logarithm. For
`β = Prop` the class consists of sets, and this is the Vapnik–Chervonenkis entropy. -/
theorem isSelfBounding_logb_ncard_image_comp (hb : 1 < b) (hβ : (Fintype.card β : ℝ) ≤ b)
    (𝓕 : Set (X → β)) :
    TauCeti.IsSelfBounding (fun x : ι → X ↦ Real.logb b ((fun f ↦ f ∘ x) '' 𝓕).ncard)
      (fun i x ↦ Real.logb b ((univ.erase i).restrict '' ((fun f ↦ f ∘ x) '' 𝓕)).ncard) := by
  classical
  let T (x : ι → X) : Finset (ι → β) := (Set.toFinite ((fun f ↦ f ∘ x) '' 𝓕)).toFinset
  have hT (x : ι → X) : (T x : Set (ι → β)) = (fun f ↦ f ∘ x) '' 𝓕 := Set.Finite.coe_toFinset _
  have h := isSelfBounding_logb_card (T := T) hb (fun i x y ↦ ?_) fun i x ↦ ?_
  · simpa only [← hT, ← coe_image, Set.ncard_coe_finset] using h
  · rw [← coe_inj, coe_image, coe_image, hT, hT, Set.image_image, Set.image_image]
    refine Set.image_congr fun f _ ↦ funext fun j ↦ ?_
    simp [Function.update_of_ne (mem_erase.1 j.property).1]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _))
    exact_mod_cast card_le_card_mul_card_image_restrict_erase (T x) i

variable [MeasurableSpace X] [MeasurableSpace β] [MeasurableSingletonClass β]

omit [Fintype ι] [DecidableEq ι] [Fintype β] in
/-- The set of the traces is measurable, for a countable class. -/
private theorem measurable_image_comp [Finite ι] {𝓕 : Set (X → β)} (h𝓕 : 𝓕.Countable)
    (hm : ∀ f ∈ 𝓕, Measurable f) : Measurable fun x : ι → X ↦ (fun f ↦ f ∘ x) '' 𝓕 := by
  refine measurable_set_iff.2 fun v ↦ measurableSet_setOfPred.1 ?_
  have he : {x : ι → X | v ∈ (fun f ↦ f ∘ x) '' 𝓕} = ⋃ f ∈ 𝓕, {x | f ∘ x = v} := by
    ext x
    simp
  rw [he]
  refine .biUnion h𝓕 fun f hf ↦ ?_
  have hf' : Measurable fun x : ι → X ↦ f ∘ x :=
    .of_eval fun i ↦ (hm f hf).comp (measurable_pi_apply i)
  exact hf' (measurableSet_singleton v)

omit [DecidableEq ι] in
/-- **The variance of the entropy of the traces is at most its mean** (Boucheron, Lugosi and
Massart, Corollary 4.6, for classes of sets), for a countable class and independent points. -/
theorem variance_logb_ncard_image_comp_le (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (hb : 1 < b) (hβ : (Fintype.card β : ℝ) ≤ b) {𝓕 : Set (X → β)} (h𝓕 : 𝓕.Countable)
    (hm : ∀ f ∈ 𝓕, Measurable f) :
    Var[fun x : ι → X ↦ Real.logb b ((fun f ↦ f ∘ x) '' 𝓕).ncard; Measure.pi P] ≤
      ∫ x, Real.logb b ((fun f ↦ f ∘ x) '' 𝓕).ncard ∂Measure.pi P := by
  classical
  have hT (φ : Set (ι → β) → ℝ) : Measurable fun x : ι → X ↦ φ ((fun f ↦ f ∘ x) '' 𝓕) :=
    (measurable_of_countable φ).comp (measurable_image_comp h𝓕 hm)
  exact (isSelfBounding_logb_ncard_image_comp hb hβ 𝓕).variance_le_integral P
    (hT fun U ↦ Real.logb b U.ncard) fun i ↦ hT fun U ↦
      Real.logb b ((univ.erase i).restrict '' U).ncard

end Traces

section Configurations

variable {α : ι → Type*} {Q : Finset ι → Set (∀ i, α i)}

/-- **The logarithm of the number of configurations is self-bounding** (Boucheron, Lugosi and
Massart, Example 4.8, for increasing subsequences). Let `x ∈ Q s` say that the coordinates of `x`
with index in `s` have a property that is inherited by subsets of `s`. The number of the sets `s`
with this property has a self-bounding logarithm. -/
theorem isSelfBounding_logb_ncard_setOf_mem (hQ : Antitone Q)
    (hQd : ∀ s, DependsOn (· ∈ Q s) s) :
    TauCeti.IsSelfBounding (fun x ↦ Real.logb 2 {s | x ∈ Q s}.ncard)
      (fun i x ↦ Real.logb 2 {s | i ∉ s ∧ x ∈ Q s}.ncard) := by
  classical
  let e (s : Finset ι) (i : ι) : Bool := decide (i ∈ s)
  have he : Function.Injective e := fun s t h ↦ Finset.ext fun i ↦ by simpa [e] using congrFun h i
  let T (x : ∀ i, α i) : Finset (ι → Bool) := ({s | x ∈ Q s} : Finset (Finset ι)).image e
  have hcard (x : ∀ i, α i) : #(T x) = {s | x ∈ Q s}.ncard := by
    rw [card_image_of_injective _ he, ← Set.ncard_coe_finset, coe_filter_univ]
  have himage (i : ι) (x : ∀ i, α i) : (T x).image (univ.erase i).restrict =
      ({s | i ∉ s ∧ x ∈ Q s} : Finset (Finset ι)).image fun s ↦ (univ.erase i).restrict (e s) := by
    ext v
    simp only [T, mem_image, mem_filter_univ, exists_exists_and_eq_and]
    refine ⟨fun ⟨s, hs, hv⟩ ↦ ⟨s.erase i, ⟨notMem_erase i s, hQ (erase_subset i s) hs⟩, ?_⟩,
      fun ⟨s, hs, hv⟩ ↦ ⟨s, hs.2, hv⟩⟩
    rw [← hv]
    ext j
    simp [e, (mem_erase.1 j.property).1]
  have hcard' (i : ι) (x : ∀ i, α i) : #((T x).image (univ.erase i).restrict) =
      {s | i ∉ s ∧ x ∈ Q s}.ncard := by
    rw [himage, card_image_of_injOn, ← Set.ncard_coe_finset, coe_filter_univ]
    intro s hs t ht hst
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [coe_filter_univ, Set.mem_ofPred_eq] at hs ht
      simp [hs.1, ht.1]
    · simpa [e] using congrFun hst ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩
  have h := isSelfBounding_logb_card (T := T) one_lt_two (fun i x y ↦ ?_) fun i x ↦ ?_
  · simpa only [hcard, hcard'] using h
  · rw [himage, himage]
    congr 1
    ext s
    simp only [mem_filter_univ, and_congr_right_iff]
    exact fun hs ↦ iff_of_eq (hQd s fun j hj ↦ Function.update_of_ne
      (ne_of_mem_of_not_mem (mem_coe.1 hj) hs) _ _)
  · exact_mod_cast card_le_card_mul_card_image_restrict_erase (T x) i

omit [DecidableEq ι] in
/-- **The variance of the logarithm of the number of configurations is at most its mean**, for
independent coordinates. -/
theorem variance_logb_ncard_setOf_mem_le [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] (hQm : ∀ s, MeasurableSet (Q s)) (hQ : Antitone Q)
    (hQd : ∀ s, DependsOn (· ∈ Q s) s) :
    Var[fun x ↦ Real.logb 2 {s | x ∈ Q s}.ncard; Measure.pi P] ≤
      ∫ x, Real.logb 2 {s | x ∈ Q s}.ncard ∂Measure.pi P := by
  classical
  have hm (φ : Set (Finset ι) → ℝ) : Measurable fun x ↦ φ {s | x ∈ Q s} :=
    (measurable_of_countable φ).comp
      (measurable_set_iff.2 fun s ↦ measurableSet_setOfPred.1 (hQm s))
  exact (isSelfBounding_logb_ncard_setOf_mem hQ hQd).variance_le_integral P
    (hm fun U ↦ Real.logb 2 U.ncard) fun i ↦ hm fun U ↦ Real.logb 2 ({s | i ∉ s} ∩ U).ncard

end Configurations

end ProbabilityTheory
