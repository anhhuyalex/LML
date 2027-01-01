/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.BiasedCubePoincare
import LeanMachineLearning.ForMathlib.Probability.RussoFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.SetBernoulli
import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogOdds
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.MultilinearExtension

/-!
# The Margulis–Russo formula and sharp thresholds of increasing events

For the random set `setBer(u, p)`, which contains each element of the finite set `u` independently
with probability `p`, this file differentiates the probability of a family `S` of sets in `p`. Call
`i` pivotal for `S` at a set `s` if adding `i` to `s` and removing it from `s` differ in membership
of `S`. For an increasing family the derivative is `∑ i ∈ u, ℙ(i is pivotal)`.

The probability of `S` is the multilinear extension of its indicator, so the derivative and the
Poincaré inequality on the biased cube apply. Together they give
`ℙ(S) (1 - ℙ(S)) ≤ p (1 - p) · d/dp ℙ(S)`. So the odds of an increasing event, divided by the odds
`p / (1 - p)`, are nondecreasing in `p`, with equality for `S = {s | i ∈ s}`. The bound of
Bollobás and Thomason on the width of the critical window follows.

## Main results

* `ProbabilityTheory.setBernoulli_real_eq_multilinearExtension`: `ℙ_p(S)` as a multilinear
  extension.
* `ProbabilityTheory.hasDerivWithinAt_setBernoulli_real`: the derivative, for every family `S`.
* `IsUpperSet.hasDerivWithinAt_setBernoulli_real`: the Margulis–Russo formula.
* `ProbabilityTheory.setBernoulli_real_mem_inter_pivotalSet`: `i ∈ s` is independent of `i` being
  pivotal.
* `ProbabilityTheory.setBernoulli_real_setOf_mem_inter_sub` and
  `IsUpperSet.setBernoulli_real_setOf_mem_inter_sub`: the influence of `i` as a covariance.
* `ProbabilityTheory.setBernoulli_real_mul_one_sub_le_sum_pivotalSet`: the Poincaré inequality.
* `IsUpperSet.strictMono_setBernoulli_real`, `ProbabilityTheory.exists_setBernoulli_real_eq`:
  existence and uniqueness of the parameter at which an increasing event has a given probability.
* `IsUpperSet.setBernoulli_real_odds_mul_exp_sub_le`,
  `IsUpperSet.sub_mul_le_of_le_sum_pivotalSet`: a lower bound for the influences in terms of the
  variance makes the odds grow and bounds the width of the critical window.
* `IsUpperSet.setBernoulli_real_odds_le`: the odds inequality.
* `IsUpperSet.sub_le_of_setBernoulli_real_mem_Icc`,
  `IsUpperSet.sub_le_mul_min_of_setBernoulli_real_eq`: the Bollobás–Thomason bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 8.5 and
  Corollary 8.6.
-/

public section

open Finset Function MeasureTheory Set unitInterval

namespace ProbabilityTheory

variable {ι : Type*}

/-- The sets `s` at which `i` is **pivotal** for the family `S`: exactly one of `insert i s` and
`s \ {i}` belongs to `S`. -/
def pivotalSet (S : Set (Set ι)) (i : ι) : Set (Set ι) :=
  {s | ¬(insert i s ∈ S ↔ s \ {i} ∈ S)}

@[simp]
theorem mem_pivotalSet {S : Set (Set ι)} {i : ι} {s : Set ι} :
    s ∈ pivotalSet S i ↔ ¬(insert i s ∈ S ↔ s \ {i} ∈ S) :=
  Iff.rfl

/-- Pivotality of `i` does not change when `i` is added to the set. -/
theorem insert_mem_pivotalSet {S : Set (Set ι)} {i : ι} {s : Set ι} :
    insert i s ∈ pivotalSet S i ↔ s ∈ pivotalSet S i := by
  rw [mem_pivotalSet, mem_pivotalSet, insert_eq_of_mem (mem_insert i s),
    insert_sdiff_of_mem s (mem_singleton i)]

/-- Pivotality of `i` does not change when `i` is removed from the set. -/
theorem sdiff_singleton_mem_pivotalSet {S : Set (Set ι)} {i : ι} {s : Set ι} :
    s \ {i} ∈ pivotalSet S i ↔ s ∈ pivotalSet S i := by
  rw [mem_pivotalSet, mem_pivotalSet, insert_sdiff_singleton, _root_.sdiff_idem]

/-- For an increasing family, `i` is pivotal at `s` when adding it puts `s` in the family and
removing it takes `s` out. -/
theorem _root_.IsUpperSet.pivotalSet_eq {S : Set (Set ι)} (hS : IsUpperSet S) (i : ι) :
    pivotalSet S i = {s | insert i s ∈ S} \ {s | s \ {i} ∈ S} := by
  ext s
  have h : s \ {i} ∈ S → insert i s ∈ S := hS (sdiff_subset.trans (subset_insert i s))
  simp only [mem_pivotalSet, Set.mem_sdiff, Set.mem_ofPred_eq]
  tauto

section Cube

variable {u : Finset ι}

/-- Setting the coordinate `i` of the indicator of a subset of `u` to `true` adds `i`. -/
theorem _root_.Set.image_val_setOfPred_update_true [DecidableEq ι] (q : u → Bool) (i : u) :
    Subtype.val '' {j | update q i true j = true} =
      insert (i : ι) (Subtype.val '' {j | q j = true}) := by
  have h : {j | update q i true j = true} = insert i {j | q j = true} := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*, update_of_ne]
  rw [h, image_insert_eq]

/-- Setting the coordinate `i` of the indicator of a subset of `u` to `false` removes `i`. -/
theorem _root_.Set.image_val_setOfPred_update_false [DecidableEq ι] (q : u → Bool) (i : u) :
    Subtype.val '' {j | update q i false j = true} =
      Subtype.val '' {j | q j = true} \ {(i : ι)} := by
  have h : {j | update q i false j = true} = {j | q j = true} \ {i} := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*, update_of_ne]
  rw [h, image_sdiff Subtype.val_injective, image_singleton]

/-- The weight of the vertex `q` of the cube is the probability of the corresponding subset. -/
private theorem setBernoulli_real_singleton_image [Countable ι] (p : I) (q : u → Bool) :
    setBer((u : Set ι), p).real {Subtype.val '' {i | q i = true}} =
      ∏ i, if q i then (p : ℝ) else 1 - p := by
  have hsub : Subtype.val '' {i : u | q i = true} ⊆ u := Subtype.coe_image_subset _ _
  have h1 : (Subtype.val '' {i : u | q i = true}).ncard = #{i | q i = true} := by
    rw [ncard_image_of_injective _ Subtype.val_injective, ← ncard_coe_finset, coe_filter]
    simp
  have h2 : ((u : Set ι) \ Subtype.val '' {i : u | q i = true}).ncard = #{i | ¬q i = true} := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset u)) (fun i => q i = true)
    rw [card_univ, Fintype.card_coe] at h
    rw [ncard_sdiff' hsub u.finite_toSet, ncard_coe_finset, h1]
    omega
  rw [setBernoulli_real_singleton p hsub u.finite_toSet, h1, h2]
  simp only [prod_ite, prod_const]

end Cube

/-- A function `s → Bool` is determined by the set of elements of `s` where it is true. -/
private theorem injective_image_val_setOf_eq_true (s : Set ι) :
    Injective fun q : s → Bool => Subtype.val '' {i | q i = true} := fun _ _ h =>
  funext fun i => Bool.eq_iff_iff.2 (Set.ext_iff.1 (image_injective.2 Subtype.val_injective h) i)

variable [Countable ι]

/-- **The probability of a family of sets as a multilinear extension**: for `u` finite, `ℙ_p(S)`
is the multilinear extension of the indicator of `S` on the cube `u → Bool`, at the point with all
coordinates equal to `p`. -/
theorem setBernoulli_real_eq_multilinearExtension [DecidableEq ι] (u : Finset ι)
    (S : Set (Set ι)) (p : I) :
    setBer((u : Set ι), p).real S = multilinearExtension
      (fun q : u → Bool => S.indicator 1 (Subtype.val '' {i | q i = true})) fun _ => (p : ℝ) := by
  classical
  set img : (u → Bool) → Set ι := fun q => Subtype.val '' {i | q i = true} with himg
  have hinj : Injective img := injective_image_val_setOf_eq_true _
  have hS : {s ∈ S | s ⊆ (u : Set ι)} = ⋃ q ∈ (univ : Finset (u → Bool)), {img q} ∩ S := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, mem_iUnion, mem_inter_iff, mem_singleton_iff,
      exists_prop, true_and]
    refine ⟨fun ⟨hs, hsu⟩ => ⟨fun i => decide ((i : ι) ∈ s), ?_, hs⟩,
      fun ⟨q, hq, hs⟩ => ⟨hs, hq ▸ Subtype.coe_image_subset _ _⟩⟩
    have h : {i : u | decide ((i : ι) ∈ s) = true} = Subtype.val ⁻¹' s := by
      ext i
      exact decide_eq_true_iff
    simp only [himg, h]
    exact ((Subtype.image_preimage_coe _ s).trans (inter_eq_right.2 hsu)).symm
  have hterm (q : u → Bool) : setBer((u : Set ι), p).real ({img q} ∩ S) =
      (∏ i, if q i then (p : ℝ) else 1 - p) • S.indicator 1 (img q) := by
    by_cases h : img q ∈ S
    · rw [inter_eq_left.2 (singleton_subset_iff.2 h), indicator_of_mem h]
      simpa using setBernoulli_real_singleton_image p q
    · rw [singleton_inter_eq_empty.2 h, measureReal_empty, indicator_of_notMem h, smul_zero]
  have h : setBer((u : Set ι), p).real S =
      setBer((u : Set ι), p).real {s ∈ S | s ⊆ (u : Set ι)} :=
    congrArg ENNReal.toReal (setBernoulli_apply_eq_apply_subsets _ p S)
  rw [multilinearExtension_def, h, hS, measureReal_biUnion_finset
    (fun q _ r _ hqr => (Set.disjoint_singleton.2 (hinj.ne hqr)).mono Set.inter_subset_left
      Set.inter_subset_left)
    fun q _ => ((finite_singleton (img q)).inter_of_left S).measurableSet]
  exact sum_congr rfl fun q _ => hterm q

/-- For `u` finite, `setBer(u, p)` subtracts on nested families, with no measurability
assumption. -/
theorem setBernoulli_real_sdiff (u : Finset ι) {S T : Set (Set ι)} (h : T ⊆ S) (p : I) :
    setBer((u : Set ι), p).real (S \ T) =
      setBer((u : Set ι), p).real S - setBer((u : Set ι), p).real T := by
  classical
  simp only [setBernoulli_real_eq_multilinearExtension, indicator_sdiff h]
  exact multilinearExtension_sub _ _ _

/-- The probability of a family of sets as an integral over the cube `u → Bool` with the product
Bernoulli measure. -/
theorem setBernoulli_real_eq_integral_pi (u : Finset ι) (S : Set (Set ι))
    (p : I) :
    setBer((u : Set ι), p).real S = ∫ q : u → Bool,
      S.indicator 1 (Subtype.val '' {i | q i = true}) ∂Measure.pi fun _ => Ber(true, false, p) := by
  classical
  rw [integral_pi_bernoulliMeasure_eq_multilinearExtension,
    setBernoulli_real_eq_multilinearExtension]

/-- For `u` finite, the expectation of any function of the random set, measurable or not, as an
integral over the cube `u → Bool` with the product Bernoulli measure. -/
theorem integral_setBernoulli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Finset ι)
    (p : I) (f : Set ι → E) :
    ∫ s, f s ∂setBer((u : Set ι), p) = ∫ q : u → Bool,
      f (Subtype.val '' {i | q i = true}) ∂Measure.pi fun _ => Ber(true, false, p) := by
  have hg : MeasurableEmbedding fun q : u → Bool => Subtype.val '' {i | q i = true} :=
    ⟨injective_image_val_setOf_eq_true _, .of_discrete, fun _ _ => (toFinite _).measurableSet⟩
  rw [← hg.integral_map]
  congr 1
  ext S hS
  have h := setBernoulli_real_eq_integral_pi u S p
  rw [← hg.integral_map (g := S.indicator 1), integral_indicator_one hS] at h
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1 h

/-- **The derivative of the probability of a family of sets** in the parameter: the sum over
`i ∈ u` of `ℙ(insert i s ∈ S) - ℙ(s \ {i} ∈ S)`. -/
theorem hasDerivWithinAt_setBernoulli_real (u : Finset ι) (S : Set (Set ι)) (p : I) :
    HasDerivWithinAt (fun t => setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S)
      (∑ i ∈ u, (setBer((u : Set ι), p).real {s | insert i s ∈ S} -
        setBer((u : Set ι), p).real {s | s \ {i} ∈ S})) (Icc 0 1) p := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : (u → Bool) → ℝ,
      c = fun q => S.indicator 1 (Subtype.val '' {i | q i = true}) := ⟨_, rfl⟩
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S =
        multilinearExtension c fun _ => t := by
    rw [setBernoulli_real_eq_multilinearExtension, projIcc_of_mem _ ht, hc]
  have h := HasDerivWithinAt.multilinearExtension (s := Icc (0 : ℝ) 1) (x := (p : ℝ))
    (p := fun t (_ : u) => t) (p' := fun _ => 1)
    (fun _ => (hasDerivAt_id (p : ℝ)).hasDerivWithinAt) c
  refine (h.congr hF (hF p p.property)).congr_deriv ?_
  rw [← sum_coe_sort u]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (fun q => c (update q i true)) = fun q : u → Bool =>
      {s | insert (i : ι) s ∈ S}.indicator 1 (Subtype.val '' {j | q j = true}) := by
    funext q
    simp only [hc, image_val_setOfPred_update_true]
    rfl
  have h0 : (fun q => c (update q i false)) = fun q : u → Bool =>
      {s | s \ {(i : ι)} ∈ S}.indicator 1 (Subtype.val '' {j | q j = true}) := by
    funext q
    simp only [hc, image_val_setOfPred_update_false]
    rfl
  have hsec (T : Set (Set ι)) (b : Bool) (hT : (fun q => c (update q i b)) =
        fun q : u → Bool => T.indicator 1 (Subtype.val '' {j | q j = true})) :
      setBer((u : Set ι), p).real T =
        multilinearExtension c (update (fun _ => (p : ℝ)) i (if b then 1 else 0)) := by
    rw [setBernoulli_real_eq_multilinearExtension u T p, ← hT, multilinearExtension_comp_update]
  rw [one_smul, hsec _ true h1, hsec _ false h0]
  rfl

/-- For an increasing family the signed influence of `i` is the probability that `i` is pivotal. -/
theorem _root_.IsUpperSet.setBernoulli_real_insert_sub_sdiff {S : Set (Set ι)} (hS : IsUpperSet S)
    (u : Finset ι) (i : ι) (p : I) :
    setBer((u : Set ι), p).real {s | insert i s ∈ S} -
        setBer((u : Set ι), p).real {s | s \ {i} ∈ S} =
      setBer((u : Set ι), p).real (pivotalSet S i) := by
  have hsub : {s | s \ {i} ∈ S} ⊆ {s | insert i s ∈ S} := fun s hs =>
    hS (sdiff_subset.trans (subset_insert i s)) hs
  rw [hS.pivotalSet_eq i, setBernoulli_real_sdiff u hsub]

/-- **The Margulis–Russo formula** ([van Handel], Lemma 8.5): for an increasing family `S`, the
derivative of `ℙ_p(S)` is the sum over `i ∈ u` of the probability that `i` is pivotal. -/
theorem _root_.IsUpperSet.hasDerivWithinAt_setBernoulli_real {S : Set (Set ι)}
    (hS : IsUpperSet S) (u : Finset ι) (p : I) :
    HasDerivWithinAt (fun t => setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S)
      (∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i)) (Icc 0 1) p := by
  refine (ProbabilityTheory.hasDerivWithinAt_setBernoulli_real u S p).congr_deriv
    (sum_congr rfl fun i _ => hS.setBernoulli_real_insert_sub_sdiff u i p)

/-- The probability of an increasing family is increasing in the parameter. -/
theorem _root_.IsUpperSet.monotone_setBernoulli_real {S : Set (Set ι)} (hS : IsUpperSet S)
    (u : Finset ι) : Monotone fun p : I => setBer((u : Set ι), p).real S := by
  intro p q hpq
  set F : ℝ → ℝ := fun t => setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S with hF
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt F
      (∑ i ∈ u, setBer((u : Set ι), projIcc 0 1 zero_le_one t).real (pivotalSet S i))
      (Icc 0 1) t := by
    rw [projIcc_of_mem zero_le_one ht]
    exact hS.hasDerivWithinAt_setBernoulli_real u ⟨t, ht⟩
  have h : MonotoneOn F (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      (fun t _ => sum_nonneg fun i _ => measureReal_nonneg)
  have := h p.property q.property hpq
  simp only [hF, projIcc_val] at this
  exact this

/-- **Independence of one point and the others**: a family `T` whose membership does not depend on
`i` is independent of the event that `i` belongs to the random set. -/
theorem setBernoulli_real_setOf_mem_inter {u : Finset ι} {i : ι} (hi : i ∈ u) {T : Set (Set ι)}
    (hT₁ : ∀ s, insert i s ∈ T ↔ s ∈ T) (hT₀ : ∀ s, s \ {i} ∈ T ↔ s ∈ T) (p : I) :
    setBer((u : Set ι), p).real ({s | i ∈ s} ∩ T) = p * setBer((u : Set ι), p).real T := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : (u → Bool) → ℝ,
      d = fun q => T.indicator 1 (Subtype.val '' {j | q j = true}) := ⟨_, rfl⟩
  set i' : u := ⟨i, hi⟩
  have hinv (q : u → Bool) (b : Bool) : d (update q i' b) = d q := by
    have h : Subtype.val '' {j | update q i' b j = true} ∈ T ↔
        Subtype.val '' {j | q j = true} ∈ T := by
      cases b
      · rw [image_val_setOfPred_update_false]
        exact hT₀ _
      · rw [image_val_setOfPred_update_true]
        exact hT₁ _
    simp only [hd, indicator_apply, h, Pi.one_apply]
  have hmem : (fun q : u → Bool => ({s | i ∈ s} ∩ T).indicator (1 : Set ι → ℝ)
      (Subtype.val '' {j | q j = true})) = fun q => if q i' then d q else 0 := by
    funext q
    have h : i ∈ Subtype.val '' {j : u | q j = true} ↔ q i' = true :=
      Subtype.val_injective.mem_set_image (a := i')
    by_cases hq : q i' = true <;> simp [hd, indicator_apply, h, hq]
  rw [setBernoulli_real_eq_multilinearExtension, setBernoulli_real_eq_multilinearExtension,
    hmem, ← hd]
  exact multilinearExtension_ite_of_update_eq d i' hinv _

/-- Whether `i` belongs to the random set is independent of whether `i` is pivotal. With the
Margulis–Russo formula this gives the second expression of [van Handel], Lemma 8.5. -/
theorem setBernoulli_real_mem_inter_pivotalSet {u : Finset ι} {i : ι} (hi : i ∈ u)
    (S : Set (Set ι)) (p : I) :
    setBer((u : Set ι), p).real ({s | i ∈ s} ∩ pivotalSet S i) =
      p * setBer((u : Set ι), p).real (pivotalSet S i) :=
  setBernoulli_real_setOf_mem_inter hi (fun _ => insert_mem_pivotalSet)
    (fun _ => sdiff_singleton_mem_pivotalSet) p

/-- **The signed influence as a covariance**: for every family `S`, the covariance of the events
that the random set belongs to `S` and that it contains `i` is `p (1 - p)` times the difference of
the probabilities of `S` after inserting and after removing `i`. -/
theorem setBernoulli_real_setOf_mem_inter_sub {u : Finset ι} {i : ι} (hi : i ∈ u)
    (S : Set (Set ι)) (p : I) :
    setBer((u : Set ι), p).real ({s | i ∈ s} ∩ S) - p * setBer((u : Set ι), p).real S =
      p * (1 - p) * (setBer((u : Set ι), p).real {s | insert i s ∈ S} -
        setBer((u : Set ι), p).real {s | s \ {i} ∈ S}) := by
  have h₁ : {s | i ∈ s} ∩ S = {s | i ∈ s} ∩ {s | insert i s ∈ S} := by
    ext s
    by_cases hs : i ∈ s <;> simp [hs]
  have h₀ : S \ ({s | i ∈ s} ∩ S) =
      {s | s \ {i} ∈ S} \ ({s | i ∈ s} ∩ {s | s \ {i} ∈ S}) := by
    ext s
    by_cases hs : i ∈ s <;> simp [hs]
  have hp₁ := setBernoulli_real_setOf_mem_inter hi (T := {s | insert i s ∈ S}) (by simp) (by simp) p
  have hp₀ := setBernoulli_real_setOf_mem_inter hi (T := {s | s \ {i} ∈ S}) (by simp) (by simp) p
  have hd := congrArg setBer((u : Set ι), p).real h₀
  simp only [setBernoulli_real_sdiff u Set.inter_subset_right] at hd
  rw [hp₀, h₁, hp₁] at hd
  rw [h₁, hp₁]
  linear_combination (-p : ℝ) * hd

/-- **The influence as a covariance**: for an increasing family `S`, the covariance of the events
that the random set belongs to `S` and that it contains `i` is `p (1 - p)` times the probability
that `i` is pivotal. -/
theorem _root_.IsUpperSet.setBernoulli_real_setOf_mem_inter_sub {S : Set (Set ι)}
    (hS : IsUpperSet S) {u : Finset ι} {i : ι} (hi : i ∈ u) (p : I) :
    setBer((u : Set ι), p).real ({s | i ∈ s} ∩ S) - p * setBer((u : Set ι), p).real S =
      p * (1 - p) * setBer((u : Set ι), p).real (pivotalSet S i) := by
  rw [ProbabilityTheory.setBernoulli_real_setOf_mem_inter_sub hi S p,
    hS.setBernoulli_real_insert_sub_sdiff]

/-- The third expression of [van Handel], Lemma 8.5: `i` is pivotal and absent with probability
`(1 - p) ℙ(i is pivotal)`. -/
theorem setBernoulli_real_pivotalSet_sdiff_mem {u : Finset ι} {i : ι} (hi : i ∈ u)
    (S : Set (Set ι)) (p : I) :
    setBer((u : Set ι), p).real (pivotalSet S i \ {s | i ∈ s}) =
      (1 - p) * setBer((u : Set ι), p).real (pivotalSet S i) := by
  have h : pivotalSet S i \ {s | i ∈ s} = pivotalSet S i \ ({s | i ∈ s} ∩ pivotalSet S i) :=
    (sdiff_inter_self_eq_sdiff ..).symm
  rw [h, setBernoulli_real_sdiff u Set.inter_subset_right,
    setBernoulli_real_mem_inter_pivotalSet hi]
  ring

/-- **The Poincaré inequality for the random set**: the variance of the indicator of `S` is at most
`p (1 - p)` times the total probability of pivotality. -/
theorem setBernoulli_real_mul_one_sub_le_sum_pivotalSet (u : Finset ι) (S : Set (Set ι)) (p : I) :
    setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) ≤
      p * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : (u → Bool) → ℝ,
      c = fun q => S.indicator 1 (Subtype.val '' {i | q i = true}) := ⟨_, rfl⟩
  have h := multilinearExtension_sq_sub_sq_le c (p := fun _ => (p : ℝ)) fun _ => p.property
  have hsq : (fun q => c q ^ 2) = c := by
    funext q
    by_cases hq : Subtype.val '' {i | q i = true} ∈ S <;> simp [hc, hq]
  have hpiv (i : u) : (fun q => (c (update q i true) - c (update q i false)) ^ 2) =
      fun q => (pivotalSet S i).indicator 1 (Subtype.val '' {j | q j = true}) := by
    funext q
    simp only [hc, image_val_setOfPred_update_true, image_val_setOfPred_update_false]
    by_cases h1 : insert (i : ι) (Subtype.val '' {j | q j = true}) ∈ S <;>
      by_cases h0 : Subtype.val '' {j | q j = true} \ {(i : ι)} ∈ S <;>
      simp [h1, h0]
  rw [hsq] at h
  simp only [hpiv] at h
  rw [← sum_coe_sort u, mul_sum]
  simp only [setBernoulli_real_eq_multilinearExtension, ← hc]
  refine le_of_eq_of_le ?_ h
  ring

/-- An increasing family that does not contain `u` has probability zero. -/
theorem setBernoulli_real_eq_zero {S : Set (Set ι)} (hS : IsUpperSet S) {u : Set ι}
    (hu : u ∉ S) (p : I) : setBer(u, p).real S = 0 := by
  have h : {s ∈ S | s ⊆ u} = ∅ := eq_empty_of_forall_notMem fun s hs => hu (hS hs.2 hs.1)
  rw [measureReal_def, setBernoulli_apply_eq_apply_subsets, h]
  simp

/-- A nontrivial event has probability strictly between `0` and `1` for `p` in `(0, 1)`. -/
theorem setBernoulli_real_mem_Ioo {S : Set (Set ι)} {u : Finset ι}
    (hu : (u : Set ι) ∈ S) (h0 : ∅ ∉ S) {p : I} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    setBer((u : Set ι), p).real S ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · refine lt_of_lt_of_le ?_ (measureReal_mono (singleton_subset_iff.2 hu))
    rw [setBernoulli_real_singleton p subset_rfl u.finite_toSet]
    simpa using pow_pos hp.1 _
  · have h : (0 : ℝ) < setBer((u : Set ι), p).real Sᶜ := by
      refine lt_of_lt_of_le ?_ (measureReal_mono (singleton_subset_iff.2 (mem_compl h0)))
      rw [setBernoulli_real_singleton p (Set.empty_subset _) u.finite_toSet, ncard_empty, pow_zero,
        one_mul]
      exact pow_pos (sub_pos.2 hp.2) _
    have h1 : S ⊆ {∅}ᶜ := fun s hs h => h0 (mem_singleton_iff.1 h ▸ hs)
    have h2 : setBer((u : Set ι), p).real S ≤ setBer((u : Set ι), p).real {∅}ᶜ :=
      measureReal_mono h1
    have h3 : (0 : ℝ) < setBer((u : Set ι), p).real {∅} := by
      rw [setBernoulli_real_singleton p (Set.empty_subset _) u.finite_toSet, ncard_empty, pow_zero,
        one_mul]
      exact pow_pos (sub_pos.2 hp.2) _
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _)] at h2
    linarith only [h2, h3]

/-- **An increasing event has strictly increasing probability** on the whole of `[0, 1]`, if it
contains `u` and does not contain `∅`. -/
theorem _root_.IsUpperSet.strictMono_setBernoulli_real {S : Set (Set ι)} (hS : IsUpperSet S)
    {u : Finset ι} (hu : (u : Set ι) ∈ S) (h0 : ∅ ∉ S) :
    StrictMono fun p : I => setBer((u : Set ι), p).real S := by
  intro p q hpq
  have h : StrictMonoOn (fun t : ℝ => setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S)
      (Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (f' := fun t => ∑ i ∈ u,
        setBer((u : Set ι), projIcc 0 1 zero_le_one t).real (pivotalSet S i))
      (fun t ht => (ProbabilityTheory.hasDerivWithinAt_setBernoulli_real u S
        ⟨t, ht⟩).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    all_goals
      rw [interior_Icc] at ht
      have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      simp only [projIcc_of_mem _ htI]
    · exact (hS.hasDerivWithinAt_setBernoulli_real u ⟨t, htI⟩).mono interior_subset
    have hmem := setBernoulli_real_mem_Ioo hu h0 (p := ⟨t, htI⟩) ht
    exact pos_of_mul_pos_right
      ((mul_pos hmem.1 (sub_pos.2 hmem.2)).trans_le
        (setBernoulli_real_mul_one_sub_le_sum_pivotalSet u S ⟨t, htI⟩))
      (mul_nonneg ht.1.le (sub_nonneg.2 ht.2.le))
  simpa only [projIcc_val] using h p.property q.property hpq

/-- **Every probability is attained**: if the family contains `u` and does not contain `∅`, then
for every `c ∈ [0, 1]` some parameter gives it probability `c`. -/
theorem exists_setBernoulli_real_eq {S : Set (Set ι)} {u : Finset ι} (hu : (u : Set ι) ∈ S)
    (h0 : ∅ ∉ S) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ p : I, setBer((u : Set ι), p).real S = c := by
  set F : ℝ → ℝ := fun t => setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S with hF
  have hcont : ContinuousOn F (Icc 0 1) := fun t ht =>
    (hasDerivWithinAt_setBernoulli_real u S ⟨t, ht⟩).continuousWithinAt
  have hF0 : F 0 = 0 := by
    have h : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
    simp only [hF, h]
    simp [setBernoulli_zero, measureReal_def, h0]
  have hF1 : F 1 = 1 := by
    have h : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
    simp only [hF, h]
    simp [setBernoulli_one, measureReal_def, hu]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hcont (by rwa [hF0, hF1])
  exact ⟨_, ht⟩

/-- **The growth of the odds of an increasing event**: if the sum of the influences is at least
`h' t` times the variance `ℙ_t(S) (1 - ℙ_t(S))`, where `h'` is the derivative of `h`, then between
`p` and `q` the odds of `S` grow at least by the factor `exp (h q - h p)`. -/
theorem _root_.IsUpperSet.setBernoulli_real_odds_mul_exp_sub_le {S : Set (Set ι)}
    (hS : IsUpperSet S) (u : Finset ι) {p q : I} (hpq : p ≤ q) {h h' : ℝ → ℝ}
    (hh : ∀ t ∈ Icc p q, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → HasDerivAt h (h' t) t)
    (hle : ∀ t ∈ Icc p q, (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      h' t * (setBer((u : Set ι), t).real S * (1 - setBer((u : Set ι), t).real S)) ≤
        ∑ i ∈ u, setBer((u : Set ι), t).real (pivotalSet S i)) :
    setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), q).real S) * Real.exp (h q - h p) ≤
      setBer((u : Set ι), q).real S * (1 - setBer((u : Set ι), p).real S) := by
  have hnonneg : 0 ≤ setBer((u : Set ι), q).real S * (1 - setBer((u : Set ι), p).real S) :=
    mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one)
  by_cases hu : (u : Set ι) ∈ S
  swap
  · simp [setBernoulli_real_eq_zero hS hu]
  by_cases h0 : ∅ ∈ S
  · have : S = univ := eq_univ_of_forall fun s => hS (Set.empty_subset s) h0
    simp [this]
  rcases eq_or_lt_of_le p.property.1 with hp0 | hp0
  · refine Eq.trans_le ?_ hnonneg
    have : p = 0 := Subtype.ext hp0.symm
    simp [this, setBernoulli_zero, measureReal_def, h0]
  rcases eq_or_lt_of_le q.property.2 with hq1 | hq1
  · refine Eq.trans_le ?_ hnonneg
    have : q = 1 := Subtype.ext hq1
    simp [this, setBernoulli_one, measureReal_def, hu]
  have hpq' : (p : ℝ) ≤ q := hpq
  have hIoo {t : ℝ} (ht : t ∈ Icc (p : ℝ) q) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨hp0.trans_le ht.1, ht.2.trans_lt hq1⟩
  have hIcc {t : ℝ} (ht : t ∈ Icc (p : ℝ) q) : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hIoo ht)
  have hmono := monotoneOn_log_sub_log_one_sub_sub (convex_Icc (p : ℝ) q)
    (g := fun t => setBer((u : Set ι), projIcc 0 1 zero_le_one t).real S)
    (g' := fun t => ∑ i ∈ u,
      setBer((u : Set ι), projIcc 0 1 zero_le_one t).real (pivotalSet S i))
    (fun t ht => by
      simp only [projIcc_of_mem _ (hIcc ht)]
      exact (hS.hasDerivWithinAt_setBernoulli_real u ⟨t, hIcc ht⟩).hasDerivAt
        (Icc_mem_nhds (hIoo ht).1 (hIoo ht).2))
    (fun t ht => hh ⟨t, hIcc ht⟩ ht (hIoo ht))
    (fun t ht => setBernoulli_real_mem_Ioo hu h0
      (by simpa only [projIcc_of_mem _ (hIcc ht)] using hIoo ht))
    (fun t ht => by
      simpa only [projIcc_of_mem _ (hIcc ht)] using hle ⟨t, hIcc ht⟩ ht (hIoo ht))
    (left_mem_Icc.2 hpq') (right_mem_Icc.2 hpq') hpq'
  simp only [projIcc_val] at hmono
  have hPp := setBernoulli_real_mem_Ioo hu h0 (hIoo (left_mem_Icc.2 hpq'))
  have hPq := setBernoulli_real_mem_Ioo hu h0 (hIoo (right_mem_Icc.2 hpq'))
  have ha1 := sub_pos.2 hPp.2
  have hb1 := sub_pos.2 hPq.2
  refine (Real.log_le_log_iff (mul_pos (mul_pos hPp.1 hb1) (Real.exp_pos _))
    (mul_pos hPq.1 ha1)).1 ?_
  rw [Real.log_mul (mul_pos hPp.1 hb1).ne' (Real.exp_pos _).ne', Real.log_mul hPp.1.ne' hb1.ne',
    Real.log_exp, Real.log_mul hPq.1.ne' ha1.ne']
  linarith only [hmono]

/-- **The width of the critical window of an increasing event**: if between `p` and `q` the sum of
the influences is at least `c` times the variance, `ℙ_p(S) ≥ ε` and `ℙ_q(S) ≤ 1 - ε`, then
`(q - p) c ≤ 2 log ((1 - ε) / ε)`. -/
theorem _root_.IsUpperSet.sub_mul_le_of_le_sum_pivotalSet {S : Set (Set ι)}
    (hS : IsUpperSet S) (u : Finset ι) {p q : I} (hpq : p ≤ q) {c : ℝ}
    (hle : ∀ t ∈ Icc p q, (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      c * (setBer((u : Set ι), t).real S * (1 - setBer((u : Set ι), t).real S)) ≤
        ∑ i ∈ u, setBer((u : Set ι), t).real (pivotalSet S i))
    {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ setBer((u : Set ι), p).real S)
    (hq : setBer((u : Set ι), q).real S ≤ 1 - ε) :
    ((q : ℝ) - p) * c ≤ 2 * Real.log ((1 - ε) / ε) := by
  have h := hS.setBernoulli_real_odds_mul_exp_sub_le u hpq (h := fun t => c * t)
    (h' := fun _ => c) (fun t _ _ => by simpa using (hasDerivAt_id (t : ℝ)).const_mul c) hle
  have hb0 : 0 ≤ setBer((u : Set ι), q).real S := measureReal_nonneg
  have ha1 : 0 ≤ 1 - setBer((u : Set ι), p).real S := sub_nonneg.2 measureReal_le_one
  have h1 : ε * ε * Real.exp (c * q - c * p) ≤ (1 - ε) * (1 - ε) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul hp (by linarith only [hq]) hε.le (hε.le.trans hp))
      (Real.exp_pos _).le).trans h).trans
        (mul_le_mul hq (by linarith only [hp]) ha1 (hb0.trans hq))
  have h2 : Real.exp (c * q - c * p) ≤ ((1 - ε) / ε) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hε 2)]
    linarith only [h1]
  have h3 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h2)).2 h2
  rw [Real.log_pow] at h3
  push_cast at h3
  linarith only [h3]

/-- **The odds inequality**: for an increasing family, the odds of `S` divided by the odds
`p / (1 - p)` are nondecreasing in `p`. Equality holds for `S = {s | i ∈ s}`. -/
theorem _root_.IsUpperSet.setBernoulli_real_odds_le {S : Set (Set ι)} (hS : IsUpperSet S)
    (u : Finset ι) {p q : I} (hpq : p ≤ q) :
    setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), q).real S) * (q * (1 - p)) ≤
      setBer((u : Set ι), q).real S * (1 - setBer((u : Set ι), p).real S) * (p * (1 - q)) := by
  by_cases hu : (u : Set ι) ∈ S
  swap
  · simp [setBernoulli_real_eq_zero hS hu]
  by_cases h0 : ∅ ∈ S
  · have : S = univ := eq_univ_of_forall fun s => hS (Set.empty_subset s) h0
    simp [this]
  rcases eq_or_lt_of_le p.property.1 with hp0 | hp0
  · have : p = 0 := Subtype.ext hp0.symm
    simp [this, setBernoulli_zero, measureReal_def, h0]
  rcases eq_or_lt_of_le q.property.2 with hq1 | hq1
  · have : q = 1 := Subtype.ext hq1
    simp [this, setBernoulli_one, measureReal_def, hu]
  have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 (lt_of_le_of_lt hpq hq1)
  have hq0 : (0 : ℝ) < q := hp0.trans_le hpq
  have hq1' : (0 : ℝ) < 1 - q := sub_pos.2 hq1
  have h := hS.setBernoulli_real_odds_mul_exp_sub_le u hpq
    (h := fun t => Real.log t - Real.log (1 - t)) (h' := fun t => 1 / (t * (1 - t)))
    (fun t _ ht => ?_) fun t _ ht => ?_
  · have he : Real.exp (Real.log q - Real.log (1 - q) - (Real.log p - Real.log (1 - p))) =
        q * (1 - p) / (p * (1 - q)) := by
      simp only [Real.exp_sub, Real.exp_log hq0, Real.exp_log hq1', Real.exp_log hp0,
        Real.exp_log hp1]
      field_simp
    rw [he, ← mul_div_assoc, div_le_iff₀ (mul_pos hp0 hq1')] at h
    exact h
  · have h3 : (t : ℝ) ≠ 0 := ht.1.ne'
    have h4 : 1 - (t : ℝ) ≠ 0 := (sub_pos.2 ht.2).ne'
    refine (((hasDerivAt_id (t : ℝ)).log h3).sub
      (((hasDerivAt_id (t : ℝ)).const_sub 1).log h4)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos ht.1 (sub_pos.2 ht.2)),
      mul_comm (∑ i ∈ u, _)]
    exact setBernoulli_real_mul_one_sub_le_sum_pivotalSet u S t

/-- **The Bollobás–Thomason bound** on the width of the critical window of an increasing event:
if `ℙ_p(S) ≥ ε` and `ℙ_q(S) ≤ 1 - ε`, then `q - p ≤ (((1 - ε) / ε)² - 1) p (1 - q)`. -/
theorem _root_.IsUpperSet.sub_le_of_setBernoulli_real_mem_Icc {S : Set (Set ι)}
    (hS : IsUpperSet S) (u : Finset ι) {p q : I} (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hp : ε ≤ setBer((u : Set ι), p).real S) (hq : setBer((u : Set ι), q).real S ≤ 1 - ε) :
    (q : ℝ) - p ≤ (((1 - ε) / ε) ^ 2 - 1) * (p * (1 - q)) := by
  have h := hS.setBernoulli_real_odds_le u hpq
  set a := setBer((u : Set ι), p).real S
  set b := setBer((u : Set ι), q).real S
  have ha1 : a ≤ 1 := measureReal_le_one
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hqp : (0 : ℝ) ≤ q * (1 - p) := mul_nonneg q.property.1 (sub_nonneg.2 p.property.2)
  have hpq' : (0 : ℝ) ≤ p * (1 - q) := mul_nonneg p.property.1 (sub_nonneg.2 q.property.2)
  have h1 : ε * ε * (q * (1 - p)) ≤ (1 - ε) * (1 - ε) * (p * (1 - q)) :=
    calc ε * ε * (q * (1 - p)) ≤ a * (1 - b) * (q * (1 - p)) := by
          refine mul_le_mul_of_nonneg_right ?_ hqp
          exact mul_le_mul hp (by linarith only [hq]) hε.le (hε.le.trans hp)
      _ ≤ b * (1 - a) * (p * (1 - q)) := h
      _ ≤ (1 - ε) * (1 - ε) * (p * (1 - q)) := by
          refine mul_le_mul_of_nonneg_right ?_ hpq'
          exact mul_le_mul hq (by linarith only [hp]) (sub_nonneg.2 ha1) (hb0.trans hq)
  have h2 : (q : ℝ) * (1 - p) ≤ ((1 - ε) / ε) ^ 2 * (p * (1 - q)) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε 2)]
    linarith only [h1]
  linarith only [h2]

/-- **The Bollobás–Thomason theorem** ([van Handel], Corollary 8.6): if `a`, `c`, `b` are
parameters at which the increasing event `S` has probability `ε`, `1 / 2` and `1 - ε`, then the
width `b - a` of the critical window is at most a constant times `min c (1 - c)`. The hypotheses
force `S` to be nontrivial, and `ProbabilityTheory.exists_setBernoulli_real_eq` provides `a`, `c`
and `b`. -/
theorem _root_.IsUpperSet.sub_le_mul_min_of_setBernoulli_real_eq {S : Set (Set ι)}
    (hS : IsUpperSet S) (u : Finset ι) {a c b : I} {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (ha : setBer((u : Set ι), a).real S = ε) (hc : setBer((u : Set ι), c).real S = 1 / 2)
    (hb : setBer((u : Set ι), b).real S = 1 - ε) :
    a ≤ c ∧ c ≤ b ∧ (b : ℝ) - a ≤ (((1 - ε) / ε) ^ 2 - 1) * min (c : ℝ) (1 - c) := by
  have hu : (u : Set ι) ∈ S := by
    by_contra hu
    rw [setBernoulli_real_eq_zero hS hu] at ha
    exact hε.ne ha
  have h0 : ∅ ∉ S := fun h0 => by
    have : S = univ := eq_univ_of_forall fun s => hS (Set.empty_subset s) h0
    rw [this, probReal_univ] at ha
    linarith only [ha, hε2]
  have hm := hS.strictMono_setBernoulli_real hu h0
  have hac : a ≤ c := hm.le_iff_le.1 (ha.le.trans (hε2.trans hc.ge))
  have hcb : c ≤ b :=
    hm.le_iff_le.1 (hc.le.trans (le_trans (by linarith only [hε2]) hb.ge))
  refine ⟨hac, hcb, (hS.sub_le_of_setBernoulli_real_mem_Icc u (hac.trans hcb) hε ha.ge
    hb.le).trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) ?_)⟩
  · exact (mul_le_of_le_one_right a.property.1 (sub_le_self 1 b.property.1)).trans hac
  · exact (mul_le_of_le_one_left (sub_nonneg.2 b.property.2) a.property.2).trans
      (sub_le_sub_left (show (c : ℝ) ≤ b from hcb) 1)
  · exact sub_nonneg.2 (one_le_pow₀ ((one_le_div hε).2 (by linarith only [hε2])))

end ProbabilityTheory
