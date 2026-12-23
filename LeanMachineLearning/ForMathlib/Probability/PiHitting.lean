/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Whether one of many independent samples hits its target

For independent `x i ∼ μ i`, `i ∈ ι`, no sample lies in its set `A i` with probability
`∏ i, (1 - μ i (A i))`. Hence, along a sequence of families, some sample hits with probability
tending to one if the expected number of hits `∑ i, μ i (A i)` tends to infinity, and with
probability tending to zero if it tends to zero. The samples need not be identically
distributed.

## Main results

* `MeasureTheory.measureReal_pi_forall_notMem`: the probability that no sample hits.
* `MeasureTheory.tendsto_measureReal_pi_forall_notMem`,
  `MeasureTheory.tendsto_measureReal_pi_exists_mem`: the two limits.
* `MeasureTheory.measureReal_pi_forall_exists_mem`: the probability that every one of several
  targets is hit, by inclusion–exclusion, and
  `MeasureTheory.measureReal_pi_forall_exists_mem_of_disjoint` for identically distributed
  samples and disjoint targets of equal mass (the coupon collector).
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace MeasureTheory

/-- The probability that no sample lies in its set. -/
theorem measureReal_pi_forall_notMem {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : ∀ i, Set (X i)} (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi μ).real {x | ∀ i, x i ∉ A i} = ∏ i, (1 - (μ i).real (A i)) := by
  have hset : {x : ∀ i, X i | ∀ i, x i ∉ A i} = Set.univ.pi fun i => (A i)ᶜ := by
    ext x
    simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hA i)

variable {α : Type*} {l : Filter α} {ι : α → Type*} {X : ∀ n, ι n → Type*} [∀ n, Fintype (ι n)]
  [∀ n i, MeasurableSpace (X n i)] {μ : ∀ n i, Measure (X n i)}
  [∀ n i, IsProbabilityMeasure (μ n i)] {A : ∀ n i, Set (X n i)}

/-- **Many expected hits**: if `∑ i, μ i (A i) → ∞`, some sample hits with high probability. -/
theorem tendsto_measureReal_pi_forall_notMem (hA : ∀ n i, MeasurableSet (A n i))
    (h : Tendsto (fun n => ∑ i, (μ n i).real (A n i)) l atTop) :
    Tendsto (fun n => (Measure.pi (μ n)).real {x | ∀ i, x i ∉ A n i}) l (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (tendsto_exp_neg_atTop_nhds_zero.comp h)
  rw [measureReal_pi_forall_notMem (μ n) (hA n), Function.comp_apply, ← sum_neg_distrib,
    exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.2 measureReal_le_one)
    fun _ _ => one_sub_le_exp_neg _

/-- **Few expected hits**: if `∑ i, μ i (A i) → 0`, no sample hits with high probability. -/
theorem tendsto_measureReal_pi_exists_mem
    (h : Tendsto (fun n => ∑ i, (μ n i).real (A n i)) l (𝓝 0)) :
    Tendsto (fun n => (Measure.pi (μ n)).real {x | ∃ i, x i ∈ A n i}) l (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  have hset : {x : ∀ i, X n i | ∃ i, x i ∈ A n i} = ⋃ i, Function.eval i ⁻¹' A n i := by
    ext x
    simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun i _ => ?_)
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measurePreserving_eval (μ n) i).measure_preimage_le _)

/-- **Every target is hit**: inclusion–exclusion over the set of targets that are missed. -/
theorem measureReal_pi_forall_exists_mem {ι κ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset κ) {A : κ → ∀ i, Set (X i)} (hA : ∀ a i, MeasurableSet (A a i)) :
    (Measure.pi μ).real {x | ∀ a ∈ S, ∃ i, x i ∈ A a i} =
      ∑ T ∈ S.powerset, (-1) ^ #T * ∏ i, (1 - (μ i).real (⋃ a ∈ T, A a i)) := by
  classical
  have hU (T : Finset κ) (i : ι) : MeasurableSet (⋃ a ∈ T, A a i) :=
    T.measurableSet_biUnion fun a _ => hA a i
  have hmeas (T : Finset κ) : MeasurableSet {x : ∀ i, X i | ∀ i, x i ∉ ⋃ a ∈ T, A a i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (hU T i).compl.preimage (measurable_pi_apply i)
  have hset : MeasurableSet {x : ∀ i, X i | ∀ a ∈ S, ∃ i, x i ∈ A a i} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact S.measurableSet_biInter fun a _ =>
      MeasurableSet.iUnion fun i => (hA a i).preimage (measurable_pi_apply i)
  have hind (x : ∀ i, X i) :
      {x : ∀ i, X i | ∀ a ∈ S, ∃ i, x i ∈ A a i}.indicator (1 : (∀ i, X i) → ℝ) x =
        ∑ T ∈ S.powerset, (-1) ^ #T *
          {x : ∀ i, X i | ∀ i, x i ∉ ⋃ a ∈ T, A a i}.indicator 1 x := by
    have hprod (T : Finset κ) : (∏ a ∈ T, if ∀ i, x i ∉ A a i then (1 : ℝ) else 0) =
        if ∀ i, x i ∉ ⋃ a ∈ T, A a i then 1 else 0 := by
      rw [prod_boole]
      refine if_congr ?_ rfl rfl
      simp only [Set.mem_iUnion, not_exists]
      exact ⟨fun h i a ha => h a ha i, fun h a ha i => h i a ha⟩
    have hsplit : (∏ a ∈ S, (1 - if ∀ i, x i ∉ A a i then (1 : ℝ) else 0)) =
        if ∀ a ∈ S, ∃ i, x i ∈ A a i then 1 else 0 := by
      rw [← prod_boole]
      refine prod_congr rfl fun a _ => ?_
      by_cases h : ∃ i, x i ∈ A a i
      · rw [ite_eq_left h, ite_eq_right (by simpa using h), sub_zero]
      · rw [ite_eq_right h, ite_eq_left (by simpa using h), sub_self]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [← hsplit]
    simp_rw [sub_eq_neg_add, prod_add, prod_const_one, mul_one, prod_neg, hprod]
  rw [← integral_indicator_one hset, integral_congr_ae (ae_of_all _ hind),
    integral_finsetSum _ fun T _ => ((integrable_const 1).indicator (hmeas T)).const_mul _]
  refine sum_congr rfl fun T _ => ?_
  rw [integral_const_mul, integral_indicator_one (hmeas T),
    measureReal_pi_forall_notMem μ (hU T)]

/-- **The coupon collector**: `card ι` independent samples of `ν` hit all of `#S` disjoint targets
of mass `p` with the probability given by inclusion–exclusion. -/
theorem measureReal_pi_forall_exists_mem_of_disjoint {ι κ X : Type*} [Fintype ι]
    [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (S : Finset κ) {A : κ → Set X}
    (hA : ∀ a, MeasurableSet (A a)) (hd : (S : Set κ).PairwiseDisjoint A) {p : ℝ}
    (hp : ∀ a ∈ S, ν.real (A a) = p) :
    (Measure.pi fun _ : ι => ν).real {x | ∀ a ∈ S, ∃ i, x i ∈ A a} =
      ∑ r ∈ range (#S + 1), (-1) ^ r * (#S).choose r * (1 - r * p) ^ Fintype.card ι := by
  have hmass (T : Finset κ) (hT : T ∈ S.powerset) : ν.real (⋃ a ∈ T, A a) = #T * p := by
    rw [mem_powerset] at hT
    rw [measureReal_biUnion_finset (hd.subset (coe_subset.2 hT)) fun a _ => hA a,
      sum_congr rfl fun a ha => hp a (hT ha), sum_const, nsmul_eq_mul]
  rw [measureReal_pi_forall_exists_mem (fun _ : ι => ν) S fun a _ => hA a]
  rw [sum_congr rfl fun T hT => by rw [prod_const, card_univ, hmass T hT],
    sum_powerset_apply_card (fun r => (-1 : ℝ) ^ r * (1 - r * p) ^ Fintype.card ι)]
  refine sum_congr rfl fun r _ => ?_
  rw [nsmul_eq_mul]
  ring

end MeasureTheory
