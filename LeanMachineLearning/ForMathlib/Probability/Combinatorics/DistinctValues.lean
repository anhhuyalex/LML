/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestConfiguration

/-!
# The number of distinct values of independent random variables

Let `x i`, `i ∈ ι`, be independent random variables with values in `β`, not necessarily with the
same law, and let `N` be the number of their distinct values. It is the size of the largest set of
indices with pairwise different values, so the theorems on largest configurations
(`LargestConfiguration.lean`) apply: the variance is at most `E N`, the upper tail has Bernstein's
form, the lower tail has the variance proxy `E N`, and both tails have the variance proxy `sup N`.

If `x i` is the bin of the ball `i`, then `N` is the number of occupied bins, and `|β| - N` is the
number of empty bins.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_card_image`: the variance proxy `sup N`.
* `ProbabilityTheory.hasSubgaussianMGF_card_image_div_four`: the variance proxy `|ι| / 4` from
  McDiarmid's inequality.
* `ProbabilityTheory.variance_card_image_le`: the variance is at most `E N`.
* `ProbabilityTheory.measureReal_integral_card_image_add_le`,
  `ProbabilityTheory.measureReal_card_image_le_sub_le`: the two tails in terms of `E N`.
* `ProbabilityTheory.integral_card_compl_image`,
  `ProbabilityTheory.integral_card_compl_image_uniformOn`: the mean number of values that do not
  occur, and of empty bins.
* `ProbabilityTheory.variance_card_image_eq`: the exact variance for a finite set of values.
* `ProbabilityTheory.tendsto_integral_card_image_div`: the mean number of distinct values of a
  discrete sample is `o(n)`.
* `ProbabilityTheory.hasSubgaussianMGF_card_compl_image`: the number of empty bins is sub-Gaussian
  with the variance proxy `min (|ι| / 4) |β|`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.7.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.8.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal Topology

public section

variable {ι β : Type*} [Fintype ι] [DecidableEq β]

/-- The number of distinct values of `x` is the size of the largest set of indices with pairwise
different values. -/
theorem Finset.isGreatest_card_image_univ (x : ι → β) :
    IsGreatest {n | ∃ s : Finset ι, (s : Set ι).Pairwise (fun i j ↦ x i ≠ x j) ∧ #s = n}
      #(univ.image x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, -, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) Set.univ
      (univ.image x) (by intro b; simp)
    exact ⟨s, Set.injOn_iff_pairwise_ne.1 hinj, by rw [← himg, card_image_of_injOn hinj]⟩
  · rintro n ⟨s, hs, rfl⟩
    rw [← card_image_of_injOn (Set.injOn_iff_pairwise_ne.2 hs)]
    exact card_le_card (image_subset_image (subset_univ s))

variable [MeasurableSpace β]

omit [Fintype ι] [DecidableEq β] in
/-- The sets of points with pairwise different coordinates are measurable. -/
private theorem measurableSet_setOf_pairwise_ne [MeasurableEq β] (s : Finset ι) :
    MeasurableSet {x : ι → β | (s : Set ι).Pairwise fun i j ↦ x i ≠ x j} :=
  measurableSet_setOf_pairwise (α := fun _ ↦ β) (R := fun _ _ a b ↦ a ≠ b)
    (fun _ _ _ ↦ (measurableSet_eq_fun measurable_fst measurable_snd).compl) s

/-- The number of distinct values is a measurable function. -/
@[fun_prop]
theorem measurable_card_image_univ [MeasurableEq β] :
    Measurable fun x : ι → β ↦ (#(univ.image x) : ℝ) :=
  measurable_from_top.comp
    (measurable_of_isGreatest measurableSet_setOf_pairwise_ne isGreatest_card_image_univ)

namespace ProbabilityTheory

variable (P : ι → Measure β) [∀ i, IsProbabilityMeasure (P i)]

/-- **McDiarmid's inequality for the number of distinct values** of independent random variables:
the variance proxy is a quarter of the number of variables. -/
theorem hasSubgaussianMGF_card_image_div_four [MeasurableEq β] :
    HasSubgaussianMGF (fun x ↦ (#(univ.image x) : ℝ) - ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P)
      (Fintype.card ι / 4) (Measure.pi P) :=
  hasSubgaussianMGF_div_four_of_isGreatest P measurableSet_setOf_pairwise_ne
    (antitone_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b)
    (dependsOn_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b) isGreatest_card_image_univ

/-- **Talagrand's inequality for the number of distinct values** of independent random variables:
the variance proxy is an upper bound of that number. -/
theorem hasSubgaussianMGF_card_image [StandardBorelSpace β] {v : ℝ≥0}
    (hv : ∀ᵐ x ∂Measure.pi P, (#(univ.image x) : ℝ) ≤ v) :
    HasSubgaussianMGF (fun x ↦ (#(univ.image x) : ℝ) - ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P)
      v (Measure.pi P) :=
  hasSubgaussianMGF_of_isGreatest P measurableSet_setOf_pairwise_ne
    (antitone_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b)
    (dependsOn_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b) isGreatest_card_image_univ hv

/-- **The variance of the number of distinct values** is at most its mean. -/
theorem variance_card_image_le [MeasurableEq β] :
    Var[fun x ↦ (#(univ.image x) : ℝ); Measure.pi P] ≤ ∫ x, (#(univ.image x) : ℝ) ∂Measure.pi P :=
  variance_le_integral_of_isGreatest P measurableSet_setOf_pairwise_ne
    (antitone_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b)
    (dependsOn_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b) isGreatest_card_image_univ

/-- **The upper tail of the number of distinct values**, in Bernstein's form. -/
theorem measureReal_integral_card_image_add_le [MeasurableEq β] {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P + t ≤ #(univ.image x)} ≤
      Real.exp (-t ^ 2 / (2 * (∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P + t / 3))) :=
  measureReal_integral_add_le_of_isGreatest P measurableSet_setOf_pairwise_ne
    (antitone_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b)
    (dependsOn_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b) isGreatest_card_image_univ ht

/-- **The lower tail of the number of distinct values** has its mean as variance proxy. -/
theorem measureReal_card_image_le_sub_le [MeasurableEq β] {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (#(univ.image x) : ℝ) ≤
        ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P)) :=
  measureReal_le_integral_sub_of_isGreatest P measurableSet_setOf_pairwise_ne
    (antitone_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b)
    (dependsOn_setOf_pairwise fun _ _ (a b : β) ↦ a ≠ b) isGreatest_card_image_univ ht

omit [MeasurableSpace β] in
/-- The number of values that do not occur, as a sum of indicators. -/
private theorem card_compl_image_eq_sum_indicator [Fintype β] (x : ι → β) :
    (#(univ.image x)ᶜ : ℝ) =
      ∑ b : β, (Set.univ.pi fun _ : ι ↦ ({b}ᶜ : Set β)).indicator (1 : (ι → β) → ℝ) x := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, sum_boole]
  congr 2
  ext b
  simp [Set.mem_pi]

omit [DecidableEq β] in
/-- The probability that all variables avoid a finite set. -/
private theorem integrable_and_integral_indicator_pi_compl [MeasurableSingletonClass β]
    (s : Finset β) : Integrable
        ((Set.univ.pi fun _ : ι ↦ ((s : Set β)ᶜ)).indicator (1 : (ι → β) → ℝ)) (Measure.pi P) ∧
      ∫ x, (Set.univ.pi fun _ : ι ↦ ((s : Set β)ᶜ)).indicator (1 : (ι → β) → ℝ) x ∂Measure.pi P =
        ∏ i, (1 - (P i).real s) := by
  have hS : MeasurableSet (Set.univ.pi fun _ : ι ↦ ((s : Set β)ᶜ)) :=
    .univ_pi fun _ ↦ s.measurableSet.compl
  refine ⟨(integrable_const (1 : ℝ)).indicator hS, ?_⟩
  rw [integral_indicator_one hS, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ ↦ probReal_compl_eq_one_sub s.measurableSet

/-- **The mean number of values that do not occur** among independent random variables. -/
theorem integral_card_compl_image [Fintype β] [MeasurableSingletonClass β] :
    ∫ x, (#(univ.image x)ᶜ : ℝ) ∂Measure.pi P = ∑ b, ∏ i, (1 - (P i).real {b}) := by
  have h (b : β) := integrable_and_integral_indicator_pi_compl P {b}
  simp only [coe_singleton] at h
  simp only [card_compl_image_eq_sum_indicator]
  rw [integral_finsetSum _ fun b _ ↦ (h b).1]
  exact sum_congr rfl fun b _ ↦ (h b).2

/-- **The variance of the number of distinct values** of independent random variables in a finite
set (Boucheron, Lugosi and Massart, Exercise 3.8). The summand of `(a, b)` is the covariance of the
events that `a` and that `b` do not occur. -/
theorem variance_card_image_eq [Fintype β] [MeasurableSingletonClass β] :
    Var[fun x ↦ (#(univ.image x) : ℝ); Measure.pi P] =
      ∑ a, ∑ b, (∏ i, (1 - (P i).real {a, b}) -
        (∏ i, (1 - (P i).real {a})) * ∏ i, (1 - (P i).real {b})) := by
  have h (x : ι → β) : (#(univ.image x) : ℝ) = Fintype.card β -
      ∑ b : β, (Set.univ.pi fun _ : ι ↦ ({b}ᶜ : Set β)).indicator (1 : (ι → β) → ℝ) x := by
    rw [← card_compl_image_eq_sum_indicator, ← card_add_card_compl (univ.image x)]
    push_cast
    ring
  have h1 (b : β) := integrable_and_integral_indicator_pi_compl P {b}
  have h2 (a b : β) := integrable_and_integral_indicator_pi_compl P {a, b}
  simp only [coe_insert, coe_singleton] at h1 h2
  have hprod (a b : β) (x : ι → β) :
      (Set.univ.pi fun _ : ι ↦ ({a}ᶜ : Set β)).indicator (1 : (ι → β) → ℝ) x *
        (Set.univ.pi fun _ : ι ↦ ({b}ᶜ : Set β)).indicator (1 : (ι → β) → ℝ) x =
      (Set.univ.pi fun _ : ι ↦ ({a, b}ᶜ : Set β)).indicator (1 : (ι → β) → ℝ) x := by
    have h3 : (Set.univ.pi fun _ : ι ↦ ({a, b}ᶜ : Set β)) =
        (Set.univ.pi fun _ : ι ↦ ({a}ᶜ : Set β)) ∩ Set.univ.pi fun _ : ι ↦ ({b}ᶜ : Set β) := by
      rw [← Set.pi_inter_distrib]
      simp only [← Set.compl_union, Set.singleton_union]
    rw [h3, Set.inter_indicator_one, Pi.mul_apply]
  have hsum : MemLp (fun x : ι → β ↦ ∑ b : β,
      (Set.univ.pi fun _ : ι ↦ ({b}ᶜ : Set β)).indicator (1 : (ι → β) → ℝ) x) 2 (Measure.pi P) :=
    memLp_finsetSum univ fun b _ ↦ (memLp_const (1 : ℝ)).indicator
      (MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton b).compl).nullMeasurableSet
  simp only [h]
  rw [variance_const_sub hsum.aestronglyMeasurable, variance_eq_sub hsum]
  simp only [Pi.pow_apply, sq, sum_mul_sum, hprod]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (h2 a b).1,
    integral_finsetSum _ fun b _ ↦ (h1 b).1]
  simp only [integral_finsetSum _ fun b _ ↦ (h2 _ b).1, (h1 _).2, (h2 _ _).2, sum_mul_sum,
    ← sum_sub_distrib]

/-- **The mean number of empty bins** for `|ι|` independent balls in `|β|` bins, with the uniform
law. -/
theorem integral_card_compl_image_uniformOn [Fintype β] [Nonempty β]
    [MeasurableSingletonClass β] :
    ∫ x, (#(univ.image x)ᶜ : ℝ) ∂Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set β)) =
      Fintype.card β * (1 - 1 / Fintype.card β) ^ Fintype.card ι := by
  have h (b : β) : (uniformOn (Set.univ : Set β)).real {b} = 1 / Fintype.card β := by
    simp [measureReal_def, uniformOn_univ]
  rw [integral_card_compl_image]
  simp [h]

/-- **The number of values that do not occur** among independent random variables in a finite set is
sub-Gaussian. The variance proxy `|ι| / 4` comes from McDiarmid's inequality, and `|β|` comes from
Talagrand's inequality. -/
theorem hasSubgaussianMGF_card_compl_image [Fintype β] [MeasurableSingletonClass β] :
    HasSubgaussianMGF
      (fun x ↦ (#(univ.image x)ᶜ : ℝ) - ∫ y, (#(univ.image y)ᶜ : ℝ) ∂Measure.pi P)
      (min (Fintype.card ι / 4) (Fintype.card β)) (Measure.pi P) := by
  have hN : HasSubgaussianMGF
      (fun x ↦ (#(univ.image x) : ℝ) - ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P)
      (min (Fintype.card ι / 4) (Fintype.card β)) (Measure.pi P) := by
    rcases min_choice (Fintype.card ι / 4 : ℝ≥0) (Fintype.card β) with h | h <;> rw [h]
    · exact hasSubgaussianMGF_card_image_div_four P
    · exact hasSubgaussianMGF_card_image P (ae_of_all _ fun x ↦ by simpa using card_le_univ _)
  have hint : Integrable (fun x : ι → β ↦ (#(univ.image x) : ℝ)) (Measure.pi P) :=
    .of_bound measurable_card_image_univ.aestronglyMeasurable (Fintype.card β)
      (ae_of_all _ fun x ↦ by simpa using card_le_univ _)
  have h (x : ι → β) : (#(univ.image x)ᶜ : ℝ) = Fintype.card β - #(univ.image x) := by
    rw [card_compl, Nat.cast_sub (card_le_univ _)]
  convert hN.neg using 1
  funext x
  simp only [h, Pi.neg_apply]
  rw [integral_sub (integrable_const _) hint]
  simp

omit [MeasurableSpace β] in
/-- At most `#F` distinct values are in `F`, and the others come from indices outside `F`. -/
private theorem card_image_univ_le (x : ι → β) (F : Finset β) :
    #(univ.image x) ≤ #F + #{i | x i ∉ F} := by
  refine (card_le_card (t := F ∪ ({i | x i ∉ F} : Finset ι).image x) fun b hb ↦ ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  obtain ⟨i, -, rfl⟩ := mem_image.1 hb
  by_cases h : x i ∈ F
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_image_of_mem x (by simpa using h))

/-- **A bound for the mean number of distinct values:** at most `#F` values are in the finite set
`F`, and the mean number of variables outside `F` is `∑ i, ℙ (x i ∉ F)`. -/
theorem integral_card_image_le [MeasurableSingletonClass β] (F : Finset β) :
    ∫ x, (#(univ.image x) : ℝ) ∂Measure.pi P ≤ #F + ∑ i, (P i).real (↑F)ᶜ := by
  have hF : MeasurableSet ((F : Set β)ᶜ) := F.measurableSet.compl
  have hi (i : ι) : Integrable (fun x : ι → β ↦ ((F : Set β)ᶜ).indicator (1 : β → ℝ) (x i))
      (Measure.pi P) :=
    integrable_comp_eval (μ := P) (i := i) (f := ((F : Set β)ᶜ).indicator (1 : β → ℝ))
      ((integrable_const (1 : ℝ)).indicator hF)
  have hs := integrable_finsetSum univ fun i _ ↦ hi i
  refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ Nat.cast_nonneg _)
    ((integrable_const (#F : ℝ)).add hs) (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
  · have h : (#(univ.image x) : ℝ) ≤ #F + #{i | x i ∉ F} := mod_cast card_image_univ_le x F
    refine h.trans_eq ?_
    simp only [Pi.add_apply, natCast_card_filter]
    exact congrArg _ (sum_congr rfl fun i _ ↦ by simp [Set.indicator_apply])
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hs, integral_finsetSum _ fun i _ ↦ hi i]
    simp only [integral_const, probReal_univ, one_smul]
    refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
    rw [integral_comp_eval (μ := P) (i := i) (f := ((F : Set β)ᶜ).indicator (1 : β → ℝ))
      ((measurable_const (a := (1 : ℝ))).indicator hF).aestronglyMeasurable,
      integral_indicator_one hF]

/-- **The number of distinct values of a discrete sample is sublinear** (Boucheron, Lugosi and
Massart, Exercise 3.8): for `n` independent variables with the same law on a countable set, the mean
number of distinct values divided by `n` tends to `0`. -/
theorem tendsto_integral_card_image_div [Countable β] [MeasurableSingletonClass β] (ν : Measure β)
    [IsProbabilityMeasure ν] :
    Filter.Tendsto (fun n : ℕ ↦ (∫ x, (#(univ.image x) : ℝ) ∂Measure.pi fun _ : Fin n ↦ ν) / n)
      Filter.atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le
    (div_nonneg (integral_nonneg fun x ↦ Nat.cast_nonneg _) n.cast_nonneg), fun ε hε ↦ ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset β, ν.real (↑F)ᶜ < ε / 2 := by
    have h1 : Filter.Tendsto (fun F : Finset β ↦ ν.real (F : Set β)) Filter.atTop (𝓝 1) := by
      have h := tendsto_measure_iUnion_atTop (μ := ν) (s := fun F : Finset β ↦ (F : Set β))
        fun _ _ h ↦ coe_subset.2 h
      have hU : ⋃ F : Finset β, (F : Set β) = Set.univ :=
        Set.eq_univ_of_forall fun b ↦ Set.mem_iUnion.2 ⟨{b}, by simp⟩
      rw [hU, measure_univ] at h
      exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
    obtain ⟨F, hF⟩ := (h1.eventually_const_lt (by linarith : 1 - ε / 2 < 1)).exists
    refine ⟨F, ?_⟩
    rw [probReal_compl_eq_one_sub F.measurableSet]
    linarith
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat (#F : ℝ)).eventually_lt_const (half_pos hε)
  filter_upwards [h2, Filter.eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  calc _ ≤ (#F + n * ν.real (↑F)ᶜ) / n := by
        gcongr
        simpa using integral_card_image_le (fun _ : Fin n ↦ ν) F
    _ = #F / n + ν.real (↑F)ᶜ := by field_simp
    _ < ε := by linarith

end ProbabilityTheory
