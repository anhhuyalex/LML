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
* `ProbabilityTheory.hasSubgaussianMGF_card_compl_image`: the number of empty bins is sub-Gaussian
  with the variance proxy `min (|ι| / 4) |β|`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.7.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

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

/-- **The mean number of values that do not occur** among independent random variables. -/
theorem integral_card_compl_image [Fintype β] [MeasurableSingletonClass β] :
    ∫ x, (#(univ.image x)ᶜ : ℝ) ∂Measure.pi P = ∑ b, ∏ i, (1 - (P i).real {b}) := by
  have hS (b : β) : MeasurableSet (Set.univ.pi fun _ : ι ↦ ({b}ᶜ : Set β)) :=
    .univ_pi fun _ ↦ (measurableSet_singleton b).compl
  have h (x : ι → β) : (#(univ.image x)ᶜ : ℝ) =
      ∑ b : β, (Set.univ.pi fun _ : ι ↦ ({b}ᶜ : Set β)).indicator 1 x := by
    classical
    simp only [Set.indicator_apply, Pi.one_apply, sum_boole]
    congr 2
    ext b
    simp [Set.mem_pi]
  have hi (b : β) : Integrable
      ((Set.univ.pi fun _ : ι ↦ ({b}ᶜ : Set β)).indicator (1 : (ι → β) → ℝ))
      (Measure.pi P) := (integrable_const (1 : ℝ)).indicator (hS b)
  simp only [h]
  rw [integral_finsetSum _ fun b _ ↦ hi b]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [integral_indicator_one (hS b), measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ ↦ probReal_compl_eq_one_sub (measurableSet_singleton b)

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

end ProbabilityTheory
