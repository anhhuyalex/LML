/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedLipschitz
import TauCeti.Probability.McDiarmid.Basic

/-!
# The number of distinct values of independent random variables

Let `x i`, `i ∈ ι`, be independent random variables with values in `β`, not necessarily with the
same law, and let `N` be the number of their distinct values. If a point `x` has `N x` distinct
values, then `N x` of its coordinates certify this. Hence `N` is a one-sided Lipschitz function with
weights whose squares sum to `N` itself, and Talagrand's inequality applies with the variance proxy
`sup N` for both tails, and with the variance proxy `E N` for the lower tail.

If `x i` is the bin of the ball `i`, then `N` is the number of occupied bins, and `|β| - N` is the
number of empty bins.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_card_image`: the variance proxy `sup N`.
* `ProbabilityTheory.hasSubgaussianMGF_card_image_div_four`: the variance proxy `|ι| / 4` from
  McDiarmid's inequality.
* `ProbabilityTheory.measureReal_card_image_le_sub_le`: the lower tail with the variance proxy
  `E N`.
* `ProbabilityTheory.integral_card_compl_image`,
  `ProbabilityTheory.integral_card_compl_image_uniformOn`: the mean number of values that do not
  occur, and of empty bins.
* `ProbabilityTheory.hasSubgaussianMGF_card_compl_image`: the number of empty bins is sub-Gaussian
  with the variance proxy `min (|ι| / 4) |β|`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.7.
-/

open Finset MeasureTheory
open scoped NNReal

public section

variable {ι β : Type*} [Fintype ι] [DecidableEq β]

/-- The number of distinct values of `x` is certified by as many coordinates: a point `y` that
agrees with `x` in all but `k` of these coordinates has at least `#(univ.image x) - k` distinct
values. -/
theorem Finset.exists_card_eq_card_image_and_forall_le (x : ι → β) :
    ∃ s : Finset ι, #s = #(univ.image x) ∧
      ∀ y : ι → β, #(univ.image x) ≤ #(univ.image y) + #{i ∈ s | x i ≠ y i} := by
  obtain ⟨s, -, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) Set.univ
    (univ.image x) (by intro b; simp)
  refine ⟨s, by rw [← himg, card_image_of_injOn hinj], fun y ↦ ?_⟩
  rw [← himg]
  refine (card_le_card (t := univ.image y ∪ ({i ∈ s | x i ≠ y i} : Finset ι).image x)
    fun b hb ↦ ?_).trans ((card_union_le _ _).trans (by gcongr; exact card_image_le))
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
  by_cases h : x i = y i
  · exact mem_union_left _ (h ▸ mem_image_of_mem y (mem_univ i))
  · exact mem_union_right _ (mem_image_of_mem x (mem_filter.2 ⟨hi, h⟩))

/-- The number of distinct values is the sum of the inverse multiplicities. -/
theorem Finset.card_image_univ_eq_sum_inv (x : ι → β) :
    (#(univ.image x) : ℝ) = ∑ i, (∑ j, if x j = x i then (1 : ℝ) else 0)⁻¹ := by
  rw [← sum_fiberwise_of_maps_to (t := univ.image x) (g := x) fun i _ ↦ mem_image_of_mem x
    (mem_univ i), card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  have h (i : ι) (hi : i ∈ ({i | x i = b} : Finset ι)) :
      (∑ j, if x j = x i then (1 : ℝ) else 0)⁻¹ = (#{i | x i = b} : ℝ)⁻¹ := by
    rw [(mem_filter.1 hi).2, sum_boole]
  obtain ⟨i, -, rfl⟩ := mem_image.1 hb
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  rw [Nat.cast_one, mul_inv_cancel₀]
  exact Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ i, rfl⟩))

variable [MeasurableSpace β]

/-- The number of distinct values is a measurable function. -/
@[fun_prop]
theorem measurable_card_image_univ [MeasurableEq β] :
    Measurable fun x : ι → β ↦ (#(univ.image x) : ℝ) := by
  simp only [Finset.card_image_univ_eq_sum_inv]
  exact measurable_sum _ fun i _ ↦ (measurable_sum _ fun j _ ↦ Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i))
    measurable_const measurable_const).inv

namespace ProbabilityTheory

variable (P : ι → Measure β) [∀ i, IsProbabilityMeasure (P i)]

/-- **McDiarmid's inequality for the number of distinct values** of independent random variables:
the variance proxy is a quarter of the number of variables. -/
theorem hasSubgaussianMGF_card_image_div_four [MeasurableEq β] :
    HasSubgaussianMGF (fun x ↦ (#(univ.image x) : ℝ) - ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P)
      (Fintype.card ι / 4) (Measure.pi P) := by
  have hle (i : ι) (x y : ι → β) (h : ∀ j, j ≠ i → x j = y j) :
      (#(univ.image x) : ℝ) - #(univ.image y) ≤ 1 := by
    obtain ⟨s, -, hs⟩ := exists_card_eq_card_image_and_forall_le x
    have h1 : #{j ∈ s | x j ≠ y j} ≤ 1 := card_le_one.2 fun j hj k hk ↦ by
      have hi (j) (hj : j ∈ ({j ∈ s | x j ≠ y j} : Finset ι)) : j = i :=
        by_contra fun hne ↦ (mem_filter.1 hj).2 (h j hne)
      rw [hi j hj, hi k hk]
    rw [sub_le_iff_le_add']
    exact_mod_cast (hs y).trans (Nat.add_le_add_left h1 _)
  convert TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences P _
    measurable_card_image_univ (fun _ ↦ 1) fun i x y h ↦
      abs_sub_le_iff.2 ⟨hle i x y h, hle i y x fun j hj ↦ (h j hj).symm⟩ using 1
  simp [div_eq_mul_inv]

omit [MeasurableSpace β] in
/-- The weights in Talagrand's inequality for the number of distinct values. -/
private theorem exists_weights_card_image : ∃ c : ι → (ι → β) → ℝ,
    (∀ x y : ι → β, (#(univ.image x) : ℝ) - #(univ.image y) ≤
      ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ c i x) i) ∧
    ∀ x, ∑ i, c i x ^ 2 = #(univ.image x) := by
  classical
  choose s hs h using exists_card_eq_card_image_and_forall_le (ι := ι) (β := β)
  refine ⟨fun i x ↦ if i ∈ s x then 1 else 0, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [sub_le_iff_le_add']
    refine (Nat.cast_le (α := ℝ).2 (h x y)).trans_eq ?_
    simp only [Nat.cast_add, Set.indicator_apply, Set.mem_ofPred_eq, ← ite_and, sum_boole]
    congr 3
    ext i
    simp [and_comm]
  · simp [hs]

variable [StandardBorelSpace β]

/-- **Talagrand's inequality for the number of distinct values** of independent random variables:
the variance proxy is an upper bound of that number. -/
theorem hasSubgaussianMGF_card_image {v : ℝ≥0}
    (hv : ∀ᵐ x ∂Measure.pi P, (#(univ.image x) : ℝ) ≤ v) :
    HasSubgaussianMGF (fun x ↦ (#(univ.image x) : ℝ) - ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P)
      v (Measure.pi P) := by
  obtain ⟨c, hc, hc2⟩ := exists_weights_card_image (ι := ι) (β := β)
  exact hasSubgaussianMGF_sub_integral_pi measurable_card_image_univ.aemeasurable
    (ae_of_all _ hc) (hv.mono fun x hx ↦ (hc2 x).trans_le hx)

/-- **The lower tail of the number of distinct values** has its mean as variance proxy. -/
theorem measureReal_card_image_le_sub_le {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (#(univ.image x) : ℝ) ≤
        ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * ∫ y, (#(univ.image y) : ℝ) ∂Measure.pi P)) := by
  obtain ⟨c, hc, hc2⟩ := exists_weights_card_image (ι := ι) (β := β)
  exact measureReal_le_integral_sub_pi measurable_card_image_univ.aemeasurable
    (.of_bound measurable_card_image_univ.aestronglyMeasurable (Fintype.card ι)
      (ae_of_all _ fun x ↦ by simpa using card_image_le (s := univ) (f := x)))
    (ae_of_all _ hc) (ae_of_all _ fun x ↦ (hc2 x).le) ht

omit [StandardBorelSpace β] in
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

omit [StandardBorelSpace β] in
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

omit [StandardBorelSpace β] in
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
