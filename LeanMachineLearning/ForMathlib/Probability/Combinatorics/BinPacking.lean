/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Quantile.Median
import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Product
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedLipschitz
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ExpSumUpperTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Variance
import LeanMachineLearning.ForMathlib.Probability.QuadraticMeanDifferences

/-!
# Concentration for the bin packing problem

Items of sizes `x i ∈ [0, 1]` are packed into bins of capacity `1`. Let `B` be the least number of
bins. If one item is removed, then `B` decreases by at most `1`. For independent random sizes, `B`
is therefore sub-Gaussian about its mean with variance proxy `n / 4`, where `n` is the number of
items. The mean of `B` is at least the mean of the total size, which is of order `n`.

If the sizes are small, the fluctuations are much smaller than `√n`. An optimal packing has at most
one bin that is half empty, so replacing the items `y i` by `x i` for `i` in a set `D` needs at most
`2 ∑ i ∈ D, x i + 1` new bins. Talagrand's convex distance inequality then bounds the tails of `B`
about a median in terms of the sum of the second moments of the sizes.

## Main definitions

* `binPackingNumber`: the least number of bins.

## Main results

* `binPackingNumber_le_update_add_one`: the effect of one item.
* `binPackingNumber_le_max_two_mul_sum`: items of a total size `S` need at most `max 1 (2 S)` bins.
* `binPackingNumber_le_add_two_mul_sum`: comparison of two families of items.
* `ProbabilityTheory.hasSubgaussianMGF_binPackingNumber`,
  `ProbabilityTheory.variance_binPackingNumber_le`: concentration.
* `ProbabilityTheory.sum_integral_le_integral_binPackingNumber`: the lower bound of the mean.
* `ProbabilityTheory.measureReal_binPackingNumber_le_integral_sub_le`: the lower tail about the
  mean, with the sum of the second moments.
* `ProbabilityTheory.measureReal_abs_binPackingNumber_sub_median_ge_le`: concentration about a
  median, with the sum of the second moments in place of the number of items.

## References

* R. van Handel, *Probability in High Dimension*, Problems 2.3 and 3.6.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 7.6, Corollary 7.13 and Example 8.9.
-/

open Finset Function MeasureTheory
open scoped NNReal

public section

variable {ι : Type*} [Fintype ι]

/-- The least number of bins of capacity `1` that hold items of the sizes `x i`. It is `0` if some
item does not fit into a bin. -/
@[expose] noncomputable def binPackingNumber (x : ι → ℝ) : ℕ :=
  sInf {m | ∃ c : ι → Fin m, ∀ b, ∑ i with c i = b, x i ≤ 1}

variable {x : ι → ℝ}

/-- A packing into `m` bins bounds the least number of bins. -/
theorem binPackingNumber_le {m : ℕ} (c : ι → Fin m) (hc : ∀ b, ∑ i with c i = b, x i ≤ 1) :
    binPackingNumber x ≤ m :=
  Nat.sInf_le ⟨c, hc⟩

/-- If every item fits into a bin, then the items can be put into different bins. -/
private theorem sum_filter_equivFin_le (hx : ∀ i, x i ≤ 1) (b : Fin (Fintype.card ι)) :
    ∑ i with Fintype.equivFin ι i = b, x i ≤ 1 := by
  have : ({i | Fintype.equivFin ι i = b} : Finset ι) = {(Fintype.equivFin ι).symm b} := by
    ext i
    simp [Equiv.eq_symm_apply]
  rw [this, sum_singleton]
  exact hx _

/-- If every item fits into a bin, then there is a packing into the least number of bins. -/
theorem exists_packing_binPackingNumber (hx : ∀ i, x i ≤ 1) :
    ∃ c : ι → Fin (binPackingNumber x), ∀ b, ∑ i with c i = b, x i ≤ 1 :=
  Nat.sInf_mem (s := {m | ∃ c : ι → Fin m, ∀ b, ∑ i with c i = b, x i ≤ 1})
    ⟨Fintype.card ι, Fintype.equivFin ι, sum_filter_equivFin_le hx⟩

/-- There are at most as many bins as items. -/
theorem binPackingNumber_le_card (hx : ∀ i, x i ≤ 1) : binPackingNumber x ≤ Fintype.card ι :=
  binPackingNumber_le (Fintype.equivFin ι) (sum_filter_equivFin_le hx)

/-- Larger items need more bins. -/
theorem binPackingNumber_mono {y : ι → ℝ} (hxy : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1) :
    binPackingNumber x ≤ binPackingNumber y := by
  obtain ⟨c, hc⟩ := exists_packing_binPackingNumber hy
  exact binPackingNumber_le c fun b ↦ (sum_le_sum fun i _ ↦ hxy i).trans (hc b)

/-- A packing into bins that are labelled by a finite type bounds the least number of bins. -/
theorem binPackingNumber_le_card_of_packing {β : Type*} [Fintype β] [DecidableEq β] (c : ι → β)
    (hc : ∀ b, ∑ i with c i = b, x i ≤ 1) : binPackingNumber x ≤ Fintype.card β :=
  binPackingNumber_le (Fintype.equivFin β ∘ c) fun b ↦ by
    simpa only [comp_apply, ← Equiv.eq_symm_apply] using hc ((Fintype.equivFin β).symm b)

/-- **The number of bins is subadditive:** the items in a set `D` and the other items can be packed
separately. -/
theorem binPackingNumber_le_indicator_compl_add (hx : ∀ i, x i ≤ 1) (D : Set ι) :
    binPackingNumber x ≤ binPackingNumber (Dᶜ.indicator x) + binPackingNumber (D.indicator x) := by
  classical
  have h (E : Set ι) (i : ι) : E.indicator x i ≤ 1 := by
    by_cases hi : i ∈ E <;> simp [hi, hx]
  obtain ⟨c, hc⟩ := exists_packing_binPackingNumber (h Dᶜ)
  obtain ⟨d, hd⟩ := exists_packing_binPackingNumber (h D)
  refine (binPackingNumber_le_card_of_packing (β := Fin _ ⊕ Fin _)
    (fun i ↦ if i ∈ D then .inr (d i) else .inl (c i)) ?_).trans_eq (by simp)
  rintro (b | b)
  · refine (le_of_eq ?_).trans (hc b)
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ D <;> simp [hi]
  · refine (le_of_eq ?_).trans (hd b)
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ D <;> simp [hi]

/-- **One item needs at most one more bin:** if the item `i` is replaced by an empty one, then the
number of bins decreases by at most `1`. -/
theorem binPackingNumber_le_update_add_one [DecidableEq ι] (hx : ∀ i, x i ≤ 1) (i : ι) :
    binPackingNumber x ≤ binPackingNumber (update x i 0) + 1 := by
  have h : ({i}ᶜ : Set ι).indicator x = update x i 0 := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [← h]
  refine (binPackingNumber_le_indicator_compl_add hx {i}).trans ?_
  gcongr
  refine binPackingNumber_le (fun _ ↦ (0 : Fin 1)) fun b ↦ ?_
  simpa [Subsingleton.elim b 0, Set.indicator_apply] using hx i

/-- **At most one bin is half empty:** in a packing into the least number of bins, any two bins
together hold a total size of more than `1`, since otherwise they could be merged. -/
theorem one_lt_sum_add_sum_of_packing (c : ι → Fin (binPackingNumber x))
    (hc : ∀ b, ∑ i with c i = b, x i ≤ 1) {a b : Fin (binPackingNumber x)} (hab : a ≠ b) :
    1 < ∑ i with c i = a, x i + ∑ i with c i = b, x i := by
  by_contra! h
  have hle := binPackingNumber_le_card_of_packing (x := x) (β := {d // d ≠ b})
    (fun i ↦ if hi : c i = b then ⟨a, hab⟩ else ⟨c i, hi⟩) fun ⟨d, hd⟩ ↦ ?_
  · rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at hle
    have := b.pos
    omega
  rcases eq_or_ne d a with rfl | hda
  · refine (le_of_eq ?_).trans h
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : c i = b <;> simp [hi, hd.symm]
  · refine (le_of_eq ?_).trans (hc d)
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : c i = b <;> simp [hi, hda.symm, hd.symm]

/-- **The number of bins and the total size.** Items of a total size `S` need at most `2 S` bins, or
at most one bin. -/
theorem binPackingNumber_le_max_two_mul_sum (hx : ∀ i, x i ≤ 1) :
    (binPackingNumber x : ℝ) ≤ max 1 (2 * ∑ i, x i) := by
  obtain ⟨c, hc⟩ := exists_packing_binPackingNumber hx
  rcases le_or_gt (binPackingNumber x) 1 with h1 | h1
  · exact le_max_of_le_left (by exact_mod_cast h1)
  refine le_max_of_le_right ?_
  -- Each bin is paired with the next one, in cyclic order.
  have : NeZero (binPackingNumber x) := ⟨by omega⟩
  have : Nontrivial (Fin (binPackingNumber x)) := Fin.nontrivial_iff_two_le.2 h1
  let L (b : Fin (binPackingNumber x)) : ℝ := ∑ i with c i = b, x i
  calc (binPackingNumber x : ℝ) = ∑ _b : Fin (binPackingNumber x), 1 := by simp
    _ ≤ ∑ b, (L b + L (b + 1)) :=
        sum_le_sum fun b _ ↦ (one_lt_sum_add_sum_of_packing c hc (by simp [h1.ne'])).le
    _ = ∑ b, L b + ∑ b, L b := by
        rw [sum_add_distrib]
        exact congrArg _ (Equiv.sum_comp (Equiv.addRight 1) L)
    _ = 2 * ∑ i, x i := by rw [← two_mul, sum_fiberwise]

/-- **Comparison of two families of items.** The number of bins of `x` is at most the number of bins
of `y`, plus twice the total size of the items of `x` that differ from those of `y`, plus `1`. -/
theorem binPackingNumber_le_add_two_mul_sum {y : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1)
    (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    (binPackingNumber x : ℝ) ≤ binPackingNumber y + ∑ i with x i ≠ y i, 2 * x i + 1 := by
  classical
  set D : Set ι := {i | x i ≠ y i}
  have h1 : binPackingNumber (Dᶜ.indicator x) ≤ binPackingNumber y :=
    binPackingNumber_mono (fun i ↦ by
      by_cases hi : x i = y i
      · simp [D, hi]
      · simpa [D, hi] using (hy i).1) fun i ↦ (hy i).2
  have h2 : (binPackingNumber (D.indicator x) : ℝ) ≤ ∑ i with x i ≠ y i, 2 * x i + 1 := by
    refine (binPackingNumber_le_max_two_mul_sum fun i ↦ ?_).trans ?_
    · by_cases hi : i ∈ D <;> simp [hi, (hx i).2]
    · have hs : ∑ i, D.indicator x i = ∑ i with x i ≠ y i, x i := by
        rw [sum_filter]
        exact sum_congr rfl fun i _ ↦ by simp [D, Set.indicator_apply]
      have h0 : 0 ≤ ∑ i with x i ≠ y i, x i := sum_nonneg fun i _ ↦ (hx i).1
      rw [hs, ← mul_sum]
      exact max_le (by linarith) (by linarith)
  have h3 : (binPackingNumber x : ℝ) ≤
      binPackingNumber (Dᶜ.indicator x) + binPackingNumber (D.indicator x) := by
    exact_mod_cast binPackingNumber_le_indicator_compl_add (fun i ↦ (hx i).2) D
  have h1' : (binPackingNumber (Dᶜ.indicator x) : ℝ) ≤ binPackingNumber y := by exact_mod_cast h1
  linarith

/-- The total size of the items is at most the number of bins. -/
theorem sum_le_binPackingNumber (hx : ∀ i, x i ≤ 1) : ∑ i, x i ≤ binPackingNumber x := by
  obtain ⟨c, hc⟩ := exists_packing_binPackingNumber hx
  rw [← sum_fiberwise univ c x]
  exact (sum_le_sum fun b _ ↦ hc b).trans (by simp)

/-- The least number of bins is a measurable function of the sizes. -/
@[fun_prop]
theorem measurable_binPackingNumber : Measurable (binPackingNumber : (ι → ℝ) → ℕ) := by
  have hS (m : ℕ) :
      MeasurableSet {x : ι → ℝ | ∃ c : ι → Fin m, ∀ b, ∑ i with c i = b, x i ≤ 1} := by
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    exact .iUnion fun c ↦ .iInter fun b ↦ measurableSet_le (by fun_prop) measurable_const
  refine measurable_of_Iic fun m ↦ ?_
  have : binPackingNumber ⁻¹' Set.Iic m =
      (⋃ k ≤ m, {x : ι → ℝ | ∃ c : ι → Fin k, ∀ b, ∑ i with c i = b, x i ≤ 1}) ∪
        ⋂ k, {x : ι → ℝ | ∃ c : ι → Fin k, ∀ b, ∑ i with c i = b, x i ≤ 1}ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff, exists_prop]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hne : {m | ∃ c : ι → Fin m, ∀ b, ∑ i with c i = b, x i ≤ 1}.Nonempty
      · exact .inl ⟨_, h, Nat.sInf_mem hne⟩
      · exact .inr fun k hk ↦ hne ⟨k, hk⟩
    · rintro (⟨k, hk, h⟩ | h)
      · exact (Nat.sInf_le h).trans hk
      · have he : {m | ∃ c : ι → Fin m, ∀ b, ∑ i with c i = b, x i ≤ 1} = ∅ :=
          Set.eq_empty_of_forall_notMem h
        rw [binPackingNumber, he, Nat.sInf_empty]
        exact m.zero_le
  rw [this]
  exact .union (.iUnion fun k ↦ .iUnion fun _ ↦ hS k) (.iInter fun k ↦ (hS k).compl)

namespace ProbabilityTheory

variable (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]

/-- **Concentration of the number of bins.** For independent sizes in `[0, 1]`, the least number of
bins is sub-Gaussian about its mean with variance proxy `n / 4`, where `n` is the number of
items. -/
theorem hasSubgaussianMGF_binPackingNumber (hP : ∀ i, ∀ᵐ x ∂P i, x ∈ Set.Icc 0 1) :
    HasSubgaussianMGF (fun x ↦ (binPackingNumber x : ℝ) -
      ∫ y, (binPackingNumber y : ℝ) ∂Measure.pi P) (Fintype.card ι / 4) (Measure.pi P) := by
  classical
  have h01 : ∀ᵐ x ∂Measure.pi P, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval P i).quasiMeasurePreserving.ae (hP i)
  have hm (i : ι) : Measurable fun x : ι → ℝ ↦ (binPackingNumber (update x i 0) : ℝ) :=
    measurable_from_top.comp (measurable_binPackingNumber.comp measurable_update_left)
  refine hasSubgaussianMGF_sub_integral_pi_of_mem_Icc (P := P)
    (f := fun x ↦ (binPackingNumber x : ℝ))
    (a := fun i x ↦ (binPackingNumber (update x i 0) : ℝ))
    (b := fun i x ↦ (binPackingNumber (update x i 0) : ℝ) + 1)
    (measurable_from_top.comp measurable_binPackingNumber) hm (fun i ↦ (hm i).add_const 1)
    (fun i x y ↦ by simp) (fun i x y ↦ by simp) (fun i ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [h01] with x hx
    refine ⟨?_, by exact_mod_cast binPackingNumber_le_update_add_one (fun j ↦ (hx j).2) i⟩
    refine Nat.cast_le.2 (binPackingNumber_mono (fun j ↦ ?_) fun j ↦ (hx j).2)
    rcases eq_or_ne j i with rfl | hj
    · simpa using (hx j).1
    · simp [hj]
  · simp only [add_sub_cancel_left, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
    push_cast
    linarith

/-- The variance of the least number of bins is at most `n / 4`. -/
theorem variance_binPackingNumber_le (hP : ∀ i, ∀ᵐ x ∂P i, x ∈ Set.Icc 0 1) :
    Var[fun x ↦ (binPackingNumber x : ℝ); Measure.pi P] ≤ Fintype.card ι / 4 := by
  exact (hasSubgaussianMGF_binPackingNumber P hP).variance_le.trans_eq (by simp)

/-- **The mean number of bins** is at least the mean total size of the items. -/
theorem sum_integral_le_integral_binPackingNumber (hP : ∀ i, ∀ᵐ x ∂P i, x ∈ Set.Icc 0 1) :
    ∑ i, ∫ x, x ∂P i ≤ ∫ x, (binPackingNumber x : ℝ) ∂Measure.pi P := by
  have h01 : ∀ᵐ x ∂Measure.pi P, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval P i).quasiMeasurePreserving.ae (hP i)
  have hi (i : ι) : Integrable (fun x : ι → ℝ ↦ x i) (Measure.pi P) :=
    .of_bound (measurable_pi_apply i).aestronglyMeasurable 1 (h01.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (hx i).1]
      exact (hx i).2)
  calc ∑ i, ∫ x, x ∂P i = ∑ i, ∫ x : ι → ℝ, x i ∂Measure.pi P :=
        sum_congr rfl fun i _ ↦ (integral_eval (μ := P)).symm
    _ = ∫ x : ι → ℝ, ∑ i, x i ∂Measure.pi P := (integral_finsetSum _ fun i _ ↦ hi i).symm
    _ ≤ _ := by
        refine integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hi i)
          (.of_bound (measurable_from_top.comp measurable_binPackingNumber).aestronglyMeasurable
            (Fintype.card ι) (h01.mono fun x hx ↦ ?_))
          (h01.mono fun x hx ↦ sum_le_binPackingNumber fun i ↦ (hx i).2)
        simpa using binPackingNumber_le_card fun i ↦ (hx i).2

/-- **Lower tail of the number of bins about the mean.** For independent sizes with values in
`[0, 1]` whose second moments have the sum `S`, the number of bins is below its mean by `1 + t` with
probability at most `exp (-t ^ 2 / (8 S))`. -/
theorem measureReal_binPackingNumber_le_integral_sub_le (hP : ∀ i, ∀ᵐ x ∂P i, x ∈ Set.Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (binPackingNumber x : ℝ) ≤
        ∫ y, (binPackingNumber y : ℝ) ∂Measure.pi P - 1 - t} ≤
      Real.exp (-t ^ 2 / (8 * ∑ i, ∫ x, x ^ 2 ∂P i)) := by
  classical
  have h01 : ∀ᵐ x ∂Measure.pi P, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval P i).quasiMeasurePreserving.ae (hP i)
  -- Move the sizes into `[0, 1]`, so that the comparison holds for all families of sizes.
  let q (x : ι → ℝ) (i : ι) : ℝ := max 0 (min 1 (x i))
  have hq (x : ι → ℝ) (i : ι) : q x i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hqx {x : ι → ℝ} {i : ι} (hx : x i ∈ Set.Icc (0 : ℝ) 1) : q x i = x i := by
    simp [q, hx.1, hx.2]
  have hqae : (fun x ↦ (binPackingNumber (q x) : ℝ)) =ᵐ[Measure.pi P]
      fun x ↦ (binPackingNumber x : ℝ) :=
    h01.mono fun x hx ↦ congrArg (fun z ↦ (binPackingNumber z : ℝ)) (funext fun i ↦ hqx (hx i))
  have hint : Integrable (fun x ↦ (binPackingNumber x : ℝ)) (Measure.pi P) :=
    .of_bound (measurable_from_top.comp measurable_binPackingNumber).aestronglyMeasurable
      (Fintype.card ι) (h01.mono fun x hx ↦ by
        simpa using binPackingNumber_le_card fun i ↦ (hx i).2)
  have hsq (i : ι) : Integrable (fun x : ι → ℝ ↦ x i ^ 2) (Measure.pi P) :=
    .of_bound ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable 1 (h01.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hx i).1 (hx i).2)
  have hV : ∫ x : ι → ℝ, ∑ i, (2 * x i) ^ 2 ∂Measure.pi P = 4 * ∑ i, ∫ x, x ^ 2 ∂P i := by
    simp only [mul_pow]
    rw [integral_finsetSum _ fun i _ ↦ (hsq i).const_mul _, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_comp_eval (μ := P) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)]
    norm_num
  have key := measureReal_le_integral_sub_pi_of_sub_le (P := P) (c := fun i x ↦ 2 * x i)
    (f := fun x ↦ (binPackingNumber x : ℝ) - 1) (g := fun x ↦ (binPackingNumber (q x) : ℝ))
    (V := fun x ↦ ∑ i, (2 * x i) ^ 2) (hint.sub (integrable_const 1)) (hint.congr hqae.symm)
    (integrable_finsetSum _ fun i _ ↦ by simpa only [mul_pow] using (hsq i).const_mul _)
    (h01.mono fun x hx y ↦ ?_) (.of_forall fun x ↦ le_rfl) ht
  · rw [hV, integral_sub hint (integrable_const 1)] at key
    simp only [integral_const, probReal_univ, one_smul] at key
    refine (measureReal_congr ?_).trans_le (key.trans_eq (by ring_nf))
    filter_upwards [hqae] with x hx
    exact iff_of_eq (congrArg (· ≤ ∫ y, (binPackingNumber y : ℝ) ∂Measure.pi P - 1 - t) hx.symm)
  · have h1 := binPackingNumber_le_add_two_mul_sum hx (hq y)
    have h2 : ∑ i with x i ≠ q y i, 2 * x i ≤
        ∑ i, {i | x i ≠ y i}.indicator (fun i ↦ 2 * x i) i := by
      rw [sum_filter]
      refine sum_le_sum fun i _ ↦ ?_
      by_cases h3 : x i = y i
      · simp [h3, hqx (i := i) (h3 ▸ hx i)]
      · rw [Set.indicator_of_mem h3]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg zero_le_two (hx i).1
    linarith

/-- **Lower and upper tails of the number of bins.** Let the sizes be independent with values in
`[0, 1]`, and let `S` be the sum of their second moments. Then
`P (B ≤ a) * P (a + 1 + t ≤ B) ≤ 2 exp (-t ^ 2 / (16 (2 S + t)))` for every `a`. -/
theorem measureReal_binPackingNumber_le_mul_le (hP : ∀ i, ∀ᵐ x ∂P i, x ∈ Set.Icc 0 1) (a : ℝ)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi P).real {x | (binPackingNumber x : ℝ) ≤ a} *
        (Measure.pi P).real {x | a + 1 + t ≤ binPackingNumber x} ≤
      2 * Real.exp (-t ^ 2 / (16 * (2 * ∑ i, ∫ x, x ^ 2 ∂P i + t))) := by
  classical
  set S := ∑ i, ∫ x, x ^ 2 ∂P i with hSdef
  have hS : 0 ≤ S := sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg x
  have h01 : ∀ᵐ x ∂Measure.pi P, x ∈ {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval P i).quasiMeasurePreserving.ae (hP i)
  have key := ConvexDistance.measureReal_mul_measureReal_le_add P
    (f := fun x ↦ (binPackingNumber x : ℝ)) (c := fun x i ↦ 2 * x i) (b := 1)
    (measurable_from_top.comp measurable_binPackingNumber).aemeasurable h01
    (fun x hx y hy ↦ binPackingNumber_le_add_two_mul_sum hx hy) a ht.le (v := 4 * (2 * S + t))
    (by positivity)
  have hsq (i : ι) : AEMeasurable (fun x : ι → ℝ ↦ x i ^ 2) (Measure.pi P) :=
    ((measurable_pi_apply i).pow_const 2).aemeasurable
  have hind : iIndepFun (fun (i : ι) (x : ι → ℝ) ↦ x i ^ 2) (Measure.pi P) :=
    iIndepFun_pi (X := fun _ x ↦ x ^ 2) fun i ↦ by fun_prop
  have htail := hind.measureReal_le_sum_le_exp hsq (fun i ↦ h01.mono fun x hx ↦
    ⟨sq_nonneg _, pow_le_one₀ (hx i).1 (hx i).2⟩) univ (2 * S + t)
  have hint (i : ι) : ∫ x : ι → ℝ, x i ^ 2 ∂Measure.pi P = ∫ x, x ^ 2 ∂P i :=
    integral_comp_eval (μ := P) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simp only [hint] at htail
  have hsub : (Measure.pi P).real {x | 4 * (2 * S + t) < ∑ i, (2 * x i) ^ 2} ≤ Real.exp (-t) := by
    refine (measureReal_mono fun x hx ↦ ?_).trans (htail.trans_eq (by rw [← hSdef]; ring_nf))
    have h : 4 * (2 * S + t) < ∑ i, (2 * x i) ^ 2 := hx
    simp only [mul_pow, ← mul_sum] at h
    exact show 2 * S + t ≤ ∑ i, x i ^ 2 by linarith
  have hexp : Real.exp (-t) ≤ Real.exp (-t ^ 2 / (16 * (2 * S + t))) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg ht.le hS, sq_nonneg t]
  rw [show 4 * (4 * (2 * S + t)) = 16 * (2 * S + t) by ring] at key
  linarith

/-- **Concentration of the number of bins about a median.** Let the sizes be independent with values
in `[0, 1]`, and let `S` be the sum of their second moments. Then the least number of bins differs
from its median by at least `t + 1` with probability at most `8 exp (-t ^ 2 / (16 (2 S + t)))`. -/
theorem measureReal_abs_binPackingNumber_sub_median_ge_le
    (hP : ∀ i, ∀ᵐ x ∂P i, x ∈ Set.Icc 0 1) {m : ℝ}
    (hm : ((Measure.pi P).map fun x ↦ (binPackingNumber x : ℝ)).IsMedian m) {t : ℝ} (ht : 0 < t) :
    (Measure.pi P).real {x | t + 1 ≤ |(binPackingNumber x : ℝ) - m|} ≤
      8 * Real.exp (-t ^ 2 / (16 * (2 * ∑ i, ∫ x, x ^ 2 ∂P i + t))) := by
  have hf : Measurable fun x : ι → ℝ ↦ (binPackingNumber x : ℝ) :=
    measurable_from_top.comp measurable_binPackingNumber
  rw [Measure.isMedian_iff, map_measureReal_apply hf measurableSet_Iic,
    map_measureReal_apply hf measurableSet_Ici] at hm
  have hu := measureReal_binPackingNumber_le_mul_le P hP m ht
  have hl := measureReal_binPackingNumber_le_mul_le P hP (m - 1 - t) ht
  rw [show m - 1 - t + 1 + t = m by ring] at hl
  have h1 := (mul_le_mul_of_nonneg_right hm.1 measureReal_nonneg).trans hu
  have h2 := (mul_le_mul_of_nonneg_left hm.2 measureReal_nonneg).trans hl
  have hsplit : {x : ι → ℝ | t + 1 ≤ |(binPackingNumber x : ℝ) - m|} ⊆
      {x | m + 1 + t ≤ binPackingNumber x} ∪ {x | (binPackingNumber x : ℝ) ≤ m - 1 - t} := by
    intro x hx
    rcases le_abs.1 (show t + 1 ≤ |(binPackingNumber x : ℝ) - m| from hx) with h | h
    · exact .inl (show m + 1 + t ≤ _ by linarith)
    · exact .inr (show _ ≤ m - 1 - t by linarith)
  have h3 := (measureReal_mono (μ := Measure.pi P) hsplit).trans (measureReal_union_le _ _)
  linarith

end ProbabilityTheory
