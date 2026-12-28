/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.QuadraticMeanDifferences
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Concentration for the bin packing problem

Items of sizes `x i ∈ [0, 1]` are packed into bins of capacity `1`. Let `B` be the least number of
bins. If one item is removed, then `B` decreases by at most `1`. For independent random sizes, `B`
is therefore sub-Gaussian about its mean with variance proxy `n / 4`, where `n` is the number of
items. The mean of `B` is at least the mean of the total size, which is of order `n`.

## Main definitions

* `binPackingNumber`: the least number of bins.

## Main results

* `binPackingNumber_le_update_add_one`: the effect of one item.
* `ProbabilityTheory.hasSubgaussianMGF_binPackingNumber`,
  `ProbabilityTheory.variance_binPackingNumber_le`: concentration.
* `ProbabilityTheory.sum_integral_le_integral_binPackingNumber`: the lower bound of the mean.

## References

* R. van Handel, *Probability in High Dimension*, Problems 2.3 and 3.6.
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

/-- **One item needs at most one more bin:** if the item `i` is replaced by an empty one, then the
number of bins decreases by at most `1`. -/
theorem binPackingNumber_le_update_add_one [DecidableEq ι] (hx : ∀ i, x i ≤ 1) (i : ι) :
    binPackingNumber x ≤ binPackingNumber (update x i 0) + 1 := by
  obtain ⟨c, hc⟩ := exists_packing_binPackingNumber (x := update x i 0) fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  refine binPackingNumber_le (fun j ↦ if j = i then Fin.last _ else (c j).castSucc) fun b ↦ ?_
  induction b using Fin.lastCases with
  | last =>
    have : ({j | (if j = i then Fin.last _ else (c j).castSucc) = Fin.last _} : Finset ι) =
        {i} := by
      ext j
      by_cases hj : j = i <;> simp [hj, (Fin.castSucc_lt_last _).ne]
    rw [this, sum_singleton]
    exact hx i
  | cast b =>
    refine le_trans (le_of_eq ?_) (hc b)
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i <;> simp [hj, (Fin.castSucc_lt_last _).ne']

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
  have hm : Measurable fun x : ι → ℝ ↦ (binPackingNumber x : ℝ) :=
    measurable_from_top.comp measurable_binPackingNumber
  rw [variance_eq_integral hm.aemeasurable]
  exact (hasSubgaussianMGF_binPackingNumber P hP).integral_sq_le.trans_eq (by simp)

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

end ProbabilityTheory
