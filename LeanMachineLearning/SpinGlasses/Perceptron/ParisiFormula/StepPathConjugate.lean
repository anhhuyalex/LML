/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion

/-!
# The conjugate of a functional of step paths

Let `L` be a real functional of step paths. Its conjugate is `S q = sup_h (L h + ½ ∫₀¹ h q)`, a
supremum over step paths `h`, for any function `q`. Because step paths are nonnegative and
nondecreasing, `S` is nondecreasing in the order of the tail integrals of `q`, whatever `L` is. The
Ising entropy is the conjugate of the field functional.

## Main declarations

* `SpinGlasses.stepPathConjugate`: the conjugate `S`.
* `SpinGlasses.IsStepPath.integral_mul_eq_sum_tail`: `∫ h q` as a combination of tail integrals.
* `SpinGlasses.IsStepPath.sum_weight_mul_sub`: the integral of a step path by summation by parts.
* `SpinGlasses.stepPathConjugate_le_of_forall_integral_le`: monotonicity in the tail order.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 2 (for the field
  functional).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace SpinGlasses

variable {k : ℕ} {ζ h : ℕ → ℝ}

/-- **The conjugate of a functional of step paths**: the supremum over step paths `h` of
`L h + ½ ∫₀¹ h(u) q(u) du`, for any function `q`, with values in `[-∞, ∞]`. -/
noncomputable def stepPathConjugate (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (q : ℝ → ℝ) : EReal :=
  ⨆ (k : ℕ) (ζ : ℕ → ℝ) (h : ℕ → ℝ) (_ : IsStepPath k ζ h),
    ((L k ζ h + (∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u) / 2 : ℝ) : EReal)

theorem stepPathConjugate_def (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (q : ℝ → ℝ) :
    stepPathConjugate L q = ⨆ (k : ℕ) (ζ : ℕ → ℝ) (h : ℕ → ℝ) (_ : IsStepPath k ζ h),
      ((L k ζ h + (∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u) / 2 : ℝ) : EReal) := rfl

theorem le_stepPathConjugate (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (q : ℝ → ℝ) (hh : IsStepPath k ζ h) :
    ((L k ζ h + (∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u) / 2 : ℝ) : EReal) ≤
      stepPathConjugate L q :=
  le_iSup₂_of_le k ζ (le_iSup₂_of_le h hh le_rfl)

/-- The conjugate depends only on the values of the path almost everywhere on `(0, 1)`. -/
theorem stepPathConjugate_congr_ae (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) {q q' : ℝ → ℝ}
    (h : q =ᵐ[volume.restrict (Ioo 0 1)] q') : stepPathConjugate L q = stepPathConjugate L q' := by
  refine iSup_congr fun k => iSup_congr fun ζ => iSup_congr fun h' => iSup_congr fun _ => ?_
  rw [intervalIntegral.integral_congr_ae]
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [h] with u hu
  rw [hu]

/-- A step path times an integrable function is integrable. -/
theorem IsStepPath.intervalIntegrable_mul (hh : IsStepPath k ζ h) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    IntervalIntegrable (fun u => stepPath k ζ h u * q u) volume 0 1 := by
  have hb : ∀ u, ‖stepPath k ζ h u‖ ≤ h k := fun u => by
    rw [Real.norm_of_nonneg (hh.stepPath_nonneg u)]
    exact hh.stepPath_le u
  have hm := measurable_stepPath k ζ h
  exact ⟨hq.1.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb),
    hq.2.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)⟩

/-- **The integral of a step path times a function** `q` is a combination of the tail integrals of
`q` at the nodes of the partition, with the increments of the path as coefficients. -/
theorem IsStepPath.integral_mul_eq_sum_tail (hh : IsStepPath k ζ h) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    ∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u =
      ∑ p ∈ Finset.range k, (h (p + 1) - h p) * ∫ u in ζ p..1, q u := by
  have hq' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hq
  have e (p : ℕ) (hp : p < k) (u : ℝ) : (if ζ p ≤ u then h (p + 1) - h p else 0) * q u =
      (h (p + 1) - h p) * (Ici (ζ p)).indicator q u := by
    by_cases hu : ζ p ≤ u <;> simp [hu]
  have hi (p : ℕ) : IntervalIntegrable ((Ici (ζ p)).indicator q) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hq'.indicator measurableSet_Ici)
  simp only [stepPath_def, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun p hp => by
    simpa only [e p (Finset.mem_range.1 hp)] using (hi p).const_mul _]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := Finset.mem_range.1 hp
  simp only [e p hp]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (hh.weight_le_one hp.le),
    setIntegral_indicator measurableSet_Ici]
  congr 1
  refine setIntegral_congr_set ?_
  have h0 := hh.weight_nonneg hp.le
  exact (EventuallyEqSet.inter .rfl Ioi_ae_eq_Ici.symm).trans
    (.of_eq (by rw [Ioc_inter_Ioi, max_eq_right h0]))

/-- **Summation by parts for a step path:** the sum of the increments with the weights `ζ p` is the
distance of the integral of the path from its largest value. -/
theorem IsStepPath.sum_weight_mul_sub (hh : IsStepPath k ζ h) :
    ∑ p ∈ Finset.range k, ζ p * (h (p + 1) - h p) =
      h k - ∫ u in (0 : ℝ)..1, stepPath k ζ h u := by
  have key := hh.integral_mul_eq_sum_tail (q := fun _ => 1) (by simp)
  have h1 := Finset.sum_range_sub h k
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at key
  rw [hh.value_zero, sub_zero] at h1
  rw [key, ← h1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The conjugate is nondecreasing in the tail order:** if `∫ q ≤ ∫ q'` over `[s, 1]` for every
`s ∈ [0, 1]`, then `S(q) ≤ S(q')`, because step paths are nonnegative and nondecreasing. -/
theorem stepPathConjugate_le_of_forall_integral_le (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    {q q' : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (hq' : IntervalIntegrable q' volume 0 1)
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, q u ≤ ∫ u in s..1, q' u) :
    stepPathConjugate L q ≤ stepPathConjugate L q' := by
  refine iSup_mono fun k => iSup_mono fun ζ => iSup_mono fun h => iSup_mono fun hh => ?_
  refine EReal.coe_le_coe_iff.2 (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ two_pos.le))
  rw [hh.integral_mul_eq_sum_tail hq, hh.integral_mul_eq_sum_tail hq']
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
    (sub_nonneg.2 (hh.value_le_succ (Finset.mem_range.1 hp)))
  have hp := (Finset.mem_range.1 hp).le
  exact hle _ ⟨hh.weight_nonneg hp, hh.weight_le_one hp⟩

/-- The conjugate is nondecreasing in the pointwise order of the paths. -/
theorem stepPathConjugate_mono (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) {q q' : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (hq' : IntervalIntegrable q' volume 0 1)
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ q' u) :
    stepPathConjugate L q ≤ stepPathConjugate L q' :=
  stepPathConjugate_le_of_forall_integral_le L hq hq' fun s hs => by
    have hs' : uIcc s 1 ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hs.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hs.1
    exact intervalIntegral.integral_mono_on_of_le_Ioo hs.2 (hq.mono_set hs') (hq'.mono_set hs')
      fun u hu => h u ⟨hs.1.trans_lt hu.1, hu.2⟩

end SpinGlasses
