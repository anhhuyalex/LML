/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathFirstVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement

/-!
# Continuity and tail order for the recursion of step paths

Let `f` have bounded first and second derivatives, with `|f'| ≤ D`. The value of the recursion of a
step path is Lipschitz in the `L¹` distance of the paths, with the constant `D ^ 2 / 2`, and it is
nonincreasing in the order in which `q ≤ p` if `∫ q ≤ ∫ p` over every interval `[s, 1]`. Both facts
follow from the first variation; the paths may have different partitions.

## Main declarations

* `SpinGlasses.abs_stepPathRecursion_sub_le`: the Lipschitz bound.
* `SpinGlasses.stepPathRecursion_le_of_forall_integral_le`: the tail order.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {T D D₂ : ℝ} {k k' : ℕ} {ζ ζ' q q' : ℕ → ℝ}

theorem stepPathDerivSecondMoment_nonneg (f : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) (p : ℕ) :
    0 ≤ stepPathDerivSecondMoment f T k ζ q p :=
  parisiDerivSecondMoment_nonneg f _ _ _ _ _

theorem stepPathDerivSecondMoment_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (T : ℝ)
    (k : ℕ) (ζ q : ℕ → ℝ) (p : ℕ) : stepPathDerivSecondMoment f T k ζ q p ≤ D ^ 2 :=
  parisiDerivSecondMoment_le hf hD _ _ _ _ _

/-- The second moments of the derivative are nondecreasing in the level. -/
theorem stepPathDerivSecondMoment_le_succ (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (T : ℝ) (ζ q : ℕ → ℝ) {p : ℕ} (hp : p < k + 1) :
    stepPathDerivSecondMoment f T k ζ q p ≤ stepPathDerivSecondMoment f T k ζ q (p + 1) :=
  parisiDerivSecondMoment_le_succ hf hD hp _ _ _

/-- **Abel's inequality** (Eq. (3.10)): if `c` is nonnegative and nondecreasing and all the tail
sums of `a` are nonnegative, then `∑ a i * c i` is nonnegative. -/
private theorem sum_mul_nonneg_of_tail_sums {a c : ℕ → ℝ} (hc0 : 0 ≤ c 0)
    (hc : ∀ i, i + 1 < k → c i ≤ c (i + 1)) (ha : ∀ j < k, 0 ≤ ∑ i ∈ Finset.Ico j k, a i) :
    0 ≤ ∑ i ∈ Finset.range k, a i * c i := by
  have key : ∀ n, n < k → c (k - 1 - n) * ∑ i ∈ Finset.Ico (k - 1 - n) k, a i ≤
      ∑ i ∈ Finset.Ico (k - 1 - n) k, a i * c i := by
    intro n
    induction n with
    | zero =>
      intro hk
      rw [show k = k - 1 + 1 by omega]
      simp [mul_comm]
    | succ n ih =>
      intro hn
      set j := k - 1 - (n + 1)
      have hj : k - 1 - n = j + 1 := by omega
      have ih := ih (by omega)
      rw [hj] at ih
      rw [Finset.sum_eq_sum_Ico_succ_bot (show j < k by omega) a,
        Finset.sum_eq_sum_Ico_succ_bot (show j < k by omega) fun i => a i * c i, mul_add]
      have := mul_le_mul_of_nonneg_right (hc j (by omega)) (ha (j + 1) (by omega))
      linarith [mul_comm (a j) (c j)]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · have h := key (k - 1) (by omega)
    rw [Nat.sub_self, Nat.Ico_zero_eq_range] at h
    exact (mul_nonneg hc0 (by simpa using ha 0 hk)).trans h

/-- The tail order for two paths with the same partition. -/
private theorem stepPathRecursion_le_of_tail_sums (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q')
    (hT : q k ≤ T) (hT' : q' k ≤ T) (ha : ∀ j < k,
      0 ≤ ∑ i ∈ Finset.Ico j k, (ζ (i + 1) - ζ i) * (q' (i + 1) - q (i + 1))) :
    stepPathRecursion f T k ζ q' ≤ stepPathRecursion f T k ζ q := by
  have hd := fun a ha => hasDerivWithinAt_stepPathRecursion_segment hf hD hf' hD₂ h h' hT hT'
    (a := a) ha
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun a ha => (hd a ha).continuousWithinAt)
    (fun a ha => (hd a (interior_subset ha)).mono interior_subset) fun a _ => by
      have := sum_mul_nonneg_of_tail_sums
        (c := fun i => stepPathDerivSecondMoment f T k ζ (fun p => q p + a * (q' p - q p)) (i + 1))
        (stepPathDerivSecondMoment_nonneg _ _ _ _ _ _)
        (fun i hi => stepPathDerivSecondMoment_le_succ hf hD _ _ _ (by omega)) ha
      linarith
  simpa using hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one

/-- The Lipschitz bound for two paths with the same partition. -/
private theorem abs_stepPathRecursion_sub_le_sum (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q')
    (hT : q k ≤ T) (hT' : q' k ≤ T) :
    |stepPathRecursion f T k ζ q' - stepPathRecursion f T k ζ q| ≤
      D ^ 2 / 2 * ∑ i ∈ Finset.Ico 0 k, (ζ (i + 1) - ζ i) * |q' (i + 1) - q (i + 1)| := by
  have hd := fun a ha => hasDerivWithinAt_stepPathRecursion_segment hf hD hf' hD₂ h h' hT hT'
    (a := a) ha
  have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := D ^ 2 / 2 * ∑ i ∈ Finset.Ico 0 k, (ζ (i + 1) - ζ i) * |q' (i + 1) - q (i + 1)|)
    (fun a _ => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · simpa using hb
  · rw [Nat.Ico_zero_eq_range, norm_div, norm_neg, Real.norm_two, div_mul_eq_mul_div,
      Finset.mul_sum]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
      two_pos.le
    have hi := Finset.mem_range.1 hi
    have hw := sub_nonneg.2 (h.strictMonoOn_weight hi.le (Nat.succ_le_of_lt hi) i.lt_succ_self).le
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hw,
      Real.norm_of_nonneg (stepPathDerivSecondMoment_nonneg _ _ _ _ _ _), mul_comm (D ^ 2)]
    exact mul_le_mul_of_nonneg_left (stepPathDerivSecondMoment_le hf hD _ _ _ _ _)
      (mul_nonneg hw (norm_nonneg _))

/-- Equality on `[0, 1)` gives equality almost everywhere on `(0, 1)`. -/
theorem ae_eq_of_eqOn_Ico {g g' : ℝ → ℝ} (h : ∀ u ∈ Ico (0 : ℝ) 1, g u = g' u) :
    g =ᵐ[volume.restrict (Ioo 0 1)] g' :=
  (ae_restrict_mem measurableSet_Ioo).mono fun u hu => h u ⟨hu.1.le, hu.2⟩

/-- An integral over `[s, 1]` with `0 ≤ s ≤ 1` depends only on the values on `[0, 1)`. -/
theorem integral_congr_of_eqOn_Ico {g g' : ℝ → ℝ} (h : ∀ u ∈ Ico (0 : ℝ) 1, g u = g' u)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∫ u in s..1, g u = ∫ u in s..1, g' u :=
  intervalIntegral.integral_congr_ae (by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu hu'
    rw [uIoc_of_le hs.2] at hu'
    exact h u ⟨hs.1.trans hu'.1.le, lt_of_le_of_ne hu'.2 hu⟩)

/-- **The value of the recursion is Lipschitz in `L¹`** (Eq. (3.7)): for step paths with any
partitions and with values at most `T`, `|V(q') - V(q)| ≤ (D ^ 2 / 2) ∫₀¹ |q' - q|`. -/
theorem abs_stepPathRecursion_sub_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h : IsStepPath k ζ q) (h' : IsStepPath k' ζ' q') (hT : q k ≤ T) (hT' : q' k' ≤ T) :
    |stepPathRecursion f T k' ζ' q' - stepPathRecursion f T k ζ q| ≤
      D ^ 2 / 2 * ∫ u in (0 : ℝ)..1, |stepPath k' ζ' q' u - stepPath k ζ q u| := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  obtain ⟨K, ξ, a, a', ha, ha', hle, hle', he, he'⟩ := exists_common_refinement h h'
  rw [← stepPathRecursion_eq_of_ae_eq hL.continuous.measurable hL.isBigO_one_add_abs ha h
      (hle.trans hT) hT (ae_eq_of_eqOn_Ico he),
    ← stepPathRecursion_eq_of_ae_eq hL.continuous.measurable hL.isBigO_one_add_abs ha' h'
      (hle'.trans hT') hT' (ae_eq_of_eqOn_Ico he')]
  refine (abs_stepPathRecursion_sub_le_sum hf hD hf' hD₂ ha ha' (hle.trans hT)
    (hle'.trans hT')).trans_eq (congrArg _ ?_)
  rw [← ha.integral_eq_sum (g := fun u => |stepPath K ξ a' u - stepPath K ξ a u|)
    (fun i hi u hu => by rw [ha.stepPath_of_mem_Ico hi hu, ha'.stepPath_of_mem_Ico hi hu])
    K.zero_le, ha.weight_zero]
  exact integral_congr_of_eqOn_Ico (fun u hu => by rw [he u hu, he' u hu])
    (left_mem_Icc.2 zero_le_one)

/-- **The tail order** (Eq. (3.9)): if `∫ q ≤ ∫ q'` over `[s, 1]` for every `s ∈ [0, 1]`, then
`V(q') ≤ V(q)`, for step paths with any partitions and with values at most `T`. -/
theorem stepPathRecursion_le_of_forall_integral_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (h : IsStepPath k ζ q) (h' : IsStepPath k' ζ' q')
    (hT : q k ≤ T) (hT' : q' k' ≤ T)
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, stepPath k ζ q u ≤ ∫ u in s..1, stepPath k' ζ' q' u) :
    stepPathRecursion f T k' ζ' q' ≤ stepPathRecursion f T k ζ q := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  obtain ⟨K, ξ, a, a', ha, ha', hl, hl', he, he'⟩ := exists_common_refinement h h'
  rw [← stepPathRecursion_eq_of_ae_eq hL.continuous.measurable hL.isBigO_one_add_abs ha h
      (hl.trans hT) hT (ae_eq_of_eqOn_Ico he),
    ← stepPathRecursion_eq_of_ae_eq hL.continuous.measurable hL.isBigO_one_add_abs ha' h'
      (hl'.trans hT') hT' (ae_eq_of_eqOn_Ico he')]
  refine stepPathRecursion_le_of_tail_sums hf hD hf' hD₂ ha ha' (hl.trans hT) (hl'.trans hT')
    fun j hj => ?_
  have hs : ξ j ∈ Icc (0 : ℝ) 1 := ⟨ha.weight_nonneg hj.le, ha.weight_le_one hj.le⟩
  have := hle (ξ j) hs
  rw [← integral_congr_of_eqOn_Ico he hs, ← integral_congr_of_eqOn_Ico he' hs,
    ha.integral_eq_sum (fun i hi u hu => ha.stepPath_of_mem_Ico hi hu) hj.le,
    ha'.integral_eq_sum (fun i hi u hu => ha'.stepPath_of_mem_Ico hi hu) hj.le] at this
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using this

end SpinGlasses
