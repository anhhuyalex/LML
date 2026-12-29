/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathApproximation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathFirstVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# Continuity and tail order for the recursion of step paths

The value of the recursion of a step path is nonincreasing in the order in which `q ≤ p` if
`∫ q ≤ ∫ p` over every interval `[s, 1]`, for every measurable function `f` of linear growth. If `f`
has the Lipschitz constant `D`, then the value is Lipschitz in the `L¹` distance of the paths, with
the constant `D ^ 2 / 2`. The paths may have different partitions. For smooth `f` both facts follow
from the first variation; the general case follows by approximation of `f`.

## Main declarations

* `SpinGlasses.abs_stepPathRecursion_sub_le`: the Lipschitz bound.
* `SpinGlasses.exists_pos_forall_abs_stepPathRecursion_sub_lt`: uniform continuity in `L¹` for
  measurable functions of linear growth.
* `SpinGlasses.stepPathRecursion_le_of_forall_integral_le`: the tail order.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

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
  · rw [Nat.Ico_zero_eq_range, norm_div, norm_neg, Real.norm_two]
    rw [div_mul_eq_mul_div, Finset.mul_sum]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
      two_pos.le
    have hi := Finset.mem_range.1 hi
    have hw := h.weight_sub_nonneg hi
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hw,
      Real.norm_of_nonneg (stepPathDerivSecondMoment_nonneg _ _ _ _ _ _)]
    rw [mul_comm (D ^ 2)]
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

/-- The Lipschitz bound for a function with two bounded derivatives and for any two partitions. -/
private theorem abs_stepPathRecursion_sub_le_of_differentiable (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (h : IsStepPath k ζ q)
    (h' : IsStepPath k' ζ' q') (hT : q k ≤ T) (hT' : q' k' ≤ T) :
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

/-- The tail order for a function with two bounded derivatives and for any two partitions. -/
private theorem stepPathRecursion_le_of_differentiable (hf : Differentiable ℝ f)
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

/-- **The value of the recursion is Lipschitz in `L¹`** (Eq. (3.7)): for a function with the
Lipschitz constant `D` and for step paths with any partitions and with values at most `T`,
`|V(q') - V(q)| ≤ (D ^ 2 / 2) ∫₀¹ |q' - q|`. -/
theorem abs_stepPathRecursion_sub_le {D : ℝ≥0} (hf : LipschitzWith D f) (h : IsStepPath k ζ q)
    (h' : IsStepPath k' ζ' q') (hT : q k ≤ T) (hT' : q' k' ≤ T) :
    |stepPathRecursion f T k' ζ' q' - stepPathRecursion f T k ζ q| ≤
      D ^ 2 / 2 * ∫ u in (0 : ℝ)..1, |stepPath k' ζ' q' u - stepPath k ζ q u| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, hgD, hgf, D₂, hD₂⟩ := hf.exists_contDiff_abs_sub_le (half_pos hε)
  have hg' : ContDiff ℝ 1 (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.of_le (by simp)
  have hb := abs_stepPathRecursion_sub_le_of_differentiable (hg.differentiable (by simp))
    (fun x => norm_deriv_le_of_lipschitz hgD) (hg'.differentiable one_ne_zero)
    (fun x => norm_deriv_le_of_lipschitz hD₂) h h' hT hT'
  have hc := fun k ζ q => abs_le.1 (abs_stepPathRecursion_sub_le_of_forall_abs_sub_le
    hgD.continuous.measurable hgD.isBigO_one_add_abs hf.continuous.measurable
    hf.isBigO_one_add_abs hgf T k ζ q)
  have hb := abs_le.1 hb
  exact abs_le.2 ⟨by linarith [(hc k ζ q).1, (hc k ζ q).2, (hc k' ζ' q').1, (hc k' ζ' q').2],
    by linarith [(hc k ζ q).1, (hc k ζ q).2, (hc k' ζ' q').1, (hc k' ζ' q').2]⟩

/-- If the total variance is `0`, then all the paths are zero and have the same value. -/
private theorem stepPathRecursion_eq_of_nonpos (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hT0 : T ≤ 0) (h : IsStepPath k ζ q) (h' : IsStepPath k' ζ' q') (hT : q k ≤ T)
    (hT' : q' k' ≤ T) : stepPathRecursion f T k ζ q = stepPathRecursion f T k' ζ' q' :=
  stepPathRecursion_eq_of_ae_eq hf hO h h' hT hT' (ae_of_all _ fun u =>
    (le_antisymm ((h.stepPath_le u).trans (hT.trans hT0)) (h.stepPath_nonneg u)).trans
      (le_antisymm ((h'.stepPath_le u).trans (hT'.trans hT0)) (h'.stepPath_nonneg u)).symm)

/-- **The value of the recursion is uniformly continuous in `L¹`** for every measurable function of
linear growth: the modulus of continuity depends only on the function and on `T`, and not on the
step paths or their partitions. -/
theorem exists_pos_forall_abs_stepPathRecursion_sub_lt (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {k k' : ℕ} {ζ ζ' q q' : ℕ → ℝ}, IsStepPath k ζ q → IsStepPath k' ζ' q' →
      q k ≤ T → q' k' ≤ T → ∫ u in (0 : ℝ)..1, |stepPath k' ζ' q' u - stepPath k ζ q u| < δ →
        |stepPathRecursion f T k' ζ' q' - stepPathRecursion f T k ζ q| < ε := by
  rcases le_or_gt T 0 with hT0 | hT0
  · refine ⟨1, one_pos, fun h h' hT hT' _ => ?_⟩
    rwa [stepPathRecursion_eq_of_nonpos hf hO hT0 h' h hT' hT, sub_self, abs_zero]
  obtain ⟨g, hg, hgc, hgf⟩ := exists_contDiff_forall_abs_stepPathRecursion_sub_lt hf hO hT0
    (ε := ε / 4) (by positivity)
  obtain ⟨D, hD⟩ := (hg.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  refine ⟨ε / (D ^ 2 + 1), by positivity, fun {k k' ζ ζ' q q'} h h' hT hT' hlt => ?_⟩
  have hb := abs_le.1 (abs_stepPathRecursion_sub_le hD h h' hT hT')
  have h1 := abs_lt.1 (hgf k ζ q h hT)
  have h2 := abs_lt.1 (hgf k' ζ' q' h' hT')
  have h3 : (D : ℝ) ^ 2 / 2 * ∫ u in (0 : ℝ)..1, |stepPath k' ζ' q' u - stepPath k ζ q u| ≤ ε / 2 :=
    calc _ ≤ (D : ℝ) ^ 2 / 2 * (ε / (D ^ 2 + 1)) := by gcongr
      _ ≤ (D ^ 2 + 1) / 2 * (ε / (D ^ 2 + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  exact abs_lt.2 ⟨by linarith [hb.1, h1.1, h1.2, h2.1, h2.2],
    by linarith [hb.2, h1.1, h1.2, h2.1, h2.2]⟩

/-- **The tail order** (Eq. (3.9)): if `∫ q ≤ ∫ q'` over `[s, 1]` for every `s ∈ [0, 1]`, then
`V(q') ≤ V(q)`, for every measurable function of linear growth and for step paths with any
partitions and with values at most `T`. -/
theorem stepPathRecursion_le_of_forall_integral_le (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (h : IsStepPath k ζ q) (h' : IsStepPath k' ζ' q')
    (hT : q k ≤ T) (hT' : q' k' ≤ T)
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, stepPath k ζ q u ≤ ∫ u in s..1, stepPath k' ζ' q' u) :
    stepPathRecursion f T k' ζ' q' ≤ stepPathRecursion f T k ζ q := by
  rcases le_or_gt T 0 with hT0 | hT0
  · exact (stepPathRecursion_eq_of_nonpos hf hO hT0 h' h hT' hT).le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, hgc, hgf⟩ := exists_contDiff_forall_abs_stepPathRecursion_sub_lt hf hO hT0
    (half_pos hε)
  obtain ⟨D, hD⟩ := hgc.deriv.exists_bound_of_continuous (hg.continuous_deriv (by simp))
  have hg' : ContDiff ℝ 1 (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.of_le (by simp)
  obtain ⟨D₂, hD₂⟩ := hgc.deriv.deriv.exists_bound_of_continuous (hg'.continuous_deriv le_rfl)
  have hb := stepPathRecursion_le_of_differentiable (hg.differentiable (by simp)) hD
    (hg'.differentiable one_ne_zero) hD₂ h h' hT hT' hle
  linarith [(abs_lt.1 (hgf k ζ q h hT)).2, (abs_lt.1 (hgf k' ζ' q' h' hT')).1]

end SpinGlasses
