/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.EntropyMethod.WeaklySelfBounding
import LeanMachineLearning.ForMathlib.Probability.Concentration.BoundedIncrements
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstComparison
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Lower and upper tails of generalized self-bounding functions

Let `f ≥ 0` be a function of independent coordinates, let `g i` be functions that do not depend on
the coordinate `i`, and let `v = a E f + b`. In Tau Ceti, `f` is *weakly `(a, b)`-self-bounding* if
`∑ i, (f - g i)² ≤ a f + b`, and then the upper tail is sub-gamma with the scale `a / 2`
(`TauCeti.IsWeaklySelfBounding.hasSubgammaMGF`). This file contains two further bounds, with the
number `c = (3 a - 1) / 6`.

* If also `f - g i ≤ 1`, then the lower tail is sub-gamma with the variance `v` and the scale
  `max (-c) 0`. So it is sub-Gaussian for `a ≥ 1 / 3`.
* If `0 ≤ f - g i ≤ 1` and `∑ i, (f - g i) ≤ a f + b`, then the upper tail is sub-gamma with the
  variance `v` and the scale `max c 0`. So it is sub-Gaussian for `a ≤ 1 / 3`.

Both follow from `ProbabilityTheory.cgf_le_sq_div_of_entropy_le_mul_integral_affine_mul`, the first
one for `-f`. The lower tail needs the inequality `(exp s - s - 1) (1 - s / 6)² ≤ s² / 2` for
`0 ≤ s ≤ 6`, which is `Real.exp_sub_sub_one_mul_sq_le`.

## Main results

* `TauCeti.IsWeaklySelfBounding.cgf_neg_le`, `TauCeti.IsWeaklySelfBounding.measureReal_le_sub_le`:
  the lower tail.
* `TauCeti.measureReal_sq_le_integral_sub_le_of_sum_sq_sub_le`,
  `TauCeti.measureReal_le_integral_sub_le_of_sum_sq_sub_le_of_sq_sub_le`: the lower tail of `f²` and
  of `f`, if the squared distances of `f` to functions of the other coordinates have a bounded sum.
* `TauCeti.hasSubgammaMGF_sub_integral_pi_of_sum_sub_le`: the upper tail.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 6.20 and 6.21, Lemma 6.22 and Corollary 6.24.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped NNReal

/-- A bound for the exponential function on `[0, 6]`. The Taylor coefficients of both sides agree up
to the order `4`. It is stronger than `exp s - s - 1 ≤ s² / (2 (1 - s / 3))`, which holds for
`s < 3`. -/
theorem Real.exp_sub_sub_one_mul_sq_le {s : ℝ} (h0 : 0 ≤ s) (h6 : s ≤ 6) :
    (exp s - s - 1) * (1 - s / 6) ^ 2 ≤ s ^ 2 / 2 := by
  rcases h6.eq_or_lt with rfl | h6
  · norm_num
  -- The quotient `exp (-s) (36 + 24 s + 7 s² + s³) / (6 - s)²` is nondecreasing.
  have hd (x : ℝ) (hx : x < 6) :
      HasDerivAt (fun x ↦ exp (-x) * (36 + 24 * x + 7 * x ^ 2 + x ^ 3) / (6 - x) ^ 2)
        (exp (-x) * x ^ 4 / (6 - x) ^ 3) x := by
    have h : 6 - x ≠ 0 := (sub_pos.2 hx).ne'
    have hp : HasDerivAt (fun x : ℝ ↦ 36 + 24 * x + 7 * x ^ 2 + x ^ 3)
        (24 + 14 * x + 3 * x ^ 2) x :=
      ((((hasDerivAt_const_mul 24).const_add 36).fun_add ((hasDerivAt_pow 2 x).const_mul 7)).fun_add
        (hasDerivAt_pow 3 x)).congr_deriv (by push_cast; ring)
    refine (((hasDerivAt_neg' x).exp.fun_mul hp).fun_div
      (((hasDerivAt_id' x).const_sub 6).fun_pow 2) (pow_ne_zero 2 h)).congr_deriv ?_
    push_cast
    field_simp
    ring
  have hmono : MonotoneOn
      (fun x ↦ exp (-x) * (36 + 24 * x + 7 * x ^ 2 + x ^ 3) / (6 - x) ^ 2) (Ico 0 6) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 6)
      (fun x hx ↦ (hd x hx.2).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx).2).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx' := (interior_subset hx).2
    rw [(hd x hx').deriv]
    exact div_nonneg (by positivity) (pow_nonneg (sub_nonneg.2 hx'.le) 3)
  have h := hmono ⟨le_rfl, by norm_num⟩ ⟨h0, h6⟩ h0
  simp only [neg_zero, exp_zero] at h
  rw [le_div_iff₀ (pow_pos (sub_pos.2 h6) 2)] at h
  have h1 := mul_le_mul_of_nonneg_left h (exp_pos s).le
  have h2 : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [← mul_assoc, ← mul_assoc, h2] at h1
  linarith

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {a b : ℝ≥0} {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- The weight `(a f + b) exp (s f)` in the entropy bounds is integrable. -/
private theorem IsWeaklySelfBounding.integrable_affine_mul_exp (h : IsWeaklySelfBounding a b f g)
    (hf : Measurable f) (s : ℝ) :
    Integrable (fun x ↦ (a * f x + b) * exp (s * f x)) (Measure.pi P) := by
  refine (((h.integrable_mul_exp_mul hf.aemeasurable s).const_mul a).add
    ((h.integrable_exp_mul hf.aemeasurable s).const_mul b)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- The inequality for the weight in the upper tail. -/
private theorem upper_weight_mul_le (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ((1 - max ((3 * a - 1) / 6) 0 * s) ^ 2 + a * s * (1 - max ((3 * a - 1) / 6) 0 * s / 2)) *
      (exp (-s) + s - 1) ≤ s ^ 2 / 2 := by
  have hφ : 0 ≤ exp (-s) + s - 1 := by linarith [add_one_le_exp (-s)]
  have h2 := exp_le_one_add_add_sq_div_of_le (le_refl (-s)) (by linarith)
  have h3 : 0 < 1 + s / 3 := by linarith
  have h4 : exp (-s) + s - 1 ≤ s ^ 2 / (2 * (1 + s / 3)) := by
    rw [neg_div, sub_neg_eq_add, neg_sq] at h2
    linarith
  rw [le_div_iff₀ (by positivity)] at h4
  refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ 1 + s / 3) hφ).trans (by linarith)
  rcases le_total ((3 * a - 1) / 6) 0 with h5 | h5
  · rw [max_eq_right h5]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 1 / 3 - a) hs]
  · rw [max_eq_left h5]
    nlinarith only [mul_nonneg h5 (sq_nonneg s)]

/-- **The lower tail of a weakly self-bounding function, exponential moments** (Boucheron, Lugosi
and Massart, Theorem 6.20). Let `f` be weakly `(a, b)`-self-bounding with `f - g i ≤ 1`. Then
`log E exp (-t f) ≤ -t E f + (a E f + b) t² / (2 (1 - γ t))` with `γ = max ((1 - 3 a) / 6) 0`, for
`0 ≤ t < 6` with `a t < 2`. -/
theorem IsWeaklySelfBounding.cgf_neg_le (h : IsWeaklySelfBounding a b f g)
    (h1 : ∀ i x, f x - g i x ≤ 1) (hf : Measurable f) (hg : ∀ i, Measurable (g i)) {t : ℝ}
    (ht : 0 ≤ t) (ht6 : t < 6) (hat : a * t < 2) :
    cgf f (Measure.pi P) (-t) ≤ -t * ∫ x, f x ∂Measure.pi P +
      (a * ∫ x, f x ∂Measure.pi P + b) * (t ^ 2 / (2 * (1 - max ((1 - 3 * a) / 6 : ℝ) 0 * t))) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have hi (s : ℝ) := h.integrable_exp_mul (P := P) hf.aemeasurable s
  have hfe (s : ℝ) := h.integrable_mul_exp_mul (P := P) hf.aemeasurable s
  have hneg (s : ℝ) (x : ∀ i, α i) : s * (-f) x = -s * f x := by simp
  have hw (x : ∀ i, α i) : -(a : ℝ) * (-f) x + b = a * f x + b := by simp
  have key := cgf_le_sq_div_of_entropy_le_mul_integral_affine_mul (μ := Measure.pi P) (X := -f)
    (a := -a) (b := b) (γ := max ((1 - 3 * a) / 6) 0) (ρ := fun s ↦ exp s - s - 1)
    (h.integrable hf.aemeasurable).neg ht (by simpa only [hneg] using hi (-t)) (le_max_right _ _)
    ?_ (fun s hs ↦ ?_) (ae_of_all _ fun x ↦ ?_) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · rw [cgf_neg] at key
    simpa only [Pi.neg_apply, integral_neg, mul_neg, neg_mul, neg_neg] using key
  · rcases le_total ((1 - 3 * (a : ℝ)) / 6) 0 with h2 | h2
    · simp [max_eq_right h2]
    · rw [max_eq_left h2]
      nlinarith only [mul_nonneg ha0 ht.le, ht6]
  · rcases le_total ((1 - 3 * (a : ℝ)) / 6) 0 with h2 | h2
    · rw [max_eq_right h2]
      linarith [mul_le_mul_of_nonneg_left hs.2.le ha0]
    · rw [max_eq_left h2]
      linarith [hs.2]
  · simp only [hw]
    exact add_nonneg (mul_nonneg ha0 (h.nonneg x)) b.coe_nonneg
  · have hφ : 0 ≤ exp s - s - 1 := by linarith [add_one_le_exp s]
    refine (mul_le_mul_of_nonneg_right ?_ hφ).trans ((mul_comm _ _).trans_le
      (exp_sub_sub_one_mul_sq_le hs.1.le (hs.2.le.trans ht6.le)))
    rcases le_total ((1 - 3 * (a : ℝ)) / 6) 0 with h2 | h2
    · rw [max_eq_right h2]
      nlinarith only [mul_nonneg (by linarith : 0 ≤ (a : ℝ) - 1 / 3) hs.1.le, sq_nonneg s]
    · rw [max_eq_left h2]
      nlinarith only [mul_nonneg ha0 (sq_nonneg s)]
  · have h3 := entropy_exp_pi_le_of_sum_sq_sub_le_of_le_add (P := P) (f := -f)
      (g := fun i x ↦ -g i x) (V := fun x ↦ a * f x + b) (b := 1) (t := s) hf.neg
      (fun i ↦ (hg i).neg) (fun i x y ↦ by simp only [h.update_eq]) one_pos
      (ae_of_all _ fun x i ↦ by simpa [neg_add_eq_sub, sub_le_iff_le_add'] using h1 i x)
      (ae_of_all _ fun x ↦ by simpa [neg_add_eq_sub] using h.sum_sq_sub_le x) hs.1.le
      ((hfe (-s)).neg.congr (ae_of_all _ fun x ↦ by
        simp only [Pi.neg_apply, neg_mul, mul_neg]))
      (by simpa only [hneg] using h.integrable_affine_mul_exp (P := P) hf (-s))
    simpa only [one_mul, one_pow, div_one, hw] using h3

/-- **The lower tail of a weakly self-bounding function** (Boucheron, Lugosi and Massart, Theorem
6.20). Let `f` be weakly `(a, b)`-self-bounding with `f - g i ≤ 1`. Then
`P (f ≤ E f - r) ≤ exp (-r² / (2 (a E f + b + γ r)))` with `γ = max ((1 - 3 a) / 6) 0`. -/
theorem IsWeaklySelfBounding.measureReal_le_sub_le (h : IsWeaklySelfBounding a b f g)
    (h1 : ∀ i x, f x - g i x ≤ 1) (hf : Measurable f) (hg : ∀ i, Measurable (g i)) {r : ℝ}
    (hr : 0 ≤ r) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - r} ≤
      exp (-(r ^ 2 / (2 * (a * ∫ x, f x ∂Measure.pi P + b +
        max ((1 - 3 * a) / 6 : ℝ) 0 * r)))) := by
  set m := ∫ x, f x ∂Measure.pi P
  set γ : ℝ := max ((1 - 3 * a) / 6 : ℝ) 0
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have hb0 : (0 : ℝ) ≤ b := b.coe_nonneg
  have hγ : 0 ≤ γ := le_max_right _ _
  have hγ1 : (1 - 3 * (a : ℝ)) / 6 ≤ γ := le_max_left _ _
  have hm : 0 ≤ m := integral_nonneg h.nonneg
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rcases lt_or_ge m r with hrm | hrm
  · have : {x | f x ≤ m - r} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ (hx.trans_lt (sub_neg.2 hrm)).not_ge (h.nonneg x)
    rw [this, measureReal_empty]
    exact (exp_pos _).le
  -- Chernoff's bound at a rate `s` in the admissible range.
  have key (s : ℝ) (hs : 0 ≤ s) (hs6 : s < 6) (has : a * s < 2) :
      (Measure.pi P).real {x | f x ≤ m - r} ≤
        exp (-(s * r) + (a * m + b) * (s ^ 2 / (2 * (1 - γ * s)))) := by
    refine (measure_le_le_exp_cgf (m - r) (neg_nonpos.2 hs)
      (h.integrable_exp_mul hf.aemeasurable _)).trans (exp_le_exp.2 ?_)
    linarith [h.cgf_neg_le (P := P) h1 hf hg hs hs6 has]
  have hv0 : 0 ≤ a * m + b := by positivity
  rcases hv0.eq_or_lt with hv | hv
  · -- If `a E f + b = 0`, then `a = 0`, and the rate `3` is good enough.
    have ha : (a : ℝ) = 0 := by
      have h2 := mul_nonneg ha0 hm
      exact (mul_eq_zero.1 (by linarith : (a : ℝ) * m = 0)).resolve_right (hr.trans_le hrm).ne'
    have hγ6 : γ = 1 / 6 := by simp [γ, ha]
    refine (key 3 (by norm_num) (by norm_num) (by simp [ha])).trans (exp_le_exp.2 (le_of_eq ?_))
    rw [← hv, hγ6]
    field_simp
    ring
  have hD : 0 < a * m + b + γ * r := by positivity
  refine (key (r / (a * m + b + γ * r)) (by positivity) ?_ ?_).trans (exp_le_exp.2 (le_of_eq ?_))
  · rw [div_lt_iff₀ hD]
    rcases ha0.eq_or_lt with ha | ha
    · rw [← ha] at hv hγ1 ⊢
      nlinarith only [mul_le_mul_of_nonneg_right hγ1 hr.le, hv]
    · nlinarith only [mul_le_mul_of_nonneg_right hγ1 hr.le, mul_le_mul_of_nonneg_left hrm ha0,
        mul_pos ha hr, hb0]
  · rw [← mul_div_assoc, div_lt_iff₀ hD]
    linarith [mul_le_mul_of_nonneg_left hrm ha0, mul_nonneg hγ hr.le]
  · have h2 : 1 - γ * (r / (a * m + b + γ * r)) = (a * m + b) / (a * m + b + γ * r) := by
      field_simp
      ring
    rw [h2]
    field_simp
    ring

/-- **The lower tail of a square** (Boucheron, Lugosi and Massart, Corollary 6.24). Let
`∑ i, (f - g i)² ≤ v`, where `g i` does not depend on the coordinate `i`, let `|g i| ≤ |f|`, and let
`f² - (g i)² ≤ 1`. Then `f²` is weakly `(4 v, 0)`-self-bounding, and
`P (f² ≤ E f² - r) ≤ exp (-r² / (2 (4 v E f² + γ r)))` with `γ = max ((1 - 12 v) / 6) 0`. -/
theorem measureReal_sq_le_integral_sub_le_of_sum_sq_sub_le {v : ℝ≥0} (hf : Measurable f)
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (update x i y) = g i x)
    (hgf : ∀ i x, |g i x| ≤ |f x|) (h1 : ∀ i x, f x ^ 2 - g i x ^ 2 ≤ 1)
    (hv : ∀ x, ∑ i, (f x - g i x) ^ 2 ≤ v) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi P).real {x | f x ^ 2 ≤ ∫ y, f y ^ 2 ∂Measure.pi P - r} ≤
      exp (-(r ^ 2 / (2 * (4 * v * ∫ x, f x ^ 2 ∂Measure.pi P +
        max ((1 - 12 * v) / 6 : ℝ) 0 * r)))) := by
  have h : IsWeaklySelfBounding (4 * v) 0 (fun x ↦ f x ^ 2) fun i x ↦ g i x ^ 2 := by
    refine isWeaklySelfBounding_def.2 ⟨fun x ↦ sq_nonneg _, fun i x y ↦ by simp only [hgi],
      fun i x ↦ sq_nonneg _, fun x ↦ ?_⟩
    calc ∑ i, (f x ^ 2 - g i x ^ 2) ^ 2 ≤ ∑ i, (f x - g i x) ^ 2 * (4 * f x ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h2 : (f x + g i x) ^ 2 ≤ 4 * f x ^ 2 := by
            nlinarith only [sq_nonneg (f x - g i x), sq_le_sq.2 (hgf i x)]
          calc (f x ^ 2 - g i x ^ 2) ^ 2 = (f x - g i x) ^ 2 * (f x + g i x) ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ v * (4 * f x ^ 2) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hv x) (by positivity)
      _ = _ := by
          push_cast
          ring
  have key := h.measureReal_le_sub_le (P := P) h1 (hf.pow_const 2) (fun i ↦ (hg i).pow_const 2) hr
  push_cast at key
  rwa [add_zero, ← mul_assoc 3 4 (v : ℝ), show (3 * 4 : ℝ) = 12 by norm_num] at key

/-- **A sub-Gaussian lower tail from a bound for the square** (Boucheron, Lugosi and Massart,
Corollary 6.24). Under the assumptions of `measureReal_sq_le_integral_sub_le_of_sum_sq_sub_le` with
`f ≥ 0` and `v ≥ 1 / 12`, `P (f ≤ E f - r) ≤ exp (-r² / (8 v))`. -/
theorem measureReal_le_integral_sub_le_of_sum_sq_sub_le_of_sq_sub_le {v : ℝ≥0} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (update x i y) = g i x)
    (hgf : ∀ i x, |g i x| ≤ |f x|) (h1 : ∀ i x, f x ^ 2 - g i x ^ 2 ≤ 1)
    (hv : ∀ x, ∑ i, (f x - g i x) ^ 2 ≤ v) (hv12 : 1 / 12 ≤ (v : ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - r} ≤ exp (-(r ^ 2 / (8 * v))) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  set M := √(∫ x, f x ^ 2 ∂Measure.pi P)
  have hM2 : M ^ 2 = ∫ x, f x ^ 2 ∂Measure.pi P := sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)
  have hL := (memLp_and_variance_pi_le_integral_of_sum_sq_sub_le (P := P) hf
    (integrable_const (v : ℝ)) hg hgi (ae_of_all _ hv)).1
  have hm : ∫ x, f x ∂Measure.pi P ≤ M := by
    refine le_sqrt_of_sq_le ?_
    have h := variance_nonneg f (Measure.pi P)
    rw [variance_eq_sub hL] at h
    simpa using h
  have hsub : {x | f x ≤ ∫ y, f y ∂Measure.pi P - r} ⊆
      {x | f x ^ 2 ≤ ∫ y, f y ^ 2 ∂Measure.pi P - r * M} := fun x (hx : _ ≤ _) ↦ by
    change f x ^ 2 ≤ _
    rw [← hM2]
    nlinarith only [hx, hm, hf0 x, hr]
  have hM0 : 0 ≤ M := sqrt_nonneg _
  clear_value M
  rcases hM0.eq_or_lt with hM | hM
  · have : {x | f x ≤ ∫ y, f y ∂Measure.pi P - r} = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : _ ≤ _) ↦ by linarith [hf0 x]
    rw [this, measureReal_empty]
    exact (exp_pos _).le
  refine (measureReal_mono hsub).trans ((measureReal_sq_le_integral_sub_le_of_sum_sq_sub_le hf hg
    hgi hgf h1 hv (mul_nonneg hr.le hM.le)).trans_eq ?_)
  rw [max_eq_right (by linarith), ← hM2]
  congr 2
  field_simp
  ring

/-- **The upper tail under a linear self-bounding condition** (Boucheron, Lugosi and Massart,
Theorem 6.21). Let `f ≥ 0`, let `0 ≤ f - g i ≤ 1`, where `g i` does not depend on the coordinate
`i`, and let `∑ i, (f - g i) ≤ a f + b`. Then `f - E f` is sub-gamma on the right with the variance
factor `a E f + b` and the scale `max ((3 a - 1) / 6) 0`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_sum_sub_le (hf : Measurable f)
    (hg : ∀ i, Measurable (g i)) (hf0 : ∀ x, 0 ≤ f x) (hgi : ∀ i x y, g i (update x i y) = g i x)
    (h1 : ∀ i x, f x - g i x ∈ Icc 0 1) (hsum : ∀ x, ∑ i, (f x - g i x) ≤ a * f x + b) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P)
      (a * (∫ y, f y ∂Measure.pi P).toNNReal + b) ((3 * a - 1) / 6 : ℝ).toNNReal
      (Measure.pi P) := by
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have hm : 0 ≤ ∫ y, f y ∂Measure.pi P := integral_nonneg hf0
  -- The positive parts of `g i` are witnesses for the weak self-bounding property.
  have h : IsWeaklySelfBounding a b f fun i x ↦ max (g i x) 0 := by
    refine isWeaklySelfBounding_def.2 ⟨hf0, fun i x y ↦ by simp only [hgi],
      fun i x ↦ le_max_right _ _, fun x ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans (hsum x)⟩
    have h2 : 0 ≤ f x - max (g i x) 0 := sub_nonneg.2 (max_le (sub_nonneg.1 (h1 i x).1) (hf0 x))
    have h3 : f x - max (g i x) 0 ≤ f x - g i x := sub_le_sub_left (le_max_left _ _) _
    nlinarith only [h2, h3, (h1 i x).2]
  have hi (s : ℝ) := h.integrable_exp_mul (P := P) hf.aemeasurable s
  have hfe (s : ℝ) := h.integrable_mul_exp_mul (P := P) hf.aemeasurable s
  refine ⟨fun t _ _ ↦ integrable_exp_mul_sub_const_iff.2 (hi t), fun t ht hct ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [coe_toNNReal'] at hct ⊢
  have key := cgf_le_sq_div_of_entropy_le_mul_integral_affine_mul (μ := Measure.pi P) (X := f)
    (a := a) (b := b) (γ := max ((3 * a - 1) / 6) 0) (ρ := fun s ↦ exp (-s) + s - 1)
    (h.integrable hf.aemeasurable) ht (hi t) (le_max_right _ _) hct (fun s hs ↦ ?_)
    (ae_of_all _ fun x ↦ add_nonneg (mul_nonneg ha0 (hf0 x)) b.coe_nonneg) (fun s hs ↦ ?_)
    fun s hs ↦ ?_
  · rw [mgf_sub_const, ← exp_cgf (hi t), ← exp_add]
    refine exp_le_exp.2 ?_
    push_cast
    rw [coe_toNNReal _ hm, mul_div_assoc]
    linarith
  · have h2 : max ((3 * (a : ℝ) - 1) / 6) 0 * s < 1 :=
      (mul_le_mul_of_nonneg_left hs.2.le (le_max_right _ _)).trans_lt hct
    linarith [mul_nonneg ha0 hs.1.le]
  · exact upper_weight_mul_le a hs.1.le
  · refine (entropy_exp_pi_le_integral_mul_of_sum_le
      (V := fun x ↦ (exp (-s) + s - 1) * (a * f x + b)) hf hg hgi (ae_of_all _ fun x ↦ ?_) (hfe s)
      (by simpa only [mul_assoc] using
        (h.integrable_affine_mul_exp (P := P) hf s).const_mul (exp (-s) + s - 1))).trans_eq
      (by simp only [mul_assoc, integral_const_mul])
    have hφ : 0 ≤ exp (-s) + s - 1 := by linarith [add_one_le_exp (-s)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum x) hφ)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2 := convexOn_exp.2 (mem_univ (-s)) (mem_univ 0) (h1 i x).1
      (sub_nonneg.2 (h1 i x).2) (add_sub_cancel _ _)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one, mul_neg] at h2
    rw [mul_comm s]
    linarith

end TauCeti
