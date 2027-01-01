/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.PositiveAssociation
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstTruncation
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.Probability.Concentration.EntropyMethod.BoundedDifferences
import TauCeti.Probability.Concentration.EntropyMethod.ExponentialEfronStein

/-!
# Variance proxies that are negatively correlated with the function

Let `f` be a function of independent coordinates, and let `V` bound the sum of its squared drops. If
`V` is at most a constant `v`, then the upper tail of `f` is that of a normal variable with a
variance of the order `v`. This file shows that the mean of `V` can take the place of `v`, if `V` is
not positively correlated with the increasing functions of `f`. The reason is that in Herbst's
argument `V` occurs only in the means `E[V exp (s f)]`.

The condition on the correlation holds in two cases. In the first one `V` is a decreasing function
of `f`. In the second one the coordinates have values in linearly ordered sets, `f` is increasing
and `V` is decreasing in each coordinate; this is Harris' inequality.

An example is a function `f` whose squared drops are bounded by a small constant `v` on a set `A`,
and by a large constant `c` outside of `A`. If `f` and `A` are increasing, the variance is at most
of the order `v + c P(Aᶜ)`. Without the monotonicity of `f` this is false: see
`ProbabilityTheory.exp_lt_measureReal_integral_add_lt_of_antitone`.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_drop_le_of_integral_mul_le`: the bound for
  the mean squared drops under resampling.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_sum_sq_sub_le_of_integral_mul_le`: the bound
  for the distances to functions of the other coordinates, with a better constant.
* `ProbabilityTheory.IsPositivelyAssociated.integral_mul_comp_le`: Harris' inequality in the form of
  the condition on the correlation.
* `ProbabilityTheory.hasSubgammaMGF_integral_sub_pi_of_monotone_of_rise_le`: the lower tail of an
  increasing function whose squared rises are bounded by an increasing function.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_monotone_of_isUpperSet`: almost bounded
  differences.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 6.7 and 6.8.
-/

public section

open MeasureTheory Real Set Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

section General

/-- The condition on the correlation for the exponentials of the truncations. -/
private theorem integral_mul_exp_min_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f V : Ω → ℝ} (hcorr : ∀ φ : ℝ → ℝ, Monotone φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∫ x, V x * φ (f x) ∂μ ≤ (∫ x, V x ∂μ) * ∫ x, φ (f x) ∂μ) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∫ x, V x * exp (s * min (f x) n) ∂μ ≤ (∫ x, V x ∂μ) * ∫ x, exp (s * min (f x) n) ∂μ := by
  refine hcorr (fun y ↦ exp (s * min y n)) (fun x y hxy ↦ exp_le_exp.2
    (mul_le_mul_of_nonneg_left (min_le_min_right _ hxy) hs)) ⟨exp (s * n), fun x ↦ ?_⟩
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f V : (∀ i, α i) → ℝ}

/-- **The upper tail with the mean of a random variance proxy.** Let `V` bound the sum of the mean
squared drops of `f` under resampling, and let `V` not be positively correlated with the increasing
functions of `f`. Then `E exp (t (f - E f)) ≤ exp (t² E V)` for `t ≥ 0`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_drop_le_of_integral_mul_le (hf : Measurable f)
    (hV : Integrable V (Measure.pi P)) (hV0 : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hcorr : ∀ φ : ℝ → ℝ, Monotone φ → (∃ C, ∀ x, |φ x| ≤ C) → ∫ x, V x * φ (f x) ∂Measure.pi P ≤
      (∫ x, V x ∂Measure.pi P) * ∫ x, φ (f x) ∂Measure.pi P) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P)
      (2 * (∫ x, V x ∂Measure.pi P).toNNReal) 0 (Measure.pi P) := by
  have hfi : Integrable f (Measure.pi P) :=
    (memLp_and_variance_pi_le_integral_of_sum_lintegral_le hf hV hV0 hle).1.integrable one_le_two
  refine hasSubgammaMGF_sub_integral_of_entropy_min_le hfi fun n s hs ↦ ?_
  have hm : AEMeasurable (fun x ↦ min (f x) n) (Measure.pi P) :=
    (hf.min measurable_const).aemeasurable
  have hle' (x : ∀ i, α i) : min (f x) n ≤ n := min_le_right _ _
  have h := TauCeti.entropy_exp_le_of_resampling (f := fun x ↦ min (f x) n)
    (hf.min measurable_const) hs.le
    ((hfi.inf (integrable_const _)).mul_exp_mul_of_le hm hs.le hle') hV0
    (hle.mono fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (by grind) 2)).trans hx)
    (hV.mul_exp_mul_of_le hm hs.le hle')
  refine h.trans ((mul_le_mul_of_nonneg_left (integral_mul_exp_min_le hcorr hs.le n)
    (sq_nonneg s)).trans_eq ?_)
  push_cast
  rw [Real.coe_toNNReal _ (integral_nonneg_of_ae hV0)]
  ring

/-- **The upper tail with the mean of a random variance proxy, one-sided differences.** Let
`g i ≤ f` be a function that does not depend on the coordinate `i`, for example the infimum of `f`
over this coordinate. Let `∑ i, (f - g i)² ≤ V`, and let `V` not be positively correlated with the
increasing functions of `f`. Then `E exp (t (f - E f)) ≤ exp (t² E V / 2)` for `t ≥ 0`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_sum_sq_sub_le_of_integral_mul_le (hf : Measurable f)
    {g : ι → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (update x i y) = g i x) (hgf : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ≤ f x)
    (hV : Integrable V (Measure.pi P)) (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, (f x - g i x) ^ 2 ≤ V x)
    (hcorr : ∀ φ : ℝ → ℝ, Monotone φ → (∃ C, ∀ x, |φ x| ≤ C) → ∫ x, V x * φ (f x) ∂Measure.pi P ≤
      (∫ x, V x ∂Measure.pi P) * ∫ x, φ (f x) ∂Measure.pi P) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P)
      (∫ x, V x ∂Measure.pi P).toNNReal 0 (Measure.pi P) := by
  have hfi : Integrable f (Measure.pi P) :=
    (memLp_and_variance_pi_le_integral_of_sum_sq_sub_le hf hV hg hgi hle).1.integrable one_le_two
  have hV0 : 0 ≤ᵐ[Measure.pi P] V :=
    hle.mono fun x hx ↦ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hx
  refine hasSubgammaMGF_sub_integral_of_entropy_min_le hfi fun n s hs ↦ ?_
  have hm : AEMeasurable (fun x ↦ min (f x) n) (Measure.pi P) :=
    (hf.min measurable_const).aemeasurable
  have hle' (x : ∀ i, α i) : min (f x) n ≤ n := min_le_right _ _
  have h := TauCeti.entropy_exp_le_integral_mul_of_sum_sq_le (f := fun x ↦ min (f x) n) (V := V)
    (hf.min measurable_const) (g := fun i x ↦ min (g i x) n) (fun i ↦ (hg i).min measurable_const)
    (fun i x y ↦ by rw [hgi]) (hgf.mono fun x hx i ↦ min_le_min_right _ (hx i)) ?_ hs.le
    ((hfi.inf (integrable_const _)).mul_exp_mul_of_le hm hs.le hle')
    (hV.mul_exp_mul_of_le hm hs.le hle')
  · refine h.trans ((mul_le_mul_of_nonneg_left (integral_mul_exp_min_le hcorr hs.le n)
      (by positivity)).trans_eq ?_)
    rw [Real.coe_toNNReal _ (integral_nonneg_of_ae hV0)]
    ring
  · filter_upwards [hle] with x hx
    exact (Finset.sum_le_sum fun i _ ↦ sq_le_sq.2
      ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))).trans hx

end General

/-- **Harris' inequality as a condition on the correlation:** under a positively associated measure
a decreasing function `V` is not positively correlated with the increasing functions of an
increasing function `f`. -/
theorem IsPositivelyAssociated.integral_mul_comp_le {α : Type*} [Preorder α] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (h : IsPositivelyAssociated μ) {f V : α → ℝ}
    (hf : Monotone f) (hfm : Measurable f) (hV : Antitone V) (hVm : Measurable V)
    (hVi : Integrable V μ) {φ : ℝ → ℝ} (hφ : Monotone φ) (hb : ∃ C, ∀ x, |φ x| ≤ C) :
    ∫ x, V x * φ (f x) ∂μ ≤ (∫ x, V x ∂μ) * ∫ x, φ (f x) ∂μ := by
  obtain ⟨C, hC⟩ := hb
  have hm : AEStronglyMeasurable (fun x ↦ φ (f x)) μ :=
    (hφ.measurable.comp hfm).aestronglyMeasurable
  have h1 := h.integral_mul_integral_le hV.neg (hφ.comp hf) hVm.neg (hφ.measurable.comp hfm)
    hVi.neg (.of_bound hm C (ae_of_all _ fun x ↦ hC _))
    (hVi.neg.mul_bdd hm (ae_of_all _ fun x ↦ hC _))
  simpa only [Pi.neg_apply, comp_apply, integral_neg, neg_mul, neg_le_neg_iff] using h1

section Ordered

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Preorder (α i)]
  [∀ i, MeasurableSpace (α i)] {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {f V : (∀ i, α i) → ℝ}

/-- **The lower tail of an increasing function** (Boucheron, Lugosi and Massart, Exercise 6.7, for
real coordinates). Let `f` be increasing, and let the sum of its mean squared rises under resampling
be at most an increasing function `V`. Then `E exp (t (E f - f)) ≤ exp (t² E V)` for `t ≥ 0`, so
`P (f ≤ E f - r) ≤ exp (-r² / (4 E V))`. The laws of the coordinates are positively associated, for
example arbitrary laws on linearly ordered sets. -/
theorem hasSubgammaMGF_integral_sub_pi_of_monotone_of_rise_le
    (hP : ∀ i, IsPositivelyAssociated (P i)) (hf : Monotone f) (hfm : Measurable f)
    (hV : Monotone V) (hVm : Measurable V) (hVi : Integrable V (Measure.pi P))
    (hV0 : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x)) :
    TauCeti.HasSubgammaMGF (fun x ↦ ∫ y, f y ∂Measure.pi P - f x)
      (2 * (∫ x, V x ∂Measure.pi P).toNNReal) 0 (Measure.pi P) := by
  have h := hasSubgammaMGF_sub_integral_pi_of_drop_le_of_integral_mul_le (f := -f) hfm.neg hVi hV0
    (by simpa only [Pi.neg_apply, neg_sub_neg] using hle) fun φ hφ ⟨C, hC⟩ ↦ ?_
  · simpa only [Pi.neg_apply, integral_neg, neg_sub_neg] using h
  · have h1 := (IsPositivelyAssociated.pi hP).integral_mul_comp_le hf hfm hV.neg hVm.neg hVi.neg
      (φ := fun y ↦ -φ (-y)) (fun x y hxy ↦ neg_le_neg (hφ (neg_le_neg hxy)))
      ⟨C, fun x ↦ (abs_neg _).trans_le (hC _)⟩
    simpa only [Pi.neg_apply, integral_neg, neg_mul_neg] using h1

/-- **Almost bounded differences** (Boucheron, Lugosi and Massart, Exercise 6.8, there without the
necessary condition that `f` is increasing). Let `f` be increasing and let `A` be an increasing set.
Let `g i ≤ f` be a function that does not depend on the coordinate `i`, for example the infimum of
`f` over this coordinate. If `∑ i, (f - g i)²` is at most `v` on `A` and at most `c` outside of `A`,
then the upper tail of `f` is that of a normal variable with the variance `v + c P(Aᶜ)`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_monotone_of_isUpperSet
    (hP : ∀ i, IsPositivelyAssociated (P i)) (hf : Monotone f) (hfm : Measurable f)
    {g : ι → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (update x i y) = g i x) (hgf : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ≤ f x)
    {A : Set (∀ i, α i)} (hA : IsUpperSet A) (hAm : MeasurableSet A) {v c : ℝ≥0}
    (hv : ∀ᵐ x ∂Measure.pi P, x ∈ A → ∑ i, (f x - g i x) ^ 2 ≤ v)
    (hc : ∀ᵐ x ∂Measure.pi P, x ∉ A → ∑ i, (f x - g i x) ^ 2 ≤ c) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P)
      (v + c * ((Measure.pi P).real Aᶜ).toNNReal) 0 (Measure.pi P) := by
  set V : (∀ i, α i) → ℝ := fun x ↦ v + Aᶜ.indicator (fun _ ↦ (c : ℝ)) x with hVdef
  have hVi : Integrable V (Measure.pi P) :=
    (integrable_const _).add ((integrable_const _).indicator hAm.compl)
  have hVm : Measurable V := measurable_const.add (measurable_const.indicator hAm.compl)
  have hVa : Antitone V := fun x y hxy ↦ by
    refine add_le_add_right ?_ _
    by_cases hx : x ∈ A
    · simp [hx, hA hxy hx]
    · rw [indicator_of_mem (s := Aᶜ) hx]
      exact indicator_le_self' (fun _ _ ↦ c.coe_nonneg) y
  have hE : ∫ x, V x ∂Measure.pi P = v + c * (Measure.pi P).real Aᶜ := by
    rw [hVdef, integral_add (integrable_const _) ((integrable_const _).indicator hAm.compl),
      integral_indicator_const _ hAm.compl]
    simp [mul_comm]
  have h := hasSubgammaMGF_sub_integral_pi_of_sum_sq_sub_le_of_integral_mul_le hfm hg hgi hgf hVi
    ?_ fun φ hφ hb ↦ (IsPositivelyAssociated.pi hP).integral_mul_comp_le hf hfm hVa hVm hVi hφ hb
  · refine h.mono (NNReal.coe_le_coe.1 ?_) le_rfl
    push_cast
    rw [hE, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ measureReal_nonneg]
  · filter_upwards [hv, hc] with x h1 h2
    by_cases hx : x ∈ A
    · simpa [hVdef, hx] using h1 hx
    · simpa [hVdef, hx] using (h2 hx).trans (le_add_of_nonneg_left v.coe_nonneg)

end Ordered

/-- **The monotonicity of `f` is needed for almost bounded differences.** Let `X` be `true` with
probability `9 / 10`, and let `f = 0` at `true` and `f = 1` at `false`. On the increasing set
`A = {true}` the function is equal to its minimum `0`, so `v = 1 / 100` is a bound for the squared
drop, and outside of `A` the squared drop is `1`. But `P (f > E f + 4 / 5) = 1 / 10` is larger than
`exp (-(4 / 5)² / (2 (v + P (X ∉ A))))`. -/
theorem exp_lt_measureReal_integral_add_lt_of_antitone {μ : Measure Bool} [IsProbabilityMeasure μ]
    (hμ : μ.real {true} = 9 / 10) :
    exp (-((4 / 5) ^ 2 / (2 * (1 / 100 + μ.real {true}ᶜ)))) <
      μ.real {b | ∫ b, (if b then (0 : ℝ) else 1) ∂μ + 4 / 5 < if b then 0 else 1} := by
  have h0 : μ.real {true}ᶜ = 1 / 10 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _), hμ]
    norm_num
  have hc : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  have h1 : ∫ b, (if b then (0 : ℝ) else 1) ∂μ = 1 / 10 := by
    rw [hc] at h0
    simp [integral_fintype .of_finite, h0]
  have h2 : {b : Bool | ∫ b, (if b then (0 : ℝ) else 1) ∂μ + 4 / 5 < if b then 0 else 1} =
      {true}ᶜ := by
    rw [h1, hc]
    ext b
    cases b <;> norm_num
  rw [h2, h0, exp_neg]
  refine inv_lt_of_inv_lt₀ (by norm_num) ?_
  have h3 := quadratic_le_exp_of_nonneg (x := (4 / 5) ^ 2 / (2 * (1 / 100 + 1 / 10)) / 2)
    (by norm_num)
  have h4 : exp ((4 / 5) ^ 2 / (2 * (1 / 100 + 1 / 10))) =
      exp ((4 / 5) ^ 2 / (2 * (1 / 100 + 1 / 10)) / 2) ^ 2 := by
    rw [← exp_natCast_mul]
    norm_num
  rw [h4]
  norm_num at h3 ⊢
  nlinarith

end ProbabilityTheory
