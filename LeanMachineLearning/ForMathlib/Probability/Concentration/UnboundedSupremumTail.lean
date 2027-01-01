/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import LeanMachineLearning.ForMathlib.Probability.Concentration.Bousquet
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Tail bounds for suprema of unbounded empirical processes

Let `x i` be `n` independent variables with the same law, and let `S = ⨆ t, |∑ i, f t (x i)|` for a
countable family of centered functions with an envelope `F`. If `F` is bounded, Bousquet's
inequality bounds the upper tail of `S`. Here we only assume `E exp (F / b) ≤ 2`.

## The proof

We cut the functions off where `F > ρ` and center them again. Bousquet's inequality applies to the
result, with the bound `2 ρ`. The error is at most the sum of the values `F (x i)` above `ρ`, up to
a constant. If `n ≤ exp (ρ / (2 b))`, then this sum has an exponential moment at `1 / (2 b)` that
does not depend on `n`, because `exp (y / (2 b)) ≤ exp (-ρ / (2 b)) exp (y / b)` for `y > ρ`. With
`ρ = 2 b log n` we get Adamczak's inequality. Adamczak's proof uses the inequalities of
Hoffmann-Jørgensen and Talagrand for the error. They are not needed here.

## Main results

* `ProbabilityTheory.measureReal_le_sum_indicator_Ioi_le`: the tail of the sum of the large
  values of independent variables.
* `ProbabilityTheory.measureReal_one_add_mul_integral_add_le_iSup_abs_sum_le`: the tail bound for
  every level `ρ`, with explicit constants.
* `ProbabilityTheory.measureReal_one_add_mul_integral_add_le_iSup_abs_sum_le_max`: Adamczak's
  inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 15.10.
* R. Adamczak, *A tail inequality for suprema of unbounded empirical processes with applications to
  Markov chains*, Electronic Journal of Probability 13 (2008), 1000–1034.
-/

public section

open MeasureTheory Real Set TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {b ρ : ℝ}

/-- The exponential of the part of `y` above the level `ρ`. -/
private lemma exp_indicator_Ioi_div_le (hb : 0 < b) (y : ℝ) :
    exp ((Ioi ρ).indicator id y / (2 * b)) ≤ 1 + exp (-(ρ / (2 * b))) * exp (y / b) := by
  by_cases h : ρ < y
  · rw [indicator_of_mem (mem_Ioi.2 h), id, ← exp_add]
    refine (exp_le_exp.2 ?_).trans (le_add_of_nonneg_left zero_le_one)
    have h1 : ρ / (2 * b) ≤ y / (2 * b) := div_le_div_of_nonneg_right h.le (by positivity)
    have h2 : y / b = y / (2 * b) + y / (2 * b) := by field
    linarith only [h1, h2]
  · rw [indicator_of_notMem (by simpa using h), zero_div, exp_zero]
    exact le_add_of_nonneg_right (by positivity)

/-- **The mean of the large values** of a variable with an exponential moment. -/
theorem integrable_indicator_Ioi_and_integral_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {G : α → ℝ} (hb : 0 < b) (hρ : 0 ≤ ρ) (hG : Measurable G)
    (hi : Integrable (fun x => exp (G x / b)) ν) (h2 : ∫ x, exp (G x / b) ∂ν ≤ 2) :
    Integrable (fun x => (Ioi ρ).indicator id (G x)) ν ∧
      ∫ x, (Ioi ρ).indicator id (G x) ∂ν ≤ 4 * b * exp (-(ρ / (2 * b))) := by
  have h0 (y : ℝ) : 0 ≤ (Ioi ρ).indicator id y :=
    indicator_nonneg (fun z hz => hρ.trans (mem_Ioi.1 hz).le) y
  have hle (y : ℝ) : (Ioi ρ).indicator id y ≤
      2 * b * exp (-(ρ / (2 * b))) * exp (y / b) := by
    have h := (add_one_le_exp _).trans (exp_indicator_Ioi_div_le (ρ := ρ) hb y)
    have h' : (Ioi ρ).indicator id y / (2 * b) ≤ exp (-(ρ / (2 * b))) * exp (y / b) := by
      linarith only [h]
    rw [div_le_iff₀ (by positivity)] at h'
    exact h'.trans_eq (by ring)
  have hint : Integrable (fun x => (Ioi ρ).indicator id (G x)) (ν) :=
    (hi.const_mul (2 * b * exp (-(ρ / (2 * b))))).mono'
      ((measurable_id.indicator measurableSet_Ioi).comp hG).aestronglyMeasurable
      (.of_forall fun x => by rw [norm_of_nonneg (h0 _)]; exact hle _)
  refine ⟨hint, (integral_mono hint (hi.const_mul _) fun x => hle _).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)

section LargeValues

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {F : ∀ i, X i → ℝ}

/-- **The tail of the sum of the large values.** Let the `F i` be independent with
`E exp (F i / b) ≤ 2`, and let the number of variables be at most `exp (ρ / (2 b))`. Then the sum of
the values above `ρ` has an exponential tail with the scale `2 b`. The number of variables is not in
the bound. -/
theorem measureReal_le_sum_indicator_Ioi_le (hb : 0 < b) (hF : ∀ i, Measurable (F i))
    (hi : ∀ i, Integrable (fun x => exp (F i x / b)) (μ i))
    (h2 : ∀ i, ∫ x, exp (F i x / b) ∂μ i ≤ 2)
    (hρ : Fintype.card ι * exp (-(ρ / (2 * b))) ≤ 1) (s : ℝ) :
    (Measure.pi μ).real {x | s ≤ ∑ i, (Ioi ρ).indicator id (F i (x i))} ≤
      exp (2 - s / (2 * b)) := by
  have hm (i : ι) : Measurable fun x => exp ((Ioi ρ).indicator id (F i x) / (2 * b)) :=
    (((measurable_id.indicator measurableSet_Ioi).comp (hF i)).div_const _).exp
  have hdom (i : ι) : Integrable (fun x => 1 + exp (-(ρ / (2 * b))) * exp (F i x / b)) (μ i) :=
    (integrable_const _).add ((hi i).const_mul _)
  have hint (i : ι) : Integrable (fun x => exp ((Ioi ρ).indicator id (F i x) / (2 * b))) (μ i) :=
    (hdom i).mono' (hm i).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_of_nonneg (exp_pos _).le]; exact exp_indicator_Ioi_div_le hb _)
  have hle (i : ι) : ∫ x, exp ((Ioi ρ).indicator id (F i x) / (2 * b)) ∂μ i ≤
      exp (2 * exp (-(ρ / (2 * b)))) := by
    refine (integral_mono (hint i) (hdom i) fun x => exp_indicator_Ioi_div_le hb _).trans ?_
    rw [integral_add (integrable_const _) ((hi i).const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    refine le_trans ?_ (add_one_le_exp _)
    have := mul_le_mul_of_nonneg_left (h2 i) (exp_pos (-(ρ / (2 * b)))).le
    linarith only [this]
  have hexp (x : ∀ i, X i) : exp ((2 * b)⁻¹ * ∑ i, (Ioi ρ).indicator id (F i (x i))) =
      ∏ i, exp ((Ioi ρ).indicator id (F i (x i)) / (2 * b)) := by
    rw [← exp_sum, Finset.mul_sum]
    simp only [div_eq_inv_mul]
  refine (measure_ge_le_exp_mul_mgf s (t := (2 * b)⁻¹) (by positivity) ?_).trans ?_
  · simp only [hexp]
    exact Integrable.fintype_prod_dep hint
  · have hmgf : mgf (fun x : ∀ i, X i => ∑ i, (Ioi ρ).indicator id (F i (x i))) (Measure.pi μ)
        (2 * b)⁻¹ ≤ exp 2 := by
      simp only [mgf, hexp]
      rw [integral_fintype_prod_eq_prod
        (f := fun i x => exp ((Ioi ρ).indicator id (F i x) / (2 * b)))]
      refine (Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
        fun i _ => hle i).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← exp_natCast_mul]
      exact exp_le_exp.2 (by linarith only [hρ])
    refine (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

end LargeValues

section Supremum

variable {ι T β : Type*} [Fintype ι] [MeasurableSpace β] {P : Measure β} [IsProbabilityMeasure P]
  {f : T → β → ℝ} {F : β → ℝ}

omit [IsProbabilityMeasure P] in
/-- The difference between a function and its centered truncation. -/
private lemma abs_sub_indicator_sub_integral_le (hfm : ∀ t, Measurable (f t)) (hFm : Measurable F)
    (h0 : ∀ t, ∫ y, f t y ∂P = 0) (hfF : ∀ t y, |f t y| ≤ F y) (hFi : Integrable F P)
    (hL : Integrable (fun y => (Ioi ρ).indicator id (F y)) P) (t : T) (y : β) :
    |f t y - ({y | F y ≤ ρ}.indicator (f t) y - ∫ z, {y | F y ≤ ρ}.indicator (f t) z ∂P)| ≤
      (Ioi ρ).indicator id (F y) + ∫ z, (Ioi ρ).indicator id (F z) ∂P := by
  have hS : MeasurableSet {y | F y ≤ ρ} := measurableSet_le hFm measurable_const
  have hdiff (z : β) : |f t z - {y | F y ≤ ρ}.indicator (f t) z| ≤
      (Ioi ρ).indicator id (F z) := by
    by_cases h : F z ≤ ρ
    · simp [h]
    · simpa [h, not_le.1 h] using hfF t z
  have hfi : Integrable (f t) P :=
    hFi.mono' (hfm t).aestronglyMeasurable (.of_forall fun z => hfF t z)
  have hmean : |∫ z, {y | F y ≤ ρ}.indicator (f t) z ∂P| ≤
      ∫ z, (Ioi ρ).indicator id (F z) ∂P := by
    have h := integral_sub hfi (hfi.indicator hS)
    rw [h0, zero_sub] at h
    rw [← abs_neg, ← h]
    exact abs_integral_le_integral_abs.trans (integral_mono
      (hfi.sub (hfi.indicator hS)).abs hL hdiff)
  rw [← sub_add]
  exact (abs_add_le _ _).trans (add_le_add (hdiff y) hmean)

/-- The square of an envelope with `E exp (F / b) ≤ 2` has a mean of at most `4 b ^ 2`. -/
private lemma integrable_sq_and_integral_sq_le (hb : 0 < b) (hF0 : ∀ y, 0 ≤ F y)
    (hi : Integrable (fun y => exp (F y / b)) P) (h2 : ∫ y, exp (F y / b) ∂P ≤ 2) :
    Integrable (fun y => F y ^ 2) P ∧ ∫ y, F y ^ 2 ∂P ≤ 4 * b ^ 2 := by
  have hc (y : β) : F y / b = b⁻¹ * F y := div_eq_inv_mul _ _
  constructor
  · have h := (integral_pow_le_of_integral_exp_le (.of_forall fun y => div_nonneg (hF0 y) hb.le)
      hi (h2.trans_eq (exp_log two_pos).symm) 2).1.const_mul (b ^ 2)
    refine h.congr (.of_forall fun y => ?_)
    simp only [div_pow]
    field
  · simp only [hc] at hi h2
    refine (integral_pow_le_factorial_div_pow_mul_integral_exp (.of_forall hF0) (inv_pos.2 hb) hi
      2).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    norm_num [Nat.factorial]
    ring

variable [Countable T] [Nonempty T]

/-- Bousquet's inequality for the centered truncations, with absolute values. -/
private lemma measureReal_truncation_le (hfm : ∀ t, Measurable (f t)) (hFm : Measurable F)
    (hfF : ∀ t y, |f t y| ≤ F y) (hF2 : Integrable (fun y => F y ^ 2) P) (hρ : 0 < ρ) {v : ℝ≥0}
    (hv : ∀ t, Fintype.card ι * ∫ y, f t y ^ 2 ∂P ≤ v) {θ q t : ℝ} (hθ : 0 < θ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (ht : 0 ≤ t) {g : T → β → ℝ}
    (hg : ∀ t y, g t y = {y | F y ≤ ρ}.indicator (f t) y -
      ∫ z, {y | F y ≤ ρ}.indicator (f t) z ∂P) :
    (Measure.pi fun _ : ι => P).real {x | (1 + θ) * (∫ y : ι → β, ⨆ t, |∑ i, g t (y i)|
        ∂Measure.pi fun _ => P) + t ≤ ⨆ t, |∑ i, g t (x i)|} ≤
      max (exp (-(q * t ^ 2 / (2 * v))))
        (exp (-((1 - q) * t / (2 * (2 * ρ * (1 / 3 + 2 / θ)))))) := by
  have hS : MeasurableSet {y | F y ≤ ρ} := measurableSet_le hFm measurable_const
  have hhm (t : T) : Measurable ({y | F y ≤ ρ}.indicator (f t)) := (hfm t).indicator hS
  have hhb (t : T) (y : β) : |{y | F y ≤ ρ}.indicator (f t) y| ≤ ρ := by
    by_cases h : F y ≤ ρ
    · simpa [h] using (hfF t y).trans h
    · simpa [h] using hρ.le
  have hhL (t : T) : MemLp ({y | F y ≤ ρ}.indicator (f t)) 2 P :=
    .of_bound (hhm t).aestronglyMeasurable ρ (.of_forall (hhb t))
  have hgm (t : T) : Measurable (g t) := funext (hg t) ▸ (hhm t).sub_const _
  have hgb (t : T) (y : β) : |g t y| ≤ 2 * ρ := by
    rw [hg, two_mul]
    refine (abs_sub _ _).trans (add_le_add (hhb t y) ?_)
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := {y | F y ≤ ρ}.indicator (f t))
      (.of_forall fun y => (norm_eq_abs _).trans_le (hhb t y))
    simpa using h
  have hg0 (t : T) : ∫ y, g t y ∂P = 0 := by
    simp only [hg]
    rw [integral_sub ((hhL t).integrable one_le_two) (integrable_const _)]
    simp
  have hgv (t : T) : ∫ y, g t y ^ 2 ∂P ≤ ∫ y, f t y ^ 2 ∂P := by
    have h1 : ∫ y, g t y ^ 2 ∂P ≤ ∫ y, ({y | F y ≤ ρ}.indicator (f t) y) ^ 2 ∂P := by
      simp only [hg]
      rw [← variance_eq_integral (hhm t).aemeasurable]
      exact variance_le_expectation_sq (hhm t).aestronglyMeasurable
    refine h1.trans (integral_mono (hhL t).integrable_sq (hF2.mono'
      ((hfm t).pow_const 2).aestronglyMeasurable (.of_forall fun y => ?_)) fun y => ?_)
    · rw [norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfF t y) 2
    · by_cases h : F y ≤ ρ
      · simp [h]
      · simpa [h] using sq_nonneg (f t y)
  have hsup (x : ι → β) : ⨆ p : T × Bool, ∑ i, labelSign p.2 * g p.1 (x i) =
      ⨆ t, |∑ i, g t (x i)| := by
    simp only [← Finset.mul_sum]
    exact iSup_labelSign_mul_eq_iSup_abs (S := fun t => ∑ i, g t (x i))
      ⟨∑ _i : ι, 2 * ρ, forall_mem_range.2 fun t =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hgb t (x i))⟩
  have h := measureReal_one_add_mul_integral_add_le_iSup_sum_le (P := fun _ : ι => P)
    (f := fun (p : T × Bool) _ y => labelSign p.2 * g p.1 y) (b := (2 * ρ).toNNReal) (v := v)
    (fun p _ => (hgm p.1).const_mul _) (fun p _ => by rw [integral_const_mul, hg0, mul_zero])
    (Real.toNNReal_pos.2 (by positivity))
    (fun _ => .of_forall fun y p => (le_abs_self _).trans
      (by simpa [abs_mul, hρ.le] using hgb p.1 y))
    (fun p _ => .of_bound ((hgm p.1).const_mul _).aestronglyMeasurable (2 * ρ)
      (.of_forall fun y => by simpa [abs_mul] using hgb p.1 y))
    (fun p _ => ?_) hθ hq0 hq1 ht
  · simpa only [hsup, Real.coe_toNNReal (2 * ρ) (by positivity)] using h
  · have h1 : labelSign p.2 ^ 2 = 1 := by rw [← sq_abs, abs_labelSign, one_pow]
    simp only [mul_pow, h1, one_mul]
    exact (mul_le_mul_of_nonneg_left (hgv p.1) (Nat.cast_nonneg _)).trans (hv p.1)

omit [MeasurableSpace β] [IsProbabilityMeasure P] [Countable T] in
/-- The suprema for two families that are close to each other. -/
private lemma abs_iSup_abs_sum_sub_le {g : T → β → ℝ} {L : β → ℝ}
    (hfg : ∀ t y, |f t y - g t y| ≤ L y) (x : ι → β) :
    |(⨆ t, |∑ i, f t (x i)|) - (⨆ t, |∑ i, g t (x i)|)| ≤ ∑ i, L (x i) := by
  refine abs_iSup_sub_iSup_le fun t => (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hfg t (x i))

/-- The means of the suprema for two families that are close to each other. -/
private lemma integral_iSup_abs_sum_le_add {g : T → β → ℝ} (hfm : ∀ t, Measurable (f t))
    (hgm : ∀ t, Measurable (g t)) (hfF : ∀ t y, |f t y| ≤ F y) (hFi : Integrable F P) {L : β → ℝ}
    (hL : Integrable L P) (hfg : ∀ t y, |f t y - g t y| ≤ L y) :
    ∫ x : ι → β, ⨆ t, |∑ i, g t (x i)| ∂Measure.pi (fun _ => P) ≤
      (∫ x : ι → β, ⨆ t, |∑ i, f t (x i)| ∂Measure.pi fun _ => P) +
        Fintype.card ι * ∫ y, L y ∂P := by
  have hcomp {u : β → ℝ} (hu : Integrable u P) (i : ι) :
      Integrable (fun x : ι → β => u (x i)) (Measure.pi fun _ => P) :=
    (measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable hu
  have hgF (t : T) (y : β) : |g t y| ≤ F y + L y := by
    have h1 := abs_sub_abs_le_abs_sub (g t y) (f t y)
    rw [abs_sub_comm] at h1
    linarith only [h1, hfF t y, hfg t y]
  have hS : Integrable (fun x : ι → β => ⨆ t, |∑ i, f t (x i)|) (Measure.pi fun _ => P) :=
    integrable_iSup_abs_sum (fun t i _ => ((hfm t).comp (measurable_pi_apply i)).aemeasurable)
      (fun i _ => hcomp hFi i) fun i _ => .of_forall fun x t => hfF t (x i)
  have hZ : Integrable (fun x : ι → β => ⨆ t, |∑ i, g t (x i)|) (Measure.pi fun _ => P) :=
    integrable_iSup_abs_sum (fun t i _ => ((hgm t).comp (measurable_pi_apply i)).aemeasurable)
      (fun i _ => hcomp (hFi.add hL) i) fun i _ => .of_forall fun x t => hgF t (x i)
  have hsum : Integrable (fun x : ι → β => ∑ i, L (x i)) (Measure.pi fun _ => P) :=
    integrable_finsetSum _ fun i _ => hcomp hL i
  refine (integral_mono hZ (hS.add hsum) fun x => ?_).trans_eq ?_
  · have h1 := (abs_le.1 (abs_iSup_abs_sum_sub_le hfg x)).1
    simp only [Pi.add_apply]
    linarith only [h1]
  · rw [integral_add' hS hsum, integral_finsetSum _ fun i _ => hcomp hL i]
    simp [integral_comp_eval (μ := fun _ : ι => P) hL.aestronglyMeasurable]

/-- The suprema for the functions and for their centered truncations. -/
private lemma truncation_close (hfm : ∀ t, Measurable (f t)) (hFm : Measurable F)
    (h0 : ∀ t, ∫ y, f t y ∂P = 0) (hfF : ∀ t y, |f t y| ≤ F y) (hFi : Integrable F P)
    (hL : Integrable (fun y => (Ioi ρ).indicator id (F y)) P)
    (hnm : Fintype.card ι * ∫ z, (Ioi ρ).indicator id (F z) ∂P ≤ 4 * b) {g : T → β → ℝ}
    (hg : ∀ t y, g t y = {y | F y ≤ ρ}.indicator (f t) y -
      ∫ z, {y | F y ≤ ρ}.indicator (f t) z ∂P) :
    (∀ x : ι → β, |(⨆ t, |∑ i, f t (x i)|) - (⨆ t, |∑ i, g t (x i)|)| ≤
      ∑ i, (Ioi ρ).indicator id (F (x i)) + 4 * b) ∧
    ∫ y : ι → β, ⨆ t, |∑ i, g t (y i)| ∂Measure.pi (fun _ => P) ≤
      (∫ y : ι → β, ⨆ t, |∑ i, f t (y i)| ∂Measure.pi fun _ => P) + 8 * b := by
  have hdiff (t : T) (y : β) : |f t y - g t y| ≤
      (Ioi ρ).indicator id (F y) + ∫ z, (Ioi ρ).indicator id (F z) ∂P := by
    rw [hg]
    exact abs_sub_indicator_sub_integral_le hfm hFm h0 hfF hFi hL t y
  refine ⟨fun x => ?_, ?_⟩
  · refine (abs_iSup_abs_sum_sub_le hdiff x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_right hnm _
  · have hgm (t : T) : Measurable (g t) := by
      simpa only [funext (hg t)] using ((hfm t).indicator
        (measurableSet_le hFm measurable_const)).sub_const _
    refine (integral_iSup_abs_sum_le_add hfm hgm hfF hFi (hL.add (integrable_const _))
      hdiff).trans (add_le_add_right ?_ _)
    simp only [Pi.add_apply]
    rw [integral_add hL (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith only [hnm]

/-- **A tail bound for the supremum of an unbounded empirical process** (Boucheron, Lugosi and
Massart, Exercise 15.10, after Adamczak, with explicit constants). Let `x i` be independent with the
same law `P`, let `f t` be centered functions with `|f t| ≤ F` and `E exp (F / b) ≤ 2`, and let
`v` be a bound for the variances `n E (f t) ^ 2`. Let `n ≤ exp (ρ / (2 b))`. Then, for
`S = ⨆ t, |∑ i, f t (x i)|`, for `θ > 0`, `q ∈ [0, 1]`, `t ≥ 0` and every `s`, the probability of
`S ≥ (1 + θ) E S + t + s + (12 + 8 θ) b` is at most
`max (exp (-q t ^ 2 / (2 v))) (exp (-(1 - q) t / (4 ρ (1 / 3 + 2 / θ)))) + exp (2 - s / (2 b))`. -/
theorem measureReal_one_add_mul_integral_add_le_iSup_abs_sum_le (hfm : ∀ t, Measurable (f t))
    (hFm : Measurable F) (h0 : ∀ t, ∫ y, f t y ∂P = 0) (hfF : ∀ t y, |f t y| ≤ F y) (hb : 0 < b)
    (hi : Integrable (fun y => exp (F y / b)) P) (h2 : ∫ y, exp (F y / b) ∂P ≤ 2) (hρ0 : 0 < ρ)
    (hρ : Fintype.card ι * exp (-(ρ / (2 * b))) ≤ 1) {v : ℝ≥0}
    (hv : ∀ t, Fintype.card ι * ∫ y, f t y ^ 2 ∂P ≤ v) {θ q t : ℝ} (hθ : 0 < θ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (ht : 0 ≤ t) (s : ℝ) :
    (Measure.pi fun _ : ι => P).real {x | (1 + θ) * (∫ y : ι → β, ⨆ t, |∑ i, f t (y i)|
        ∂Measure.pi fun _ => P) + (t + s + (12 + 8 * θ) * b) ≤ ⨆ t, |∑ i, f t (x i)|} ≤
      max (exp (-(q * t ^ 2 / (2 * v))))
        (exp (-((1 - q) * t / (2 * (2 * ρ * (1 / 3 + 2 / θ)))))) + exp (2 - s / (2 * b)) := by
  have hF0 (y : β) : 0 ≤ F y := (abs_nonneg _).trans (hfF (Classical.arbitrary T) y)
  have hF2 := (integrable_sq_and_integral_sq_le hb hF0 hi h2).1
  have hFi : Integrable F P :=
    ((memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 hF2).integrable one_le_two
  obtain ⟨hL, hLm⟩ := integrable_indicator_Ioi_and_integral_le hb hρ0.le hFm hi h2
  have hnm : Fintype.card ι * ∫ z, (Ioi ρ).indicator id (F z) ∂P ≤ 4 * b := by
    refine (mul_le_mul_of_nonneg_left hLm (Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ 4 * b)]
  obtain ⟨g, hg⟩ : ∃ g : T → β → ℝ, ∀ t y, g t y = {y | F y ≤ ρ}.indicator (f t) y -
      ∫ z, {y | F y ≤ ρ}.indicator (f t) z ∂P := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hSZ, hmean⟩ := truncation_close hfm hFm h0 hfF hFi hL hnm hg
  have hZ := measureReal_truncation_le (ι := ι) hfm hFm hfF hF2 hρ0 hv hθ hq0 hq1 ht hg
  have hU := measureReal_le_sum_indicator_Ioi_le (μ := fun _ : ι => P) (F := fun _ : ι => F) hb
    (fun _ => hFm) (fun _ => hi) (fun _ => h2) hρ s
  refine le_trans (measureReal_mono fun x hx => ?_) ((measureReal_union_le _ _).trans
    (add_le_add hZ hU))
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc
  rw [mem_ofPred_eq] at hx
  have h1 := (abs_le.1 (hSZ x)).2
  have h3 := mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 1 + θ)
  linarith only [hc.1, hc.2, h1, h3, hx]

/-! ### The form of the inequality in the book -/

private lemma one_add_half_le {δ η : ℝ} (hδ : 0 < δ) (hη1 : η ≤ 1 / 10)
    (hηδ : η * (10 * (1 + δ)) = δ) : 1 + δ / 2 ≤ (1 - η) * (1 - 2 * η) ^ 2 * (1 + δ) := by
  have h2 : 1 - 5 * η ≤ (1 - η) * (1 - 2 * η) ^ 2 := by
    have h3 : 0 ≤ 4 * η ^ 2 * (2 - η) :=
      mul_nonneg (by positivity) (by linarith only [hη1])
    linarith only [h3]
  linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 + δ), hηδ]

private lemma inv_le_of_variance_le {δ κ b v w : ℝ} {n : ℕ} (hδ : 0 < δ) (hb : 0 < b) (hv : 0 < v)
    (hvn : v ≤ 4 * n * b ^ 2) (hn0 : (0 : ℝ) < n) (hκ1 : 1 ≤ κ) (hκδ : 320 * (1 + δ) ≤ κ * δ)
    (hw2 : κ / 2 ≤ w) : (n : ℝ)⁻¹ ≤ δ / 2 * ((b * w) ^ 2 / (2 * (1 + δ) * v)) := by
  have hκ0 : 0 < κ := one_pos.trans_le hκ1
  have hw0 : 0 < w := (half_pos hκ0).trans_le hw2
  have h1 : 16 * (1 + δ) ≤ δ * w ^ 2 := by
    have h2 := mul_le_mul hw2 hw2 (by positivity) hw0.le
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    have h4 := mul_le_mul_of_nonneg_left hκ1 (by positivity : 0 ≤ κ * δ)
    linarith only [h3, h4, hκδ, hδ]
  have h5 : 4 * (1 + δ) * v ≤ n * (δ * (b * w) ^ 2) := by
    calc 4 * (1 + δ) * v ≤ 4 * (1 + δ) * (4 * n * b ^ 2) :=
          mul_le_mul_of_nonneg_left hvn (by positivity)
      _ = n * b ^ 2 * (16 * (1 + δ)) := by ring
      _ ≤ n * b ^ 2 * (δ * w ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = n * (δ * (b * w) ^ 2) := by ring
  calc (n : ℝ)⁻¹ ≤ δ * (b * w) ^ 2 / (4 * (1 + δ) * v) := by
        rwa [inv_eq_one_div, div_le_div_iff₀ hn0 (by positivity), one_mul, mul_comm _ (n : ℝ)]
    _ = _ := by field

/-- The numerical inequalities for the free parameters. -/
private lemma tail_parameters {ε δ κ b t v η l : ℝ} {n : ℕ} (hε : 0 < ε) (hδ : 0 < δ) (hb : 0 < b)
    (hv : 0 < v) (hvn : v ≤ 4 * n * b ^ 2) (hn : 0 < n) (hl2 : 1 / 2 ≤ l)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (hηδ : η * (10 * (1 + δ)) = δ) (hκ1 : 1 ≤ κ)
    (hκδ : 320 * (1 + δ) ≤ κ * δ) (hκη : 32 * (1 + ε + 1 / ε) ≤ κ * η) (ht : κ * b * l ≤ t) :
    (12 + 8 * ε) * b ≤ η * t ∧
    (1 + δ / 2) * (t ^ 2 / (2 * (1 + δ) * v)) ≤ (1 - η) * ((1 - 2 * η) * t) ^ 2 / (2 * v) ∧
    t / (κ * b * l) ≤ (1 - (1 - η)) * ((1 - 2 * η) * t) / (2 * (2 * (2 * b * l) *
      (1 / 3 + 2 / ε))) ∧
    (n : ℝ)⁻¹ ≤ δ / 2 * (t ^ 2 / (2 * (1 + δ) * v)) ∧
    3 + l + t / (κ * b * l) ≤ η * t / (2 * b) := by
  have hκ0 : 0 < κ := one_pos.trans_le hκ1
  have hl0 : 0 < l := one_half_pos.trans_le hl2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨w, rfl⟩ : ∃ w, t = b * w := ⟨t / b, by field⟩
  have hw : κ * l ≤ w := le_of_mul_le_mul_left (by linarith only [ht]) hb
  have hw2 : κ / 2 ≤ w := by linarith only [hw, mul_le_mul_of_nonneg_left hl2 hκ0.le]
  have hw0 : 0 < w := (half_pos hκ0).trans_le hw2
  have hε' : 0 < 1 / ε := by positivity
  have hηw : 16 * (1 + ε + 1 / ε) ≤ η * w := by
    linarith only [hκη, mul_le_mul_of_nonneg_left hw2 hη0.le]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hηw hb.le
    have h1 := mul_pos hb hε'
    have h2 := mul_pos hb hε
    linarith only [h, h1, h2, hb]
  · have h1 := one_add_half_le hδ hη1 hηδ
    calc (1 + δ / 2) * ((b * w) ^ 2 / (2 * (1 + δ) * v))
        ≤ (1 - η) * (1 - 2 * η) ^ 2 * (1 + δ) * ((b * w) ^ 2 / (2 * (1 + δ) * v)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 - η) * ((1 - 2 * η) * (b * w)) ^ 2 / (2 * v) := by field
  · have h1 : 8 * (1 / 3 + 2 / ε) ≤ κ * (η * (1 - 2 * η)) := by
      have h2 : 4 / 5 ≤ 1 - 2 * η := by linarith only [hη1]
      have h3 := mul_le_mul hκη h2 (by norm_num) (by positivity)
      have h4 : 2 / ε = 2 * (1 / ε) := by ring
      rw [h4]
      linarith only [h3, hε', hε]
    calc b * w / (κ * b * l) = w / (κ * l) := by field
      _ ≤ η * (1 - 2 * η) * w / (8 * l * (1 / 3 + 2 / ε)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ w * l)]
      _ = _ := by field
  · exact inv_le_of_variance_le hδ hb hv hvn hn0 hκ1 hκδ hw2
  · have h1 : w / κ ≤ η * w / 32 := by
      rw [div_le_iff₀ hκ0]
      have h2 : 32 ≤ κ * η := by linarith only [hκη, hε, hε']
      linarith only [mul_le_mul_of_nonneg_right h2 hw0.le]
    have h3 : l ≤ w / κ := (le_div_iff₀' hκ0).2 hw
    have h4 : b * w / (κ * b * l) ≤ 2 * (w / κ) := by
      calc b * w / (κ * b * l) = w / κ / l := by field
        _ ≤ 2 * (w / κ) := by
          rw [div_le_iff₀ hl0]
          linarith only [mul_le_mul_of_nonneg_left hl2 (div_pos hw0 hκ0).le]
    have h5 : η * (b * w) / (2 * b) = η * w / 2 := by field
    rw [h5]
    linarith only [h1, h3, h4, hl2, hηw, mul_pos hη0 hw0]

/-- The sum of the exponential terms is at most the maximum in the book. -/
private lemma max_exp_add_exp_le {x y a d c : ℝ} {n : ℕ} (hn : 0 < n) {γ : ℝ}
    (ha : (1 + γ) * x ≤ a) (hy : d ≤ y) (hx : (n : ℝ)⁻¹ ≤ γ * x)
    (hc : 3 + log n + d ≤ c) :
    max (exp (-a)) (exp (-y)) + exp (2 - c) ≤ max (exp (-x)) (3 * exp (-d)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hC : 2 * n * exp (2 - c) ≤ exp (-d) := by
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
    calc 2 * n * exp (2 - c) ≤ exp 1 * exp (log n) * exp (2 - c) := by
          rw [exp_log hn']; gcongr
      _ = exp (1 + log n + (2 - c)) := by rw [exp_add, exp_add]
      _ ≤ exp (-d) := exp_le_exp.2 (by linarith only [hc])
  have hC1 : exp (2 - c) ≤ exp (-d) :=
    (le_mul_of_one_le_left (exp_pos _).le (by linarith only [hn1])).trans hC
  have hY : exp (-y) ≤ exp (-d) := exp_le_exp.2 (neg_le_neg hy)
  have hA : exp (-a) ≤ exp (-x) * exp (-(γ * x)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith only [ha])
  rcases le_total (exp (-a)) (exp (-y)) with h | h
  · rw [max_eq_right h]
    exact le_max_of_le_right (by linarith only [hY, hC1, exp_pos (-d)])
  rw [max_eq_left h]
  rcases le_total (exp (-d)) (exp (-x)) with h' | h'
  · refine le_max_of_le_left ?_
    have h2 : exp (-(γ * x)) ≤ 1 - (2 * n : ℝ)⁻¹ := by
      have h3 : exp (-(γ * x)) ≤ (1 + (n : ℝ)⁻¹)⁻¹ := by
        rw [exp_neg]
        exact inv_anti₀ (by positivity) ((add_comm _ _).trans_le
          ((add_le_add_left hx 1).trans (add_one_le_exp _)))
      refine h3.trans ?_
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      field_simp
      linarith only [hn1]
    have h4 : exp (2 - c) ≤ exp (-x) * (2 * n : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hC.trans h'
    have h5 := mul_le_mul_of_nonneg_left h2 (exp_pos (-x)).le
    linarith only [hA, h4, h5]
  · refine le_max_of_le_right ?_
    have h6 : exp (-x) * exp (-(γ * x)) ≤ exp (-x) := mul_le_of_le_one_right (exp_pos _).le
      (exp_le_one_iff.2 (neg_nonpos.2 (le_trans (by positivity) hx)))
    linarith only [hA, h6, h', hC1, exp_pos (-d)]

omit [Countable T] in
/-- The variances are at most `4 n b ^ 2`, because of the exponential moment of the envelope. -/
private lemma exists_variance_bound (hfF : ∀ t y, |f t y| ≤ F y) (hb : 0 < b)
    (hi : Integrable (fun y => exp (F y / b)) P) (h2 : ∫ y, exp (F y / b) ∂P ≤ 2) {n : ℕ}
    (hn0 : (0 : ℝ) < n) {v : ℝ≥0} (hv : ∀ t, n * ∫ y, f t y ^ 2 ∂P ≤ v) (hv0 : 0 < v) :
    ∃ v' : ℝ≥0, (∀ t, n * ∫ y, f t y ^ 2 ∂P ≤ v') ∧ 0 < v' ∧ v' ≤ v ∧
      (v' : ℝ) ≤ 4 * n * b ^ 2 := by
  have hF0 (y : β) : 0 ≤ F y := (abs_nonneg _).trans (hfF (Classical.arbitrary T) y)
  obtain ⟨hF2, h3⟩ := integrable_sq_and_integral_sq_le hb hF0 hi h2
  have hvb (t : T) : n * ∫ y, f t y ^ 2 ∂P ≤ 4 * n * b ^ 2 := by
    have h1 : ∫ y, f t y ^ 2 ∂P ≤ ∫ y, F y ^ 2 ∂P :=
      integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _) hF2 (.of_forall fun y => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hfF t y) 2)
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h3) hn0.le]
  have h1 : 0 < 4 * n * b ^ 2 := by positivity
  refine ⟨min v (4 * n * b ^ 2).toNNReal, fun t => ?_, lt_min hv0 (toNNReal_pos.2 h1),
    min_le_left _ _, ?_⟩
  · rw [NNReal.coe_min, coe_toNNReal _ h1.le]
    exact le_min (hv t) (hvb t)
  · rw [NNReal.coe_min, coe_toNNReal _ h1.le]
    exact min_le_right _ _


/-- The choice of the free parameter. -/
private lemma exists_parameter {ε δ κ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hκ : 320 * (1 + 1 / δ) * (1 + ε + 1 / ε) ≤ κ) :
    ∃ η, 0 < η ∧ η ≤ 1 / 10 ∧ η * (10 * (1 + δ)) = δ ∧ 1 ≤ κ ∧ 320 * (1 + δ) ≤ κ * δ ∧
      32 * (1 + ε + 1 / ε) ≤ κ * η := by
  have he : 1 ≤ 1 + ε + 1 / ε := by
    have : 0 < 1 / ε := by positivity
    linarith only [this, hε]
  have ha : 1 ≤ 1 + 1 / δ := le_add_of_nonneg_right (by positivity)
  have hκa : 320 * (1 + 1 / δ) ≤ κ :=
    (le_mul_of_one_le_right (by positivity) he).trans hκ
  refine ⟨δ / (10 * (1 + δ)), by positivity, ?_, by field, by linarith only [hκa, ha],
    (mul_le_mul_of_nonneg_right hκa hδ.le).trans_eq' (by field), ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only
  · exact (mul_le_mul_of_nonneg_right hκ (by positivity)).trans_eq' (by field)

/-- **Adamczak's tail inequality for unbounded empirical processes** (Boucheron, Lugosi and
Massart, Exercise 15.10). Let `x i` be `n ≥ 2` independent variables with the same law `P`, let
`f t` be centered functions with `|f t| ≤ F` and `E exp (F / b) ≤ 2`, and let `v` be a bound for the
variances `n E (f t) ^ 2`. Let `S = ⨆ t, |∑ i, f t (x i)|`. For `ε, δ > 0` and
`κ ≥ 320 (1 + 1 / δ) (1 + ε + 1 / ε)`, the probability of `S ≥ (1 + ε) E S + t` is at most
`max (exp (-t ^ 2 / (2 (1 + δ) v))) (3 exp (-t / (κ b log n)))` for all `t > 0`. -/
theorem measureReal_one_add_mul_integral_add_le_iSup_abs_sum_le_max (hfm : ∀ t, Measurable (f t))
    (hFm : Measurable F) (h0 : ∀ t, ∫ y, f t y ∂P = 0) (hfF : ∀ t y, |f t y| ≤ F y) (hb : 0 < b)
    (hi : Integrable (fun y => exp (F y / b)) P) (h2 : ∫ y, exp (F y / b) ∂P ≤ 2)
    (hn : 2 ≤ Fintype.card ι) {v : ℝ≥0} (hv : ∀ t, Fintype.card ι * ∫ y, f t y ^ 2 ∂P ≤ v)
    {ε δ κ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hκ : 320 * (1 + 1 / δ) * (1 + ε + 1 / ε) ≤ κ) {t : ℝ}
    (ht : 0 < t) :
    (Measure.pi fun _ : ι => P).real {x | (1 + ε) * (∫ y : ι → β, ⨆ t, |∑ i, f t (y i)|
        ∂Measure.pi fun _ => P) + t ≤ ⨆ t, |∑ i, f t (x i)|} ≤
      max (exp (-(t ^ 2 / (2 * (1 + δ) * v))))
        (3 * exp (-(t / (κ * b * log (Fintype.card ι))))) := by
  obtain ⟨n, hn'⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  rw [hn'] at hn hv ⊢
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (two_pos.trans_le hn)
  have hl2 : 1 / 2 ≤ log n := by
    have h1 := log_le_log two_pos (Nat.ofNat_le_cast.2 hn : (2 : ℝ) ≤ n)
    linarith only [h1, Real.log_two_gt_d9]
  have hl0 : 0 < log n := one_half_pos.trans_le hl2
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  rcases lt_or_ge t (κ * b * log n) with ht' | ht'
  · refine measureReal_le_one.trans (le_max_of_le_right ?_)
    have h1 : t / (κ * b * log n) ≤ 1 := (div_le_one (by positivity)).2 ht'.le
    have h2 := exp_le_exp.2 (neg_le_neg h1)
    linarith only [h2, Real.exp_neg_one_gt_d9]
  rcases eq_zero_or_pos v with rfl | hv0
  · exact measureReal_le_one.trans (le_max_of_le_left (by simp))
  obtain ⟨v', hv', hv'0, hv'v, hv'b⟩ := exists_variance_bound hfF hb hi h2 hn0 hv hv0
  obtain ⟨η, hη0, hη1, hηδ, hκ1, hκδ, hκη⟩ := exists_parameter hε hδ hκ
  obtain ⟨e1, e2, e3, e4, e5⟩ := tail_parameters (n := n) hε hδ hb (NNReal.coe_pos.2 hv'0) hv'b
    (two_pos.trans_le hn) hl2 hη0 hη1 hηδ hκ1 hκδ hκη ht'
  have hmain := measureReal_one_add_mul_integral_add_le_iSup_abs_sum_le (ι := ι) hfm hFm h0 hfF hb
    hi h2 (ρ := 2 * b * log n) (by positivity) (by
      rw [hn', mul_div_cancel_left₀ _ (by positivity), exp_neg, exp_log hn0]
      exact (mul_inv_cancel₀ hn0.ne').le) (v := v') (by rwa [hn']) hε (q := 1 - η)
    (by linarith only [hη1]) (by linarith only [hη0]) (t := (1 - 2 * η) * t)
    (mul_nonneg (by linarith only [hη1]) ht.le) (η * t)
  refine (measureReal_mono fun x hx => ?_).trans (hmain.trans ((max_exp_add_exp_le (γ := δ / 2)
    (two_pos.trans_le hn) e2 e3 e4 e5).trans (max_le_max_right _ (exp_le_exp.2 (neg_le_neg ?_)))))
  · rw [mem_ofPred_eq] at hx ⊢
    linarith only [hx, e1]
  · exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hv'v) (by positivity))

end Supremum

end ProbabilityTheory
