/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.EntropyMethodInequalities
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyExpMaximumPi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExpMaximum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.BennettVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.Probability.Moments.Convex

/-!
# Exponential moments of the maximum of finitely many sums of bounded variables

Let `Z = max_s ∑ i, X s i (x i)` for independent variables `x i`, which need not have the same law,
and finitely many indices `s`, with centered functions `|X s i| ≤ 1`. This file bounds the
exponential moments of `Z - E Z` and of `E Z - Z` with the entropy method, in terms of `E Z` and the
largest variance of the sums.

The upper bound follows from an inequality for the entropy of `exp (t Z)` and an integrating factor.
For the lower bound, `t X s i` is replaced by `t X s i + log E exp (-t X s i)`. The exponential of
the negative of the new function has mean `1`. The derivative in `t` of the new maximum is then a
sum of entropies of single variables, up to the maximum itself.

## Main results

* `ProbabilityTheory.cgf_max_sum_le`: the bound for the upper exponential moments.
* `ProbabilityTheory.cgf_max_sum_neg_le`: the bound for the lower exponential moments.

Both are extended to countable families in `BoundedProcessTails.lean`.

## References

* T. Klein and E. Rio, *Concentration around the mean for maxima of empirical processes*, Ann.
  Probab. 33 (2005), 1060–1077.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 12.9 and 12.10.
-/

public section

open Filter MeasureTheory Real Set Topology

namespace ProbabilityTheory

section Single

variable {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsProbabilityMeasure μ] {X : β → ℝ}
  {t : ℝ}

private lemma integrable_exp_mul_of_forall_abs_le (hXm : Measurable X) {C : ℝ} (hX : ∀ y, |X y| ≤ C)
    (t : ℝ) : Integrable (fun y ↦ exp (t * X y)) μ :=
  integrable_exp_mul_of_mem_Icc hXm.aemeasurable (.of_forall fun y ↦ abs_le.1 (hX y))

private lemma hasDerivAt_cgf_of_abs_le (hXm : Measurable X) {C : ℝ} (hX : ∀ y, |X y| ≤ C)
    (t : ℝ) : HasDerivAt (cgf X μ) (deriv (cgf X μ) t) t :=
  (analyticAt_cgf (by simp [integrableExpSet_eq_univ_of_ae_abs_le hXm.aemeasurable
    (.of_forall hX)])).differentiableAt.hasDerivAt

private lemma cgf_neg_mem_Icc (hXm : Measurable X) (hX : ∀ y, |X y| ≤ 1)
    (hmean : ∫ y, X y ∂μ = 0) (t : ℝ) : cgf X μ (-t) ∈ Icc 0 (t ^ 2 / 2) := by
  have hi : Integrable X μ := .of_bound hXm.aestronglyMeasurable 1 (.of_forall hX)
  have hexp := integrable_exp_mul_of_forall_abs_le (μ := μ) hXm hX (-t)
  constructor
  · refine log_nonneg ?_
    have h := integral_mono ((hi.const_mul (-t)).add (integrable_const 1)) hexp fun y ↦
      add_one_le_exp _
    simp only [Pi.add_apply] at h
    rw [integral_add (hi.const_mul (-t)) (integrable_const 1), integral_const_mul, hmean] at h
    simpa [mgf] using h
  · refine (log_le_iff_le_exp (mgf_pos hexp)).2 ?_
    refine ((hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hXm.aemeasurable
      (.of_forall fun y ↦ abs_le.1 (hX y)) hmean).mgf_le (-t)).trans_eq ?_
    norm_num

private lemma cgf_neg_le (hXm : Measurable X) (hX : ∀ y, |X y| ≤ 1) (hmean : ∫ y, X y ∂μ = 0)
    (ht : 0 ≤ t) : cgf X μ (-t) ≤ (∫ y, X y ^ 2 ∂μ) * (exp t - t - 1) := by
  have h := mgf_le_one_add_mul_of_le (μ := μ) (Y := fun y ↦ -X y) (b := 1) (t := t)
    (.of_bound hXm.neg.aestronglyMeasurable 1 (.of_forall fun y ↦ by simpa using hX y))
    (by rw [integral_neg, hmean, neg_zero]) one_ne_zero ht
    (.of_forall fun y ↦ by linarith [abs_le.1 (hX y)])
  have h2 : Var[fun y ↦ -X y; μ] = ∫ y, X y ^ 2 ∂μ := by
    rw [variance_of_integral_eq_zero (X := fun y ↦ -X y) hXm.neg.aemeasurable
      (by rw [integral_neg, hmean, neg_zero])]
    simp
  have h3 : mgf (fun y ↦ -X y) μ t = mgf X μ (-t) := mgf_neg
  rw [h2, h3] at h
  have h4 := log_le_sub_one_of_pos
    (mgf_pos (integrable_exp_mul_of_forall_abs_le (μ := μ) hXm hX (-t)))
  simp only [one_pow, div_one, one_mul] at h
  exact h4.trans (by linarith)

private lemma one_add_sub_one_mul_exp_le {x : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) :
    1 + (-t * x - 1) * exp (-t * x) ≤ x ^ 2 * (1 + (t - 1) * exp t) := by
  have hd (a s : ℝ) : HasDerivAt (fun s ↦ 1 + (a * s - 1) * exp (a * s)) (a ^ 2 * s * exp (a * s))
      s := by
    have h1 := (hasDerivAt_id s).const_mul a
    refine (((h1.sub_const 1).mul h1.exp).const_add 1).congr_deriv ?_
    simp only [id]
    ring
  have hd' (s : ℝ) : HasDerivAt (fun s ↦ x ^ 2 * (1 + (1 * s - 1) * exp (1 * s)) -
      (1 + (-x * s - 1) * exp (-x * s)))
      (x ^ 2 * (1 ^ 2 * s * exp (1 * s)) - (-x) ^ 2 * s * exp (-x * s)) s :=
    ((hd 1 s).const_mul _).sub (hd (-x) s)
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ ↦ (hd' s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd' s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  · have h := hm self_mem_Ici ht ht
    simp only [mul_zero, exp_zero, one_mul] at h
    rw [show -t * x = -x * t by ring]
    linarith
  · have hs0 : 0 ≤ s := interior_subset hs
    rw [(hd' s).deriv]
    have h1 : exp (-x * s) ≤ exp (1 * s) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [abs_le.1 hx]) hs0)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg x) hs0)
    linarith

/-- The cumulant generating function in an exponent is a normalizing factor. -/
private lemma exp_neg_add_cgf (hXm : Measurable X) (hX : ∀ y, |X y| ≤ 1) (t : ℝ) (y : β) :
    exp (-(t * X y + cgf X μ (-t))) = (mgf X μ (-t))⁻¹ * exp (-t * X y) := by
  have hpos := mgf_pos (integrable_exp_mul_of_forall_abs_le (μ := μ) hXm hX (-t))
  rw [neg_add, exp_add, exp_neg (cgf X μ (-t)), cgf]
  rw [exp_log hpos, neg_mul, mul_comm]

/-- The function `t X + log E e ^ (-t X)`, normalized for the exponential of its negative. -/
private lemma integral_exp_neg_add_cgf (hXm : Measurable X) (hX : ∀ y, |X y| ≤ 1) (t : ℝ) :
    ∫ y, exp (-(t * X y + cgf X μ (-t))) ∂μ = 1 := by
  have hpos := mgf_pos (integrable_exp_mul_of_forall_abs_le (μ := μ) hXm hX (-t))
  simp only [exp_neg_add_cgf hXm hX, integral_const_mul]
  exact inv_mul_cancel₀ hpos.ne'

private lemma entropy_exp_neg_add_cgf (hXm : Measurable X) (hX : ∀ y, |X y| ≤ 1) (t : ℝ) :
    μ.entropy (fun y ↦ exp (-(t * X y + cgf X μ (-t)))) =
      t * -deriv (cgf X μ) (-t) - cgf X μ (-t) := by
  have hexp := integrable_exp_mul_of_forall_abs_le (μ := μ) hXm hX (-t)
  have hpos := mgf_pos hexp
  have hiX : Integrable (fun y ↦ X y * exp (-t * X y)) μ := hexp.bdd_mul
    hXm.aestronglyMeasurable (.of_forall hX)
  have h1 := Measure.entropy_const_mul μ (mgf X μ (-t))⁻¹ (fun y ↦ exp (-t * X y)) hexp
    ((hiX.const_mul (-t)).congr (.of_forall fun y ↦ by simp only [log_exp]; ring))
  simp only [exp_neg_add_cgf hXm hX]
  rw [h1, Measure.entropy_def, deriv_cgf (by simp [integrableExpSet_eq_univ_of_ae_abs_le
    hXm.aemeasurable (.of_forall hX)])]
  have h2 : ∫ y, exp (-t * X y) * log (exp (-t * X y)) ∂μ =
      -t * ∫ y, X y * exp (-t * X y) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [log_exp]; ring)
  have h3 : ∫ y, exp (-t * X y) ∂μ = mgf X μ (-t) := rfl
  have h4 : cgf X μ (-t) = log (mgf X μ (-t)) := rfl
  rw [h2, h3, h4]
  generalize mgf X μ (-t) = m at hpos
  field_simp

private lemma entropy_exp_neg_add_cgf_le (hXm : Measurable X) (hX : ∀ y, |X y| ≤ 1)
    (hmean : ∫ y, X y ∂μ = 0) (ht : 0 ≤ t) :
    μ.entropy (fun y ↦ exp (-(t * X y + cgf X μ (-t)))) ≤
      (∫ y, X y ^ 2 ∂μ) * (1 + (t - 1) * exp t) := by
  have hexp := integrable_exp_mul_of_forall_abs_le (μ := μ) hXm hX (-t)
  have hsq : Integrable (fun y ↦ X y ^ 2) μ :=
    .of_bound (hXm.pow_const 2).aestronglyMeasurable 1 (.of_forall fun y ↦ by
      rw [norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hX y))
  have hlog : Integrable (fun y ↦ exp (-t * X y) * log (exp (-t * X y))) μ :=
    ((hexp.bdd_mul hXm.aestronglyMeasurable (.of_forall hX)).const_mul (-t)).congr
      (.of_forall fun y ↦ by simp only [log_exp]; ring)
  have hc := (cgf_neg_mem_Icc (μ := μ) hXm hX hmean t).1
  have hent := Measure.entropy_nonneg μ (.of_forall fun y ↦ exp_nonneg (-t * X y)) hexp hlog
  have h1 : μ.entropy (fun y ↦ exp (-(t * X y + cgf X μ (-t)))) =
      exp (-cgf X μ (-t)) * μ.entropy fun y ↦ exp (-t * X y) := by
    rw [← Measure.entropy_const_mul μ _ _ hexp hlog]
    congr 1
    ext y
    rw [← exp_add]
    congr 1
    ring
  rw [h1]
  refine (mul_le_of_le_one_left hent (exp_le_one_iff.2 (neg_nonpos.2 hc))).trans ?_
  refine (Measure.entropy_le_integral_mul_log_sub μ (mgf_pos hexp).le hexp hlog one_pos).trans ?_
  rw [← integral_mul_const]
  refine integral_mono ?_ (hsq.mul_const _) fun y ↦ ?_
  · simp only [log_one, sub_zero]
    exact hlog.sub (hexp.sub (integrable_const 1))
  · have := one_add_sub_one_mul_exp_le (hX y) ht
    simp only [log_exp, log_one]
    linarith

/-- The differential inequality for the lower exponential moments follows from a bound for the
entropy of `exp (-G)`, if the derivative `k` of `-G` satisfies `t k = -G - R`. -/
private lemma mul_div_integral_exp_neg_le_of_entropy_le {G R k : β → ℝ} {A B a φ : ℝ}
    (hGm : Measurable G) (hGb : ∀ x, |G x| ≤ A) (hRm : Measurable R) (hR0 : ∀ x, R x ∈ Icc 0 B)
    (hk : ∀ x, t * k x = -G x - R x) (ha : 1 ≤ a)
    (hent : (1 - φ) * μ.entropy (fun x ↦ exp (-G x)) ≤
      a * ∫ x, exp (-G x) * R x ∂μ + φ * ∫ x, exp (-G x) * G x ∂μ) :
    t * ((∫ x, exp (-G x) * k x ∂μ) / ∫ x, exp (-G x) ∂μ) ≤
      (1 - φ) * log (∫ x, exp (-G x) ∂μ) + (a - 1) * B := by
  have hf : Integrable (fun x ↦ exp (-G x)) μ := by
    simpa using integrable_exp_mul_of_forall_abs_le (μ := μ) hGm hGb (-1)
  have hfG : Integrable (fun x ↦ exp (-G x) * -G x) μ :=
    (hf.bdd_mul hGm.neg.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Pi.neg_apply, norm_neg]; exact hGb x)).congr (.of_forall fun x ↦ mul_comm _ _)
  have hfR : Integrable (fun x ↦ exp (-G x) * R x) μ :=
    (hf.bdd_mul hRm.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [norm_of_nonneg (hR0 x).1]; exact (hR0 x).2)).congr (.of_forall fun x ↦ mul_comm _ _)
  have h1 : t * ∫ x, exp (-G x) * k x ∂μ = ∫ x, exp (-G x) * -G x ∂μ -
      ∫ x, exp (-G x) * R x ∂μ := by
    rw [← integral_const_mul, ← integral_sub hfG hfR]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [mul_left_comm t, hk, mul_sub]
  have h2 : ∫ x, exp (-G x) * R x ∂μ ≤ (∫ x, exp (-G x) ∂μ) * B := by
    rw [← integral_mul_const]
    exact integral_mono hfR (hf.mul_const _) fun x ↦
      mul_le_mul_of_nonneg_left (hR0 x).2 (exp_nonneg _)
  have h3 : ∫ x, exp (-G x) * G x ∂μ = -∫ x, exp (-G x) * -G x ∂μ := by
    rw [← integral_neg]
    simp
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ha)
  have h5 : μ.entropy (fun x ↦ exp (-G x)) = ∫ x, exp (-G x) * -G x ∂μ -
      (∫ x, exp (-G x) ∂μ) * log (∫ x, exp (-G x) ∂μ) := by
    simp only [Measure.entropy_def, log_exp]
  rw [h5, h3] at hent
  rw [← mul_div_assoc, h1, div_le_iff₀ (integral_exp_pos hf)]
  linarith

end Single

section Finite

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)]
  {S : Type*} [Fintype S] [Nonempty S] {X : S → ∀ i, β i → ℝ} {V t : ℝ}

omit [∀ i, MeasurableSpace (β i)] in
private lemma abs_max_sum_le (hX : ∀ s i y, |X s i y| ≤ 1) (x : ∀ i, β i) :
    |Function.max fun s ↦ ∑ i, X s i (x i)| ≤ Fintype.card ι := by
  rw [← argmax_spec fun s ↦ ∑ i, X s i (x i)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hX _ i _).trans_eq (by simp))

private lemma measurable_max_sum (hXm : ∀ s i, Measurable (X s i)) :
    Measurable fun x : ∀ i, β i ↦ Function.max fun s ↦ ∑ i, X s i (x i) :=
  measurable_max.comp (Measurable.of_eval fun s ↦ by fun_prop)

/-- The exponential moments of the maximum are finite. -/
theorem integrable_exp_mul_max_sum (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, |X s i y| ≤ 1) (t : ℝ) :
    Integrable (fun x ↦ exp (t * Function.max fun s ↦ ∑ i, X s i (x i))) (Measure.pi P) :=
  integrable_exp_mul_of_forall_abs_le (measurable_max_sum hXm) (abs_max_sum_le hX) t

/-- **The upper exponential moments of the maximum of finitely many sums of independent bounded
variables.** Let `Z = max_s ∑ i, X s i (x i)` for centered functions with `|X s i| ≤ 1`, and let `V`
be a bound for the variances of the sums. With `q = exp ((exp (2 t) - 1) / 2)`, for `t > 0`,
`log E exp (t Z) ≤ t ((E Z + V / 2) q - V / 2)`. -/
theorem cgf_max_sum_le (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i y, |X s i y| ≤ 1)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V)
    (ht : 0 < t) :
    cgf (fun x ↦ Function.max fun s ↦ ∑ i, X s i (x i)) (Measure.pi P) t ≤
      t * ((∫ x, (Function.max fun s ↦ ∑ i, X s i (x i)) ∂Measure.pi P + V / 2) *
        exp ((exp (2 * t) - 1) / 2) - V / 2) := by
  let _ : MeasurableSpace S := ⊤
  set Z : (∀ i, β i) → ℝ := fun x ↦ Function.max fun s ↦ ∑ i, X s i (x i) with hZ
  have hZm : Measurable Z := measurable_max_sum hXm
  have hZb : ∀ x, |Z x| ≤ Fintype.card ι := abs_max_sum_le hX
  have hd (t : ℝ) := hasDerivAt_cgf_of_abs_le (μ := Measure.pi P) hZm hZb t
  refine le_mul_exp_exp_of_mul_deriv_sub_le (fun t _ ↦ hd t) (fun t ht ↦ ?_) ?_ ht
  · have hexp := integrable_exp_mul_of_forall_abs_le (μ := Measure.pi P) hZm hZb t
    have hpos := mgf_pos hexp
    have hent := mul_entropy_exp_sum_le_of_isMax (P := P) (τ := fun x ↦ argmax fun s ↦
      ∑ i, X s i (x i)) hXm hX hmean ht.le (measurable_argmax.comp (Measurable.of_eval fun s ↦ by
        fun_prop)) fun x s ↦ isMaxOn_univ_iff.1 (isMaxOn_argmax fun s ↦ ∑ i, X s i (x i)) s
    have hτ (x : ∀ i, β i) : ∑ i, X (argmax fun s ↦ ∑ i, X s i (x i)) i (x i) = Z x :=
      argmax_spec fun s ↦ ∑ i, X s i (x i)
    simp only [hτ] at hent
    have h1 : ∫ x, exp (t * Z x) * ∑ i, ∫ y, X (argmax fun s ↦ ∑ i, X s i (x i)) i y ^ 2 ∂P i
        ∂Measure.pi P ≤ mgf Z (Measure.pi P) t * V := by
      rw [mgf, ← integral_mul_const]
      exact integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (exp_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _)) (hexp.mul_const _)
        (.of_forall fun x ↦ mul_le_mul_of_nonneg_left (hV _) (exp_nonneg _))
    have h2 : ∫ x, exp (t * Z x) * Z x ∂Measure.pi P =
        mgf Z (Measure.pi P) t * deriv (cgf Z (Measure.pi P)) t := by
      rw [deriv_cgf (by simp [integrableExpSet_eq_univ_of_ae_abs_le hZm.aemeasurable
        (.of_forall hZb)]), mul_div_cancel₀ _ hpos.ne']
      simp only [mul_comm]
    have h3 : (Measure.pi P).entropy (fun x ↦ exp (t * Z x)) = mgf Z (Measure.pi P) t *
        (t * deriv (cgf Z (Measure.pi P)) t - cgf Z (Measure.pi P) t) := by
      have h4 : ∫ x, exp (t * Z x) * (t * Z x) ∂Measure.pi P =
          t * ∫ x, exp (t * Z x) * Z x ∂Measure.pi P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by simp only; ring)
      simp only [Measure.entropy_def, log_exp]
      rw [h4, h2, cgf, mgf]
      ring
    rw [h3, h2] at hent
    have h5 := hent.trans (add_le_add_left (mul_le_mul_of_nonneg_left h1 (by positivity)) _)
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  · have h := (hasDerivAt_iff_tendsto_slope.1 (hd 0)).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun z hz ↦ mem_compl_singleton_iff.2 (ne_of_gt hz))
    rw [deriv_cgf_zero (by simp [integrableExpSet_eq_univ_of_ae_abs_le hZm.aemeasurable
      (.of_forall hZb)])] at h
    simpa [slope_fun_def_field] using h

private lemma mul_exp_le_one (ht : t ∈ Ioc (0 : ℝ) (2 / 5)) :
    (t + t ^ 2 / 2) * exp (t + t ^ 2 / 2) ≤ 1 := by
  have h0 := ht.1
  have h1 : t + t ^ 2 / 2 ≤ 12 / 25 := by nlinarith [ht.2]
  have h2 : exp (t + t ^ 2 / 2) ≤ 2 :=
    (exp_le_exp.2 (by linarith [log_two_gt_d9])).trans_eq (exp_log two_pos)
  nlinarith [exp_nonneg (t + t ^ 2 / 2)]

/-- The differential inequality for the lower exponential moments. -/
private lemma mul_div_integral_exp_neg_max_le [MeasurableSpace S] [MeasurableSingletonClass S]
    (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) (ht : t ∈ Ioc (0 : ℝ) (2 / 5)) :
    t * ((∫ x, exp (-Function.max fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t))) *
        -∑ i, (X (argmax fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t))) i (x i) +
          -deriv (cgf (X (argmax fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t))) i)
            (P i)) (-t)) ∂Measure.pi P) /
      ∫ x, exp (-Function.max fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t)))
        ∂Measure.pi P) ≤
      (1 - (t + t ^ 2 / 2) * exp (t + t ^ 2 / 2)) * log (∫ x, exp (-Function.max fun s ↦
        ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t))) ∂Measure.pi P) +
        (exp (t + t ^ 2 / 2) - 1) * (V * (1 + (t - 1) * exp t)) := by
  have ht0 := ht.1.le
  set W : S → ∀ i, β i → ℝ := fun s i y ↦ t * X s i y + cgf (X s i) (P i) (-t) with hW
  set τ : (∀ i, β i) → S := fun x ↦ argmax fun s ↦ ∑ i, W s i (x i) with hτ
  set G : (∀ i, β i) → ℝ := fun x ↦ Function.max fun s ↦ ∑ i, W s i (x i) with hG
  have hτG (x : ∀ i, β i) : ∑ i, W (τ x) i (x i) = G x := argmax_spec fun s ↦ ∑ i, W s i (x i)
  have hc (s : S) (i : ι) := cgf_neg_mem_Icc (μ := P i) (hXm s i) (hX s i) (hmean s i) t
  have hWb (s : S) (i : ι) (y : β i) : |W s i y| ≤ t + t ^ 2 / 2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_of_le_one_right ht0 (hX s i y)
    · rw [abs_of_nonneg (hc s i).1]
      exact (hc s i).2
  have hWm (s : S) (i : ι) : Measurable (W s i) := ((hXm s i).const_mul t).add_const _
  have hτm : Measurable τ := measurable_argmax.comp (Measurable.of_eval fun s ↦ by fun_prop)
  have hent := mul_entropy_exp_neg_sum_le_of_isMax (P := P) (τ := τ) hWm hWb
    (fun s i y ↦ (le_abs_self _).trans (hWb s i y)) (by positivity) (mul_exp_le_one ht)
    (fun s i ↦ integral_exp_neg_add_cgf (hXm s i) (hX s i) t) hτm
    fun x s ↦ isMaxOn_univ_iff.1 (isMaxOn_argmax fun s ↦ ∑ i, W s i (x i)) s
  simp only [hτG] at hent
  -- the sum of the entropies
  set c : ℝ := 1 + (t - 1) * exp t with hcdef
  set R : (∀ i, β i) → ℝ := fun x ↦ ∑ i, (P i).entropy fun y ↦ exp (-W (τ x) i y) with hR
  have hent0 (s : S) (i : ι) : (P i).entropy (fun y ↦ exp (-W s i y)) ∈
      Icc 0 ((∫ y, X s i y ^ 2 ∂P i) * c) :=
    ⟨(entropy_exp_neg_mem_Icc (hWm s i) (hWb s i)
      (integral_exp_neg_add_cgf (hXm s i) (hX s i) t)).1,
      entropy_exp_neg_add_cgf_le (hXm s i) (hX s i) (hmean s i) ht0⟩
  have hc0 : 0 ≤ c := by
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_nonneg t)
    rw [← exp_add, neg_add_cancel, exp_zero] at h1
    linarith
  have hR0 (x : ∀ i, β i) : R x ∈ Icc 0 (V * c) := by
    refine ⟨Finset.sum_nonneg fun i _ ↦ (hent0 _ i).1, (Finset.sum_le_sum fun i _ ↦
      (hent0 _ i).2).trans ?_⟩
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hV _) hc0
  have hRm : Measurable R := (measurable_of_countable fun s ↦
    ∑ i, (P i).entropy fun y ↦ exp (-W s i y)).comp hτm
  have hGm : Measurable G := measurable_max.comp (Measurable.of_eval fun s ↦ by fun_prop)
  have hGb (x : ∀ i, β i) : |G x| ≤ Fintype.card ι * (t + t ^ 2 / 2) := by
    rw [← hτG]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hWb _ i _).trans_eq (by simp [mul_add]))
  refine mul_div_integral_exp_neg_le_of_entropy_le hGm hGb hRm hR0 (fun x ↦ ?_)
    (one_le_exp (by positivity)) hent
  change t * -∑ i, (X (τ x) i (x i) + -deriv (cgf (X (τ x) i) (P i)) (-t)) = -G x - R x
  rw [← hτG]
  simp only [hR, hW, entropy_exp_neg_add_cgf (hXm _ _) (hX _ _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma mul_max_sum_le (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i y, |X s i y| ≤ 1)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (t : ℝ) (x : ∀ i, β i) :
    t * (Function.max fun s ↦ ∑ i, X s i (x i)) ≤
      Function.max fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t)) := by
  rw [← argmax_spec fun s ↦ ∑ i, X s i (x i), Finset.mul_sum]
  set s := argmax fun s ↦ ∑ i, X s i (x i)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ le_add_of_nonneg_right
    (a := t * X s i (x i)) (cgf_neg_mem_Icc (hXm s i) (hX s i) (hmean s i) t).1
  exact h.trans <| Function.le_max (fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t))) _

private lemma integrable_exp_neg_max_add_cgf (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (ht : 0 ≤ t) :
    Integrable (fun x ↦ exp (-Function.max fun s ↦
      ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t)))) (Measure.pi P) := by
  refine .of_bound (Measurable.aestronglyMeasurable ?_) (exp (t * Fintype.card ι))
    (.of_forall fun x ↦ ?_)
  · exact (measurable_max.comp (Measurable.of_eval fun s ↦ by fun_prop)).neg.exp
  · rw [norm_of_nonneg (exp_nonneg _)]
    have h1 := mul_max_sum_le hXm hX hmean t x
    have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_max_sum_le hX x)) ht
    exact exp_le_exp.2 (by linarith)

/-- The behavior of the lower exponential moments for small `t`. -/
private lemma eventually_log_integral_exp_neg_max_le (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] 0, log (∫ x, exp (-Function.max fun s ↦
      ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t))) ∂Measure.pi P) ≤
        t * (-∫ x, (Function.max fun s ↦ ∑ i, X s i (x i)) ∂Measure.pi P + δ) := by
  set Z : (∀ i, β i) → ℝ := fun x ↦ Function.max fun s ↦ ∑ i, X s i (x i) with hZ
  have hZm : Measurable Z := measurable_max_sum hXm
  have hZb : ∀ x, |Z x| ≤ Fintype.card ι := abs_max_sum_le hX
  have hd := hasDerivAt_cgf_of_abs_le (μ := Measure.pi P) hZm.neg
    (fun x ↦ (abs_neg _).trans_le (hZb x)) 0
  have h := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono 0 (s := Ioi 0) fun z hz ↦ mem_compl_singleton_iff.2 (ne_of_gt hz))
  rw [deriv_cgf_zero (by simp [integrableExpSet_eq_univ_of_ae_abs_le hZm.neg.aemeasurable
    (.of_forall fun x ↦ (abs_neg _).trans_le (hZb x))])] at h
  have h1 : Tendsto (fun t ↦ cgf (-Z) (Measure.pi P) t / t) (𝓝[>] 0)
      (𝓝 (-∫ x, Z x ∂Measure.pi P)) := by
    simpa [slope_fun_def_field, integral_neg] using h
  filter_upwards [h1.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)), self_mem_nhdsWithin]
    with t ht ht0
  have ht0' : 0 < t := ht0
  rw [div_lt_iff₀' ht0'] at ht
  refine le_trans ?_ ht.le
  have hexp := integrable_exp_mul_of_forall_abs_le (μ := Measure.pi P) hZm.neg
    (fun x ↦ (abs_neg _).trans_le (hZb x)) t
  refine log_le_log (integral_exp_pos ?_) (integral_mono ?_ hexp fun x ↦ exp_le_exp.2 ?_)
  · exact integrable_exp_neg_max_add_cgf hXm hX hmean ht0'.le
  · exact integrable_exp_neg_max_add_cgf hXm hX hmean ht0'.le
  · rw [Pi.neg_apply, mul_neg]
    exact neg_le_neg (mul_max_sum_le hXm hX hmean t x)

/-- The bound for the lower exponential moments at small `t`, for a finite index set. It is a bound
for the integral of `exp (-max_s ∑ i, (t X s i + log E exp (-t X s i)))`. -/
private theorem log_integral_exp_neg_max_le (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V)
    (hE : 0 ≤ ∫ x, (Function.max fun s ↦ ∑ i, X s i (x i)) ∂Measure.pi P)
    (ht : t ∈ Ioc (0 : ℝ) (2 / 5)) :
    log (∫ x, exp (-Function.max fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t)))
      ∂Measure.pi P) ≤
      -t * ∫ x, (Function.max fun s ↦ ∑ i, X s i (x i)) ∂Measure.pi P +
        (V + 2 * ∫ x, (Function.max fun s ↦ ∑ i, X s i (x i)) ∂Measure.pi P) / 9 *
          (exp (3 * t) - 3 * t - 1) - V * (exp t - t - 1) := by
  let _ : MeasurableSpace S := ⊤
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _).trans
    (hV (Classical.arbitrary S))
  set g : S → ℝ → (∀ i, β i) → ℝ := fun s t x ↦
    ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t)) with hg
  set g' : S → ℝ → (∀ i, β i) → ℝ := fun s t x ↦
    ∑ i, (X s i (x i) + -deriv (cgf (X s i) (P i)) (-t)) with hg'
  have hgm (s : S) (t : ℝ) : Measurable (g s t) := by simp only [hg]; fun_prop
  have hgm' (s : S) (t : ℝ) : Measurable (g' s t) := by simp only [hg']; fun_prop
  have hg0 (s : S) (x : ∀ i, β i) : g s 0 x = 0 := by simp [hg]
  have hd (s : S) (t : ℝ) (x : ∀ i, β i) : HasDerivAt (fun t ↦ g s t x) (g' s t x) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 := (hasDerivAt_cgf_of_abs_le (μ := P i) (hXm s i) (hX s i) (-t)).comp t
      (hasDerivAt_neg t)
    exact (((hasDerivAt_id t).mul_const (X s i (x i))).add h1).congr_deriv (by ring)
  have hC (s : S) (t : ℝ) (x : ∀ i, β i) : |g' s t x| ≤ (Fintype.card ι * 2 : NNReal) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ))
      fun i _ ↦ (abs_add_le _ _).trans ?_).trans_eq (by simp))
    have h1 := abs_deriv_cgf_le_of_abs_le (μ := P i) (hXm s i).aemeasurable
      (.of_forall (hX s i)) (-t)
    rw [abs_neg]
    linarith [hX s i (x i)]
  refine le_exp_three_mul_of_forall_exists_hasDerivAt hE hV0
    (lipschitzWith_log_integral_exp_neg_sup (ν := Measure.pi P) hgm hg0 hd
      hC).continuous.continuousOn
    (fun t ht ↦ ?_) (fun δ hδ ↦ ?_) ht
  · obtain ⟨H, hH, hle, hHd⟩ := exists_hasDerivAt_log_integral_exp_neg_sup (ν := Measure.pi P)
      hgm hgm' hg0 hd hC t
    exact ⟨H, _, hH, fun z _ ↦ hle z, hHd, mul_div_integral_exp_neg_max_le hXm hX hmean hV
      ⟨ht.1, ht.2.le⟩⟩
  · exact eventually_log_integral_exp_neg_max_le hXm hX hmean hδ

/-- The mean of the maximum of sums of centered functions is nonnegative. -/
theorem integral_max_sum_nonneg (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) :
    0 ≤ ∫ x, (Function.max fun s ↦ ∑ i, X s i (x i)) ∂Measure.pi P := by
  have hi (s : S) (i : ι) : Integrable (X s i) (P i) :=
    .of_bound (hXm s i).aestronglyMeasurable 1 (.of_forall (hX s i))
  have h1 (i : ι) := integrable_comp_eval (μ := P) (i := i) (hi (Classical.arbitrary S) i)
  have h2 := integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ h1 i)
    (.of_bound (measurable_max_sum hXm).aestronglyMeasurable _
      (.of_forall (abs_max_sum_le hX))) fun x ↦
      Function.le_max (fun s ↦ ∑ i, X s i (x i)) (Classical.arbitrary S)
  rw [integral_finsetSum _ fun i _ ↦ h1 i] at h2
  refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm.trans_le h2
  rw [integral_comp_eval (hXm _ i).aestronglyMeasurable, hmean]

/-- **The lower exponential moments of the maximum of finitely many sums of independent bounded
variables.** With the notation of `cgf_max_sum_le`, for `t > 0`,
`log E exp (-t (Z - E Z)) ≤ (V + 2 E Z) / 9 (exp (3 t) - 3 t - 1)`. -/
theorem cgf_max_sum_neg_le (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i y, |X s i y| ≤ 1)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V)
    (ht : 0 < t) :
    cgf (fun x ↦ Function.max fun s ↦ ∑ i, X s i (x i)) (Measure.pi P) (-t) +
        t * ∫ x, (Function.max fun s ↦ ∑ i, X s i (x i)) ∂Measure.pi P ≤
      (V + 2 * ∫ x, (Function.max fun s ↦ ∑ i, X s i (x i)) ∂Measure.pi P) / 9 *
        (exp (3 * t) - 3 * t - 1) := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _).trans
    (hV (Classical.arbitrary S))
  set Z : (∀ i, β i) → ℝ := fun x ↦ Function.max fun s ↦ ∑ i, X s i (x i) with hZ
  have hZm : Measurable Z := measurable_max_sum hXm
  have hZb : ∀ x, |Z x| ≤ Fintype.card ι := abs_max_sum_le hX
  have hexp (t : ℝ) := integrable_exp_mul_of_forall_abs_le (μ := Measure.pi P) hZm hZb t
  have hsum (s : S) (t : ℝ) (ht : 0 ≤ t) : ∑ i, cgf (X s i) (P i) (-t) ≤ V * (exp t - t - 1) := by
    refine (Finset.sum_le_sum fun i _ ↦ cgf_neg_le (hXm s i) (hX s i) (hmean s i) ht).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hV s) (by linarith [add_one_le_exp t])
  have hle (s : S) (x : ∀ i, β i) : ∑ i, X s i (x i) ≤ Z x :=
    Function.le_max (fun s ↦ ∑ i, X s i (x i)) s
  have hE : 0 ≤ ∫ x, Z x ∂Measure.pi P := integral_max_sum_nonneg hXm hX hmean
  refine ConvexOn.le_exp_three_mul_remainder (K := fun t ↦ cgf Z (Measure.pi P) (-t) +
    t * ∫ x, Z x ∂Measure.pi P) hE hV0 ?_ (fun t ht ↦ ?_) (fun t ht ↦ ?_) ht
  · have h1 := (TauCeti.convexOn_cgf (X := Z) (μ := Measure.pi P)).comp_linearMap (-LinearMap.id)
    have h2 : integrableExpSet Z (Measure.pi P) = univ := eq_univ_of_forall hexp
    rw [h2, preimage_univ] at h1
    exact h1.add ((LinearMap.mulRight ℝ (∫ x, Z x ∂Measure.pi P)).convexOn convex_univ)
  · have h1 := log_integral_exp_neg_max_le hXm hX hmean hV hE ht
    have h2 := log_integral_exp_le_log_integral_exp_add (μ := Measure.pi P)
      (f := fun x ↦ -t * Z x) (hexp (-t)) (integrable_exp_neg_max_add_cgf hXm hX hmean ht.1.le)
      (M := V * (exp t - t - 1)) (.of_forall fun x ↦ ?_)
    · simp only [cgf, mgf]
      linarith
    · rw [← argmax_spec fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t)),
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have h3 := mul_le_mul_of_nonneg_left (hle (argmax fun s ↦
        ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t))) x) ht.1.le
      linarith [hsum (argmax fun s ↦ ∑ i, (t * X s i (x i) + cgf (X s i) (P i) (-t))) t ht.1.le]
  · have s := Classical.arbitrary S
    have h1 : mgf (fun x : ∀ i, β i ↦ ∑ i, X s i (x i)) (Measure.pi P) (-t) =
        ∏ i, mgf (X s i) (P i) (-t) := by
      simp only [mgf, Finset.mul_sum, exp_sum]
      exact integral_fintype_prod_eq_prod fun i y ↦ exp (-t * X s i y)
    have hpos (i : ι) := mgf_pos
      (integrable_exp_mul_of_forall_abs_le (μ := P i) (hXm s i) (hX s i) (-t))
    have h2 : cgf Z (Measure.pi P) (-t) ≤ ∑ i, cgf (X s i) (P i) (-t) := by
      simp only [cgf]
      rw [← log_prod fun i _ ↦ (hpos i).ne', ← h1]
      refine log_le_log (mgf_pos (hexp (-t))) (integral_mono (hexp (-t))
        (integrable_exp_mul_of_forall_abs_le (Finset.measurable_fun_sum _ fun i _ ↦
          (hXm s i).comp (measurable_pi_apply i)) (C := Fintype.card ι) (fun x ↦
            (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
              hX s i _).trans_eq (by simp))) (-t)) fun x ↦ exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left (hle s x) ht
      linarith
    linarith [hsum s t ht]

end Finite

end ProbabilityTheory
