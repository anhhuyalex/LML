/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Concentration.BoundedProcessExponentialMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.CountableSupremum
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaQuantile
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaVariance
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Poisson.Chernoff

/-!
# The inequalities of Klein and Rio for the supremum of a bounded process

Let `Z = ⨆ s, ∑ i, X s i (x i)` for independent variables `x i`, which need not have the same law,
and a countable set of indices `s`. Let the functions `X s i` be centered with `|X s i| ≤ b`, let
`V` be a bound for the variances of the sums, and `v = V + 2 b E Z`. The variance of `Z` is at most
`v`, and both tails of `Z` have exponential bounds in terms of `v`. The bound for the lower tail is
the one of Bennett's inequality for variables bounded by `3 b` with the variance `v`.

Bousquet's inequality (`Bousquet.lean`) has a better constant for the upper tail, but for summands
with different laws it needs a bound for the largest variance of a single summand.

## Main results

* `ProbabilityTheory.mgf_iSup_sum_sub_integral_le_exp_exp`,
  `ProbabilityTheory.mgf_neg_iSup_sum_sub_integral_le`: the exponential moments for `b = 1`.
* `ProbabilityTheory.hasSubgammaMGF_integral_sub_iSup_sum`: the lower tail is sub-gamma.
* `ProbabilityTheory.variance_iSup_sum_le_add_two_mul_integral`: the variance.
* `ProbabilityTheory.measureReal_integral_add_le_iSup_sum_le`,
  `ProbabilityTheory.measureReal_iSup_sum_le_integral_sub_le`: the tails.

## References

* T. Klein and E. Rio, *Concentration around the mean for maxima of empirical processes*, Ann.
  Probab. 33 (2005), 1060–1077.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 12.9 and 12.10.
-/

public section

open Filter MeasureTheory Real Set TauCeti Topology
open scoped NNReal

namespace ProbabilityTheory

section Single

variable {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsProbabilityMeasure μ] {X : β → ℝ}

/-- A tail bound from a bound for the exponential moments with an iterated exponential. -/
private lemma measureReal_ge_le_exp_neg_mul_log_of_mgf_le {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hi : ∀ t, 0 ≤ t → Integrable (fun y ↦ exp (t * X y)) μ)
    (h : ∀ t, 0 ≤ t → mgf X μ t ≤ exp (v * t / 2 * (exp ((exp (2 * t) - 1) / 2) - 1))) :
    μ.real {y | u ≤ X y} ≤ exp (-(u / 4 * log (1 + 2 * log (1 + u / v)))) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp
  have huv : 0 ≤ u / v := div_nonneg hu hv.le
  have ha : 0 ≤ log (1 + u / v) := log_nonneg (by linarith)
  have ht0 : 0 ≤ log (1 + 2 * log (1 + u / v)) / 2 := div_nonneg (log_nonneg (by linarith))
    two_pos.le
  have hexp : exp ((exp (2 * (log (1 + 2 * log (1 + u / v)) / 2)) - 1) / 2) - 1 = u / v := by
    rw [mul_div_cancel₀ _ two_ne_zero, exp_log (by linarith), add_sub_cancel_left]
    rw [mul_div_cancel_left₀ _ two_ne_zero, exp_log (by linarith), add_sub_cancel_left]
  have h1 := h _ ht0
  rw [hexp] at h1
  refine ((measure_ge_le_exp_mul_mgf u ht0 (hi _ ht0)).trans
    (mul_le_mul_of_nonneg_left h1 (exp_nonneg _))).trans_eq ?_
  rw [← exp_add]
  congr 1
  field_simp
  ring

end Single

section Countable

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)]
  {T : Type*} [Countable T] [Nonempty T] {X : T → ∀ i, β i → ℝ} {V t : ℝ}

/-- A bound for the centered supremum which is increasing in the mean of the supremum holds for
countable families with almost sure bounds, if it holds for finite families with sure bounds. -/
private theorem mgf_iSup_sum_le_of_fin {Φ : ℝ → ℝ} (hΦ : Monotone Φ) {r : ℝ}
    (hfin : ∀ (k : ℕ) (Y : Fin (k + 1) → ∀ i, β i → ℝ), (∀ s i, Measurable (Y s i)) →
      (∀ s i y, |Y s i y| ≤ 1) → (∀ s i, ∫ y, Y s i y ∂P i = 0) →
      (∀ s, ∑ i, ∫ y, Y s i y ^ 2 ∂P i ≤ V) →
      mgf (fun x ↦ (⨆ s, ∑ i, Y s i (x i)) - ∫ x, ⨆ s, ∑ i, Y s i (x i) ∂Measure.pi P)
        (Measure.pi P) r ≤ Φ (∫ x, ⨆ s, ∑ i, Y s i (x i) ∂Measure.pi P))
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) :
    mgf (fun x ↦ (⨆ s, ∑ i, X s i (x i)) - ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)
      (Measure.pi P) r ≤ Φ (∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P) := by
  obtain ⟨e, he⟩ := exists_surjective_nat T
  set Y : T → ∀ i, β i → ℝ := fun s i ↦ {y | |X s i y| ≤ 1}.indicator (X s i) with hY
  have hYm (s : T) (i : ι) : Measurable (Y s i) :=
    (hXm s i).indicator
      (measurableSet_le (continuous_abs.measurable.comp (hXm s i)) measurable_const)
  have hYb (s : T) (i : ι) (y : β i) : |Y s i y| ≤ 1 := by
    simp only [hY, indicator_apply, mem_ofPred_eq]
    split_ifs with h
    · exact h
    · simp
  have hYX (s : T) (i : ι) : Y s i =ᵐ[P i] X s i :=
    (hX s i).mono fun y hy ↦ indicator_of_mem (s := {y | |X s i y| ≤ 1}) hy _
  have hae : ∀ᵐ x ∂Measure.pi P, ⨆ s, ∑ i, Y s i (x i) = ⨆ s, ∑ i, X s i (x i) := by
    filter_upwards [ae_all_iff.2 fun s ↦ Measure.ae_pi_of_ae fun i ↦ hYX s i] with x hx
    simp only [hx]
  have hF (s : T) : Measurable fun x : ∀ i, β i ↦ ∑ i, Y s i (x i) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (hYm s i).comp (measurable_pi_apply i)
  have hFb (s : T) (x : ∀ i, β i) : |∑ i, Y s i (x i)| ≤ Fintype.card ι :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hYb s i _).trans_eq
      (by simp))
  have hZ (x : ∀ i, β i) : ⨆ n, ∑ i, Y (e n) i (x i) = ⨆ s, ∑ i, Y s i (x i) :=
    he.iSup_comp fun s ↦ ∑ i, Y s i (x i)
  have hlim := tendsto_mgf_iSup_fin_succ_sub_integral (μ := Measure.pi P) (t := r)
    (fun n ↦ (hF (e n)).aemeasurable) (.of_bound (hF (e 0)).aestronglyMeasurable _
      (.of_forall (hFb (e 0)))) (.of_forall fun x n ↦ (le_abs_self _).trans (hFb (e n) x))
    fun _ ↦ integrable_exp_mul_of_mem_Icc (hF (e 0)).aemeasurable
      (.of_forall fun x ↦ abs_le.1 (hFb (e 0) x))
  simp only [hZ] at hlim
  have hcongr : (fun x ↦ (⨆ s, ∑ i, Y s i (x i)) - ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)
      =ᵐ[Measure.pi P] fun x ↦ (⨆ s, ∑ i, X s i (x i)) -
        ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P := hae.mono fun x hx ↦ by simp only [hx]
  rw [integral_congr_ae hae, mgf_congr hcongr] at hlim
  refine le_of_tendsto' hlim fun k ↦ (hfin k (fun j ↦ Y (e j)) (fun s i ↦ hYm _ i)
    (fun s i ↦ hYb _ i) (fun s i ↦ (integral_congr_ae (hYX _ i)).trans (hmean _ i))
      fun s ↦ ?_).trans
      (hΦ ?_)
  · refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (hV (e s))
    exact integral_congr_ae ((hYX (e s) i).mono fun y hy ↦ congrArg (· ^ 2) hy)
  · rw [← integral_congr_ae hae]
    refine integral_mono (integrable_iSup_of_abs_le (fun j ↦ (hF _).aemeasurable)
      (integrable_const _) (.of_forall fun x j ↦ hFb _ x)) (integrable_iSup_of_abs_le
        (fun s ↦ (hF s).aemeasurable) (integrable_const _) (.of_forall fun x s ↦ hFb s x))
      fun x ↦ ciSup_le fun j ↦ le_ciSup (f := fun s ↦ ∑ i, Y s i (x i))
        ⟨_, forall_mem_range.2 fun s ↦ (le_abs_self _).trans (hFb s x)⟩ _

/-- **The inequality of Klein and Rio for the upper tail**, in exponential form: let
`Z = ⨆ s, ∑ i, X s i (x i)` for independent `x i` and centered functions with `|X s i| ≤ 1`, and let
`V` be a bound for the variances of the sums. With `v = V + 2 E Z`, for `t ≥ 0`,
`E exp (t (Z - E Z)) ≤ exp (v t / 2 (exp ((exp (2 t) - 1) / 2) - 1))`. -/
theorem mgf_iSup_sum_sub_integral_le_exp_exp (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) (ht : 0 ≤ t) :
    mgf (fun x ↦ (⨆ s, ∑ i, X s i (x i)) - ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)
        (Measure.pi P) t ≤
      exp ((V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P) * t / 2 *
        (exp ((exp (2 * t) - 1) / 2) - 1)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hq : 0 ≤ exp ((exp (2 * t) - 1) / 2) - 1 :=
    sub_nonneg.2 (one_le_exp (by linarith [one_le_exp (by positivity : 0 ≤ 2 * t)]))
  refine mgf_iSup_sum_le_of_fin (V := V)
    (Φ := fun E ↦ exp ((V + 2 * E) * t / 2 * (exp ((exp (2 * t) - 1) / 2) - 1)))
    (fun a b hab ↦ by beta_reduce; gcongr) (fun k Y hYm hYb hY0 hYV ↦ ?_) hXm hX hmean hV
  have h := cgf_max_sum_le hYm hYb hY0 hYV ht
  simp only [Function.max, Finset.sup'_univ_eq_ciSup] at h
  have hexp := integrable_exp_mul_max_sum (P := P) hYm hYb t
  simp only [Function.max, Finset.sup'_univ_eq_ciSup] at hexp
  simp only [sub_eq_add_neg _ (∫ x, _ ∂_), mgf_add_const]
  rw [← exp_cgf hexp, ← exp_add]
  refine exp_le_exp.2 ?_
  linarith

/-- **The inequality of Klein and Rio for the lower tail**, in exponential form: with the notation
of `mgf_iSup_sum_sub_integral_le_exp_exp`, for `t ≥ 0`,
`E exp (-t (Z - E Z)) ≤ exp (v / 9 (exp (3 t) - 3 t - 1))`. -/
theorem mgf_neg_iSup_sum_sub_integral_le (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) (ht : 0 ≤ t) :
    mgf (fun x ↦ (⨆ s, ∑ i, X s i (x i)) - ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)
        (Measure.pi P) (-t) ≤
      exp ((V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P) / 9 *
        (exp (3 * t) - 3 * t - 1)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hq : 0 ≤ exp (3 * t) - 3 * t - 1 := by linarith [add_one_le_exp (3 * t)]
  refine mgf_iSup_sum_le_of_fin (V := V)
    (Φ := fun E ↦ exp ((V + 2 * E) / 9 * (exp (3 * t) - 3 * t - 1)))
    (fun a b hab ↦ by beta_reduce; gcongr) (fun k Y hYm hYb hY0 hYV ↦ ?_) hXm hX hmean hV
  have h := cgf_max_sum_neg_le hYm hYb hY0 hYV ht
  simp only [Function.max, Finset.sup'_univ_eq_ciSup] at h
  have hexp := integrable_exp_mul_max_sum (P := P) hYm hYb (-t)
  simp only [Function.max, Finset.sup'_univ_eq_ciSup] at hexp
  simp only [sub_eq_add_neg _ (∫ x, _ ∂_), mgf_add_const]
  rw [← exp_cgf hexp, ← exp_add]
  refine exp_le_exp.2 ?_
  linarith

/-- The mean of a supremum of sums of centered bounded functions is nonnegative. -/
private lemma integral_iSup_sum_nonneg (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) :
    Integrable (fun x ↦ ⨆ s, ∑ i, X s i (x i)) (Measure.pi P) ∧
      (∀ᵐ x ∂Measure.pi P, |⨆ s, ∑ i, X s i (x i)| ≤ Fintype.card ι) ∧
      0 ≤ ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P := by
  have hF (s : T) : Measurable fun x : ∀ i, β i ↦ ∑ i, X s i (x i) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (hXm s i).comp (measurable_pi_apply i)
  have hae : ∀ᵐ x ∂Measure.pi P, ∀ s, |∑ i, X s i (x i)| ≤ Fintype.card ι := by
    filter_upwards [ae_all_iff.2 fun s ↦ Measure.ae_pi_of_ae fun i ↦ hX s i] with x hx s
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hx s i).trans_eq
      (by simp))
  have hi := integrable_iSup_of_abs_le (fun s ↦ (hF s).aemeasurable) (integrable_const _) hae
  refine ⟨hi, hae.mono fun x hx ↦ ?_, ?_⟩
  · have hbdd : BddAbove (range fun s ↦ ∑ i, X s i (x i)) :=
      ⟨_, forall_mem_range.2 fun s ↦ (le_abs_self _).trans (hx s)⟩
    have s := Classical.arbitrary T
    exact abs_le.2 ⟨(abs_le.1 (hx s)).1.trans (le_ciSup hbdd s),
      ciSup_le fun s ↦ (le_abs_self _).trans (hx s)⟩
  · have s := Classical.arbitrary T
    have h1 (i : ι) := integrable_comp_eval (μ := P) (i := i)
      (Integrable.of_bound (hXm s i).aestronglyMeasurable 1 (hX s i))
    have h2 := integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ h1 i) hi
      (hae.mono fun x hx ↦ le_ciSup (f := fun s ↦ ∑ i, X s i (x i))
        ⟨_, forall_mem_range.2 fun s ↦ (le_abs_self _).trans (hx s)⟩ s)
    rw [integral_finsetSum _ fun i _ ↦ h1 i] at h2
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm.trans_le h2
    rw [integral_comp_eval (hXm _ i).aestronglyMeasurable, hmean]

private lemma integrable_exp_mul_iSup_sum_sub (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (t : ℝ) :
    Integrable (fun x ↦ exp (t * ((⨆ s, ∑ i, X s i (x i)) -
      ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P))) (Measure.pi P) := by
  obtain ⟨h1, h2, -⟩ := integral_iSup_sum_nonneg hXm hX hmean
  have h3 : Integrable (fun x ↦ exp (t * ⨆ s, ∑ i, X s i (x i))) (Measure.pi P) := by
    change t ∈ integrableExpSet _ _
    rw [integrableExpSet_eq_univ_of_ae_abs_le h1.aemeasurable h2]
    exact mem_univ t
  simpa only [mul_sub, exp_sub] using h3.div_const _

/-- The case `b = 1` of `hasSubgammaMGF_integral_sub_iSup_sum`. -/
private theorem hasSubgammaMGF_integral_sub_iSup_sum_of_le_one (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) :
    HasSubgammaMGF (fun x ↦ ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P - ⨆ s, ∑ i, X s i (x i))
      (V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P).toNNReal 1 (Measure.pi P) := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _).trans
    (hV (Classical.arbitrary T))
  have hE := (integral_iSup_sum_nonneg hXm hX hmean).2.2
  have hneg (t : ℝ) (x : ∀ i, β i) : t * (∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P -
      ⨆ s, ∑ i, X s i (x i)) = -t * ((⨆ s, ∑ i, X s i (x i)) -
        ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P) := by ring
  refine ⟨fun t _ _ ↦ ?_, fun t ht ht1 ↦ ?_⟩
  · simpa only [hneg] using integrable_exp_mul_iSup_sum_sub hXm hX hmean (-t)
  · rw [NNReal.coe_one, one_mul] at ht1
    simp only [mgf, hneg]
    refine (mgf_neg_iSup_sum_sub_integral_le hXm hX hmean hV ht).trans (exp_le_exp.2 ?_)
    rw [coe_toNNReal _ (by positivity), NNReal.coe_one, one_mul]
    have h1 := exp_le_one_add_add_sq_div_of_le (x := 3 * t) le_rfl (by linarith)
    have h2 : (3 * t) ^ 2 / (2 * (1 - 3 * t / 3)) = 9 * (t ^ 2 / (2 * (1 - t))) := by
      rw [mul_div_cancel_left₀ _ three_ne_zero]
      ring
    have h3 := mul_le_mul_of_nonneg_left (by linarith : exp (3 * t) - 3 * t - 1 ≤
      9 * (t ^ 2 / (2 * (1 - t)))) (by positivity :
        0 ≤ (V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P) / 9)
    refine h3.trans_eq ?_
    ring

/-- The case `b = 1` of `variance_iSup_sum_le_add_two_mul_integral`. -/
private theorem variance_iSup_sum_le_of_le_one (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) :
    Var[fun x ↦ ⨆ s, ∑ i, X s i (x i); Measure.pi P] ≤
      V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _).trans
    (hV (Classical.arbitrary T))
  obtain ⟨hi, -, hE⟩ := integral_iSup_sum_nonneg hXm hX hmean
  have h := ((hasSubgammaMGF_integral_sub_iSup_sum_of_le_one hXm hX hmean
    hV).memLp_two_and_variance_le
    ((integrable_const _).sub hi) (by rw [integral_sub (integrable_const _) hi]; simp)).2
  rwa [coe_toNNReal _ (by positivity), variance_const_sub hi.aestronglyMeasurable] at h

/-- The case `b = 1` of `measureReal_iSup_sum_le_integral_sub_le`. -/
private theorem measureReal_iSup_sum_le_integral_sub_le_of_le_one (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real {x | (⨆ s, ∑ i, X s i (x i)) ≤
        ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P - u} ≤
      exp (-((V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P) / 9 *
        bennettH (3 * u / (V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)))) := by
  set E := ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P with hE
  have hneg (t : ℝ) (x : ∀ i, β i) : t * ((E - ⨆ s, ∑ i, X s i (x i)) / 3) =
      -(t / 3) * ((⨆ s, ∑ i, X s i (x i)) - E) := by ring
  have h := TauCeti.Probability.measureReal_ge_le_exp_neg_mul_bennettH_of_mgf_le (μ := Measure.pi P)
    (X := fun x ↦ (E - ⨆ s, ∑ i, X s i (x i)) / 3) (m := (V + 2 * E) / 9) (t := u / 3)
    (by positivity) (fun t _ ↦ by
      simpa only [hneg] using integrable_exp_mul_iSup_sum_sub hXm hX hmean (-(t / 3)))
    fun t ht ↦ by
      simp only [mgf, hneg]
      refine (mgf_neg_iSup_sum_sub_integral_le hXm hX hmean hV (by positivity :
        0 ≤ t / 3)).trans_eq ?_
      rw [mul_div_cancel₀ _ three_ne_zero]
  have h1 : u / 3 / ((V + 2 * E) / 9) = 3 * u / (V + 2 * E) := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
    have : u * 9 / (3 * (V + 2 * E)) = 3 * (3 * u) / (3 * (V + 2 * E)) := by ring
    rw [this, mul_div_mul_left _ _ three_ne_zero]
  rw [h1] at h
  refine (measureReal_mono fun x hx ↦ ?_).trans h
  have hx' : (⨆ s, ∑ i, X s i (x i)) ≤ E - u := hx
  simp only [mem_ofPred_eq]
  linarith

/-- The variance factor `V + 2 E Z` is nonnegative. -/
private lemma add_two_mul_integral_iSup_nonneg (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) :
    0 ≤ V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P :=
  add_nonneg ((Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
    (hV (Classical.arbitrary T)))
    (mul_nonneg two_pos.le (integral_iSup_sum_nonneg hXm hX hmean).2.2)

/-- The case `b = 1` of `measureReal_integral_add_le_iSup_sum_le`. -/
private theorem measureReal_integral_add_le_iSup_sum_le_of_le_one (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real {x | ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P + u ≤
        ⨆ s, ∑ i, X s i (x i)} ≤
      exp (-(u / 4 * log (1 + 2 * log (1 + u / (V + 2 * ∫ x, ⨆ s, ∑ i, X s i (x i)
        ∂Measure.pi P))))) := by
  have h := measureReal_ge_le_exp_neg_mul_log_of_mgf_le
    (add_two_mul_integral_iSup_nonneg hXm hX hmean hV) hu
    (fun t _ ↦ integrable_exp_mul_iSup_sum_sub hXm hX hmean t)
    fun t ht ↦ mgf_iSup_sum_sub_integral_le_exp_exp hXm hX hmean hV ht
  simpa only [le_sub_iff_add_le'] using h

omit [∀ i, IsProbabilityMeasure (P i)] [Countable T] [Nonempty T] in
/-- Division by `b` reduces the bound `b` to the bound `1`. -/
private lemma inv_mul_bounded {b : ℝ} (hb : 0 < b) (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ b) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0)
    (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) :
    (∀ s i, Measurable fun y ↦ b⁻¹ * X s i y) ∧ (∀ s i, ∀ᵐ y ∂P i, |b⁻¹ * X s i y| ≤ 1) ∧
      (∀ s i, ∫ y, b⁻¹ * X s i y ∂P i = 0) ∧
        (∀ s, ∑ i, ∫ y, (b⁻¹ * X s i y) ^ 2 ∂P i ≤ b⁻¹ ^ 2 * V) ∧
          ∀ x : ∀ i, β i, ⨆ s, ∑ i, b⁻¹ * X s i (x i) = b⁻¹ * ⨆ s, ∑ i, X s i (x i) := by
  refine ⟨fun s i ↦ (hXm s i).const_mul _, fun s i ↦ (hX s i).mono fun y hy ↦ ?_, fun s i ↦ ?_,
    fun s ↦ ?_, fun x ↦ ?_⟩
  · rwa [abs_mul, abs_inv, abs_of_pos hb, inv_mul_le_one₀ hb]
  · rw [integral_const_mul, hmean, mul_zero]
  · simp only [mul_pow, integral_const_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hV s) (sq_nonneg _)
  · simp only [← Finset.mul_sum, Real.mul_iSup_of_nonneg (inv_nonneg.2 hb.le)]

/-- **The lower tail of the supremum of a bounded process is sub-gamma.** Let
`Z = ⨆ s, ∑ i, X s i (x i)` for independent `x i` and centered functions with `|X s i| ≤ b`, and let
`V` be a bound for the variances of the sums. The variance factor of `E Z - Z` is `V + 2 b E Z`, and
the scale parameter is `b`. -/
theorem hasSubgammaMGF_integral_sub_iSup_sum {b : ℝ≥0} (hb : 0 < b)
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ b)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) :
    HasSubgammaMGF (fun x ↦ ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P - ⨆ s, ∑ i, X s i (x i))
      (V + 2 * b * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P).toNNReal b (Measure.pi P) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_mul_bounded (b := b) hb hXm hX hmean hV
  have h := (hasSubgammaMGF_integral_sub_iSup_sum_of_le_one h1 h2 h3 h4).const_mul b
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  convert h using 1
  · ext x
    simp only [h5, integral_const_mul]
    field_simp
  · rw [← Real.toNNReal_coe (r := b ^ 2), ← Real.toNNReal_mul (by positivity)]
    congr 1
    simp only [h5, integral_const_mul]
    push_cast
    field_simp
  · rw [mul_one]

/-- **The variance of the supremum of a bounded process** is at most `V + 2 b E Z`, where `b` is a
bound for the summands and `V` is a bound for the variances of the sums. The summands need not have
the same law. -/
theorem variance_iSup_sum_le_add_two_mul_integral {b : ℝ} (hb : 0 ≤ b)
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ b)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) :
    Var[fun x ↦ ⨆ s, ∑ i, X s i (x i); Measure.pi P] ≤
      V + 2 * b * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P := by
  have hlim : Tendsto (fun c ↦ V + 2 * c * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P) (𝓝[>] b)
      (𝓝 (V + 2 * b * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P)) :=
    (Continuous.tendsto (by fun_prop) b).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun c hc ↦ ?_)
  have hc0 : 0 < c := hb.trans_lt hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_mul_bounded hc0 hXm
    (fun s i ↦ (hX s i).mono fun y hy ↦ hy.trans (le_of_lt hc)) hmean hV
  have h := variance_iSup_sum_le_of_le_one h1 h2 h3 h4
  simp only [h5, integral_const_mul, variance_const_mul] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (by positivity : 0 < c⁻¹ ^ 2)
  field_simp

/-- **The lower tail of Corollary 12.12 of the book, with `t` in place of `t / 8`**: with
probability at least `1 - exp (-t)`, `Z` is larger than `E Z - √(2 v t) - b t`, where
`v = V + 2 b E Z`. The term `t / 8` of the book is false
(`exists_exp_neg_lt_measureReal_le_neg_sqrt_sub`). -/
theorem measureReal_iSup_sum_le_integral_sub_sqrt_sub_le {b : ℝ≥0} (hb : 0 < b)
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ b)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) {v : ℝ}
    (hv : V + 2 * b * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P = v) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (⨆ s, ∑ i, X s i (x i)) ≤
        ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P - √(2 * v * t) - b * t} ≤ exp (-t) := by
  have hv0 : 0 ≤ v := (variance_nonneg _ _).trans
    ((variance_iSup_sum_le_add_two_mul_integral b.coe_nonneg hXm hX hmean hV).trans_eq hv)
  have h := (hasSubgammaMGF_integral_sub_iSup_sum hb hXm hX hmean hV).measureReal_ge_sqrt_add_le
    (.inr hb) ht
  rw [hv, Real.coe_toNNReal v hv0] at h
  refine (le_of_eq (congrArg _ (Set.ext fun x ↦ ?_))).trans h
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private lemma mul_div_inv_sq_mul {b : ℝ} (hb : b ≠ 0) (u v : ℝ) :
    b⁻¹ * u / (b⁻¹ ^ 2 * v) = b * u / v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · field_simp

/-- **The lower tail bound of Klein and Rio**: `P (Z ≤ E Z - u) ≤ exp (-v / (9 b²) h (3 b u / v))`
for `u ≥ 0`, where `b` is a bound for the summands, `v = V + 2 b E Z` and `h` is Bennett's function.
-/
theorem measureReal_iSup_sum_le_integral_sub_le {b : ℝ} (hb : 0 < b)
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ b)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) {v : ℝ}
    (hv : V + 2 * b * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P = v) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real {x | (⨆ s, ∑ i, X s i (x i)) ≤
        ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P - u} ≤
      exp (-(v / (9 * b ^ 2) * bennettH (3 * b * u / v))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_mul_bounded hb hXm hX hmean hV
  have h := measureReal_iSup_sum_le_integral_sub_le_of_le_one h1 h2 h3 h4
    (u := b⁻¹ * u) (by positivity)
  have hw (m : ℝ) (hm : V + 2 * b * m = v) : b⁻¹ ^ 2 * V + 2 * (b⁻¹ * m) = b⁻¹ ^ 2 * v := by
    rw [← hm]
    field_simp
  simp only [h5, integral_const_mul, ← mul_sub, mul_le_mul_iff_right₀ (inv_pos.2 hb), hw _ hv] at h
  have h6 : b⁻¹ ^ 2 * v / 9 = v / (9 * b ^ 2) := by field_simp
  have h7 : 3 * (b⁻¹ * u) / (b⁻¹ ^ 2 * v) = 3 * b * u / v := by
    rw [mul_left_comm, mul_div_inv_sq_mul hb.ne', mul_left_comm, mul_assoc]
  rwa [h6, h7] at h

/-- **The upper tail bound of Klein and Rio**:
`P (Z ≥ E Z + u) ≤ exp (-u / (4 b) log (1 + 2 log (1 + b u / v)))` for `u ≥ 0`, where `b` is a bound
for the summands and `v = V + 2 b E Z`. -/
theorem measureReal_integral_add_le_iSup_sum_le {b : ℝ} (hb : 0 < b)
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i, ∀ᵐ y ∂P i, |X s i y| ≤ b)
    (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (hV : ∀ s, ∑ i, ∫ y, X s i y ^ 2 ∂P i ≤ V) {v : ℝ}
    (hv : V + 2 * b * ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P = v) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real {x | ∫ x, ⨆ s, ∑ i, X s i (x i) ∂Measure.pi P + u ≤
        ⨆ s, ∑ i, X s i (x i)} ≤
      exp (-(u / (4 * b) * log (1 + 2 * log (1 + b * u / v)))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_mul_bounded hb hXm hX hmean hV
  have h := measureReal_integral_add_le_iSup_sum_le_of_le_one h1 h2 h3 h4
    (u := b⁻¹ * u) (by positivity)
  have hw (m : ℝ) (hm : V + 2 * b * m = v) : b⁻¹ ^ 2 * V + 2 * (b⁻¹ * m) = b⁻¹ ^ 2 * v := by
    rw [← hm]
    field_simp
  simp only [h5, integral_const_mul, ← mul_add, mul_le_mul_iff_right₀ (inv_pos.2 hb), hw _ hv] at h
  have h6 : b⁻¹ * u / 4 = u / (4 * b) := by field_simp
  rwa [h6, mul_div_inv_sq_mul hb.ne'] at h

end Countable

/-- **The term `t / 8` in the lower tail bound of Corollary 12.12 of the book is too small**,
already for one variable. Let `X` be `-1` with probability `1 / 20` and `1 / 19` otherwise. Then
`E X = 0` and `v = E X² = 1 / 19`. For `t = 3` the event `X ≤ -√(2 v t) - t / 8` has the probability
`1 / 20`, which is larger than `exp (-t)`. With `t` in place of `t / 8` the bound holds
(`measureReal_iSup_sum_le_integral_sub_sqrt_sub_le`). -/
theorem exists_exp_neg_lt_measureReal_le_neg_sqrt_sub :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, |x| ≤ 1) ∧ ∫ x, x ∂μ = 0 ∧
      ∫ x, x ^ 2 ∂μ = 1 / 19 ∧
        exp (-3) < μ.real {x | x ≤ -√(2 * (∫ x, x ^ 2 ∂μ) * 3) - 3 / 8} := by
  set p : NNReal := 1 / 20 with hp
  set q : NNReal := 19 / 20 with hq
  set μ : Measure ℝ := p • Measure.dirac (-1) + q • Measure.dirac (1 / 19) with hμ
  have hpq : p + q = 1 := by rw [hp, hq]; norm_num
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [hμ, FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ]
    simpa [ENNReal.smul_def] using congrArg ((↑) : NNReal → ENNReal) hpq⟩
  have hint (f : ℝ → ℝ) : ∫ x, f x ∂μ = 1 / 20 * f (-1) + 19 / 20 * f (1 / 19) := by
    rw [hμ, integral_add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
      ((integrable_dirac (by simp)).smul_measure_nnreal)]
    simp only [integral_smul_nnreal_measure, integral_dirac]
    simp [hp, hq, NNReal.smul_def]
  have h2 : ∫ x, x ^ 2 ∂μ = 1 / 19 := by rw [hint fun x ↦ x ^ 2]; norm_num
  refine ⟨μ, hprob, ?_, by rw [hint fun x ↦ x]; norm_num, h2, ?_⟩
  · rw [hμ, ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_le (by fun_prop)
        measurable_const)).2 (by norm_num)) _
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_le (by fun_prop)
        measurable_const)).2 (by norm_num [abs_of_nonneg])) _
  · have h1 : exp (-3) < 1 / 20 := by
      have h3 : exp (-3) = (exp 1 ^ 3)⁻¹ := by
        rw [← exp_natCast_mul, exp_neg]
        norm_num
      rw [h3, one_div]
      exact inv_strictAnti₀ (by norm_num) (lt_of_lt_of_le
        (by norm_num : (20 : ℝ) < 2.7182818283 ^ 3)
        (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3))
    have h4 : √(2 * (1 / 19) * 3) ≤ 5 / 8 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [h2]
    refine h1.trans_le ?_
    have h5 : p • Measure.dirac (-1 : ℝ) ≤ μ := Measure.le_add_right le_rfl
    have h6 := ENNReal.toReal_mono (measure_ne_top μ _)
      (h5 {x | x ≤ -√(2 * (1 / 19) * 3) - 3 / 8})
    refine le_trans (le_of_eq ?_) h6
    rw [smul_apply, Measure.dirac_apply_of_mem (by
      simp only [mem_ofPred_eq]
      linarith)]
    simp [hp, ENNReal.smul_def]

end ProbabilityTheory
