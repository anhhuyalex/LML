/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormPosPart
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormSquare
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RecursiveBound
import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.NonnegativeSumMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.NonnegativeSupremumMoments
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Moments of sums of independent centered variables

Let `Z` be the sum of the independent variables `f i` with `E (f i) = 0`. If the variable `i` is
replaced by an independent copy, then the mean squared change of `Z` is `f i ^ 2 + E (f i) ^ 2`.
The moment inequalities for functions of independent variables therefore give two classical
bounds.

* For `|f i| ≤ a i` the norm of `Z` in `L ^ n` is at most a constant times `√(n * ∑ i, a i ^ 2)`
  (Khintchine's inequality, which is usually stated for random signs).
* For general `f i` the norm of the positive part of `Z` in `L ^ q` is at most
  `√(6 * κ * q) * σ + κ * q * ‖W‖_q`, where `σ ^ 2` is the variance of `Z` and `W` is at least each
  `|f i|` (Rosenthal's inequality).

## Main results

* `MeasureTheory.lintegral_ofReal_const_sub_sq_le`: the mean squared change of one variable.
* `ProbabilityTheory.eLpNorm_posPart_sum_sq_le_of_abs_le`,
  `ProbabilityTheory.eLpNorm_sum_le_of_abs_le`: Khintchine's inequality.
* `ProbabilityTheory.eLpNorm_posPart_sum_le`: Rosenthal's inequality.
* `ProbabilityTheory.eLpNorm_sum_le_eLpNorm_sum_sq`: Marcinkiewicz's inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 15.9 and 15.11 and Exercise 15.5.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

/-- For a centered function `f` on a probability space, the mean of `(c - f) ^ 2` is at most
`c ^ 2 + E f ^ 2`. There is equality if `f` is square integrable, and otherwise the right side is
infinite. -/
theorem MeasureTheory.lintegral_ofReal_const_sub_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h0 : ∫ y, f y ∂μ = 0) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((c - f y) ^ 2) ∂μ ≤
      ENNReal.ofReal (c ^ 2) + ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ := by
  rcases eq_or_ne (∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ) ∞ with ht | ht
  · simp [ht]
  have h2 : Integrable (fun y => f y ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow 2) (.of_forall fun y => sq_nonneg _)).1 ht
  have h1 : Integrable f μ := ((memLp_two_iff_integrable_sq hf).2 h2).integrable one_le_two
  have h3 : Integrable (fun y => c ^ 2 - 2 * c * f y) μ :=
    (integrable_const _).sub (h1.const_mul _)
  have e : (fun y => (c - f y) ^ 2) = fun y => c ^ 2 - 2 * c * f y + f y ^ 2 := by
    ext y
    ring
  have h4 : Integrable (fun y => (c - f y) ^ 2) μ := e ▸ h3.add h2
  have h5 : ∫ y, (c - f y) ^ 2 ∂μ = c ^ 2 + ∫ y, f y ^ 2 ∂μ := by
    rw [e, integral_add h3 h2, integral_sub (integrable_const _) (h1.const_mul _)]
    simp [integral_const_mul, h0]
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (.of_forall fun y => sq_nonneg _), h5,
    ← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun y => sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg c) (integral_nonneg fun y => sq_nonneg _)]

namespace ProbabilityTheory

/-- The last step of the proof of Rosenthal's inequality. -/
private theorem le_of_sq_le_mul {q : ℝ} (hq : 2 ≤ q) {y s v w : ℝ≥0∞}
    (h : y ^ 2 ≤ ENNReal.ofReal ((q - 1) / (1 - (1 - q⁻¹) ^ (q / 2))) * v)
    (hv : v ≤ 3 * s + ENNReal.ofReal (1.271 * (q / 2)) * w ^ 2) :
    y ≤ (ENNReal.ofReal (6 * 1.271 * q) * s) ^ (1 / 2 : ℝ) + ENNReal.ofReal (1.271 * q) * w := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
  refine (h.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (Real.sub_one_div_one_sub_rpow_le (by linarith))) hv)).trans ?_
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  have e1 : ((ENNReal.ofReal (6 * 1.271 * q) * s) ^ (1 / 2 : ℝ)) ^ 2 =
      ENNReal.ofReal (2 * 1.271 * q) * (3 * s) := by
    rw [← ENNReal.rpow_natCast, one_div, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
    rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have e2 : (ENNReal.ofReal (1.271 * q) * w) ^ 2 =
      ENNReal.ofReal (2 * 1.271 * q) * (ENNReal.ofReal (1.271 * (q / 2)) * w ^ 2) := by
    rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    ring_nf
  rw [mul_add, ← e1, ← e2, add_sq]
  exact add_le_add_left (le_add_of_nonneg_right zero_le) _

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {f : ∀ i, X i → ℝ}

private theorem measurable_sum_eval (hf : ∀ i, Measurable (f i)) :
    Measurable fun x : ∀ i, X i => ∑ i, f i (x i) :=
  Finset.measurable_fun_sum _ fun i _ => (hf i).comp (measurable_pi_apply i)

private theorem integral_sum_eval_eq_zero (hi : ∀ i, Integrable (f i) (P i))
    (h0 : ∀ i, ∫ y, f i y ∂P i = 0) : ∫ x, ∑ i, f i (x i) ∂Measure.pi P = 0 := by
  rw [integral_finsetSum (f := fun i (x : ∀ i, X i) => f i (x i)) _ fun i _ =>
    integrable_comp_eval (hi i)]
  exact Finset.sum_eq_zero fun i _ => (integral_comp_eval (hi i).aestronglyMeasurable).trans (h0 i)

/-- The sum of the mean squared decreases if one variable is replaced by a copy. -/
private theorem sum_lintegral_sq_max_le [DecidableEq ι] (hf : ∀ i, Measurable (f i))
    (h0 : ∀ i, ∫ y, f i y ∂P i = 0) (x : ∀ i, X i) :
    ∑ i, ∫⁻ y, ENNReal.ofReal
        (max (∑ j, f j (x j) - ∑ j, f j (update x i y j)) 0 ^ 2) ∂P i ≤
      ∑ i, ENNReal.ofReal (f i (x i) ^ 2) + ∑ i, ∫⁻ y, ENNReal.ofReal (f i y ^ 2) ∂P i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans
    (lintegral_ofReal_const_sub_sq_le (hf i).aestronglyMeasurable (h0 i) (f i (x i)))
  rw [Finset.sum_sub_sum_apply_update (Finset.mem_univ i), ← sq_abs (f i (x i) - f i y)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2

private theorem sum_lintegral_sq_max_le_of_abs_le [DecidableEq ι] (hf : ∀ i, Measurable (f i))
    (h0 : ∀ i, ∫ y, f i y ∂P i = 0) {a : ι → ℝ} (ha : ∀ i, ∀ᵐ y ∂P i, |f i y| ≤ a i) :
    ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y, ENNReal.ofReal
        (max (∑ j, f j (x j) - ∑ j, f j (update x i y j)) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal (2 * ∑ i, a i ^ 2) := by
  have hs (i : ι) {t : ℝ} (ht : |t| ≤ a i) : ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (a i ^ 2) :=
    ENNReal.ofReal_le_ofReal (by simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2)
  have h2 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hae : ∀ᵐ x ∂Measure.pi P, ∀ i, |f i (x i)| ≤ a i :=
    ae_all_iff.2 fun i => (measurePreserving_eval P i).quasiMeasurePreserving.ae (ha i)
  filter_upwards [hae] with x hx
  refine (sum_lintegral_sq_max_le hf h0 x).trans ?_
  rw [two_mul, ENNReal.ofReal_add h2 h2, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg (a i)]
  refine add_le_add (Finset.sum_le_sum fun i _ => hs i (hx i)) (Finset.sum_le_sum fun i _ => ?_)
  refine (lintegral_mono_ae ((ha i).mono fun y hy => hs i hy)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- **Khintchine's inequality for bounded centered variables, positive part.** Let `Z` be the sum
of independent centered variables `f i` with `|f i| ≤ a i`. Then
`‖Z₊‖_n ^ 2 ≤ 2 * K * n * ∑ i, a i ^ 2` for all integers `n ≥ 2`, where `K = 1 / (e - √e)`. For
`f i = a i * ε i` with random signs this is the first bound of Theorem 15.9 of Boucheron, Lugosi
and Massart. -/
theorem eLpNorm_posPart_sum_sq_le_of_abs_le (hf : ∀ i, Measurable (f i))
    (h0 : ∀ i, ∫ y, f i y ∂P i = 0) {a : ι → ℝ} (ha : ∀ i, ∀ᵐ y ∂P i, |f i y| ≤ a i) {n : ℕ}
    (hn : 2 ≤ n) :
    eLpNorm (fun x => max (∑ i, f i (x i)) 0) (ENNReal.ofReal n) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (n * (2 * ∑ i, a i ^ 2) / (Real.exp 1 - Real.exp (1 / 2))) := by
  classical
  simpa only [integral_sum_eval_eq_zero (fun i => .of_bound (hf i).aestronglyMeasurable (a i)
    (ha i)) h0, sub_zero] using eLpNorm_posPart_sub_integral_sq_le_const (P := P)
      (measurable_sum_eval hf) (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => sq_nonneg _))
      (sum_lintegral_sq_max_le_of_abs_le hf h0 ha) hn

/-- **Khintchine's inequality for bounded centered variables** (Boucheron, Lugosi and Massart,
second bound of Theorem 15.9, for random signs). Let `Z` be the sum of independent centered
variables `f i` with `|f i| ≤ a i`. Then `‖Z‖_n ≤ 2 ^ (1 / n) * √(2 * K * n * ∑ i, a i ^ 2)` for all
integers `n ≥ 2`, where `K = 1 / (e - √e)`. -/
theorem eLpNorm_sum_le_of_abs_le (hf : ∀ i, Measurable (f i))
    (h0 : ∀ i, ∫ y, f i y ∂P i = 0) {a : ι → ℝ} (ha : ∀ i, ∀ᵐ y ∂P i, |f i y| ≤ a i) {n : ℕ}
    (hn : 2 ≤ n) :
    eLpNorm (fun x => ∑ i, f i (x i)) (ENNReal.ofReal n) (Measure.pi P) ≤
      ENNReal.ofReal (2 ^ (n : ℝ)⁻¹ *
        √(n * (2 * ∑ i, a i ^ 2) / (Real.exp 1 - Real.exp (1 / 2)))) := by
  classical
  have h := sum_lintegral_sq_max_le_of_abs_le (P := P) (f := fun i y => -f i y)
    (fun i => (hf i).neg) (fun i => by rw [integral_neg, h0 i, neg_zero])
    (fun i => (ha i).mono fun y hy => (abs_neg _).trans_le hy)
  simp only [Finset.sum_neg_distrib, neg_sub_neg] at h
  simpa only [integral_sum_eval_eq_zero (fun i => .of_bound (hf i).aestronglyMeasurable (a i)
    (ha i)) h0, sub_zero] using eLpNorm_sub_integral_le_const (P := P)
      (measurable_sum_eval hf) (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => sq_nonneg _))
      (sum_lintegral_sq_max_le_of_abs_le hf h0 ha) h hn

/-- **Rosenthal's inequality for centered variables** (Boucheron, Lugosi and Massart,
Theorem 15.11, with the factor `1` instead of `√2` in the second term). Let `Z` be the sum of
independent centered variables `f i`, and let `W` be at least each `|f i|`. Then
`‖Z₊‖_q ≤ √(6 * κ * q * ∑ i, E (f i) ^ 2) + κ * q * ‖W‖_q` for all real `q ≥ 2`, where
`κ = 1.271`. If the right side is finite, then the `f i` are square integrable. -/
theorem eLpNorm_posPart_sum_le (hf : ∀ i, Measurable (f i)) (h0 : ∀ i, ∫ y, f i y ∂P i = 0)
    {W : (∀ i, X i) → ℝ≥0∞} (hWm : AEMeasurable W (Measure.pi P))
    (hW : ∀ᵐ x ∂Measure.pi P, ∀ i, ‖f i (x i)‖ₑ ≤ W x) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x => max (∑ i, f i (x i)) 0) (ENNReal.ofReal q) (Measure.pi P) ≤
      (ENNReal.ofReal (6 * 1.271 * q) * ∑ i, ∫⁻ y, ENNReal.ofReal (f i y ^ 2) ∂P i) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (1.271 * q) * eLpNorm W (ENNReal.ofReal q) (Measure.pi P) := by
  classical
  have hq0 : 0 < q := by linarith
  have hsm (i : ι) : Measurable fun y => ENNReal.ofReal (f i y ^ 2) :=
    ((hf i).pow_const 2).ennreal_ofReal
  set s := ∑ i, ∫⁻ y, ENNReal.ofReal (f i y ^ 2) ∂P i with hs
  rcases eq_or_ne s ∞ with ht | ht
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne',
      ENNReal.top_rpow_of_pos one_half_pos, top_add]
    exact le_top
  have hint (i : ι) : Integrable (f i) (P i) :=
    integrable_of_lintegral_sq_ne_top (hf i) (ENNReal.sum_ne_top.1 ht i (Finset.mem_univ i))
  have hSm : Measurable fun x : ∀ i, X i => ∑ i, ENNReal.ofReal (f i (x i) ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ => (hsm i).comp (measurable_pi_apply i)
  have hS := eLpNorm_sum_le_two_mul_add_mul (P := P) hsm (hWm.pow_const 2) (p := q / 2)
    (hW.mono fun x hx i => (by
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
      exact pow_le_pow_left (hx i) 2)) (by linarith)
  rw [lintegral_pi_sum_eval hsm, ← hs, eLpNorm_sq_ofReal_half hWm hq0] at hS
  have h := eLpNorm_posPart_sub_integral_sq_le (P := P) (measurable_sum_eval hf)
    (hSm.add_const s).aemeasurable (.of_forall (sum_lintegral_sq_max_le hf h0)) hq
  simp only [integral_sum_eval_eq_zero hint h0, sub_zero] at h
  have hV : eLpNorm (fun x : ∀ i, X i => ∑ i, ENNReal.ofReal (f i (x i) ^ 2) + s)
      (ENNReal.ofReal (q / 2)) (Measure.pi P) ≤
        3 * s + ENNReal.ofReal (1.271 * (q / 2)) *
          eLpNorm W (ENNReal.ofReal q) (Measure.pi P) ^ 2 := by
    refine (eLpNorm_add_const_le _ s (ENNReal.one_le_ofReal.2 (by linarith))).trans ?_
    rw [eNorm_eq_self]
    refine (add_le_add_left hS s).trans_eq ?_
    ring
  exact le_of_sq_le_mul hq h hV

/-- **Marcinkiewicz's inequality** (Boucheron, Lugosi and Massart, Exercise 15.5, with a smaller
constant and without symmetrization). Let `Z` be the sum of independent centered variables `f i`.
Then `‖Z‖_q ≤ 2 ^ (1 / q) * √(4 * κ * q * ‖∑ i, f i ^ 2‖_{q / 2})` for all real `q ≥ 2`, where
`κ = 1.271`. -/
theorem eLpNorm_sum_le_eLpNorm_sum_sq (hf : ∀ i, Measurable (f i))
    (h0 : ∀ i, ∫ y, f i y ∂P i = 0) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x => ∑ i, f i (x i)) (ENNReal.ofReal q) (Measure.pi P) ≤
      2 ^ q⁻¹ * (ENNReal.ofReal (4 * 1.271 * q) * eLpNorm (fun x => ∑ i, f i (x i) ^ 2)
        (ENNReal.ofReal (q / 2)) (Measure.pi P)) ^ (1 / 2 : ℝ) := by
  classical
  have hq1 : 1 ≤ ENNReal.ofReal (q / 2) := ENNReal.one_le_ofReal.2 (by linarith)
  have hsm : Measurable fun x : ∀ i, X i => ∑ i, f i (x i) ^ 2 :=
    measurable_sum_eval fun i => (hf i).pow_const 2
  set v := eLpNorm (fun x => ∑ i, f i (x i) ^ 2) (ENNReal.ofReal (q / 2)) (Measure.pi P) with hv
  have hv' : eLpNorm (fun x : ∀ i, X i => ∑ i, ENNReal.ofReal (f i (x i) ^ 2))
      (ENNReal.ofReal (q / 2)) (Measure.pi P) = v := by
    rw [hv, ← eLpNorm_ofReal _ (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp only [comp_def, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have hSm : Measurable fun x : ∀ i, X i => ∑ i, ENNReal.ofReal (f i (x i) ^ 2) := by
    simpa only [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] using hsm.ennreal_ofReal
  set s := ∑ i, ∫⁻ y, ENNReal.ofReal (f i y ^ 2) ∂P i with hs
  have hsv : s ≤ v := by
    rw [hs, ← lintegral_pi_sum_eval fun i => ((hf i).pow_const 2).ennreal_ofReal, ← hv']
    refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le hq1)
    simp [eLpNorm_one_eq_lintegral_eNorm hSm.aestronglyMeasurable]
  rcases eq_or_ne v ∞ with ht | ht
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne',
      ENNReal.top_rpow_of_pos one_half_pos, ENNReal.mul_top (by simp)]
    exact le_top
  have key {g : ∀ i, X i → ℝ} (hg : ∀ i, Measurable (g i)) (hg0 : ∀ i, ∫ y, g i y ∂P i = 0)
      (hfg : ∀ i y, g i y ^ 2 = f i y ^ 2) :
      eLpNorm (fun x => max (∑ i, g i (x i)) 0) (ENNReal.ofReal q) (Measure.pi P) ≤
        (ENNReal.ofReal (4 * 1.271 * q) * v) ^ (1 / 2 : ℝ) := by
    have hint (i : ι) : Integrable (g i) (P i) := integrable_of_lintegral_sq_ne_top (hg i) (by
      simpa only [hfg] using
        ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ht hsv) i (Finset.mem_univ i))
    have h := eLpNorm_posPart_sub_integral_sq_le (P := P) (measurable_sum_eval hg)
      (hSm.add_const s).aemeasurable
      (.of_forall fun x => by simpa only [hfg] using sum_lintegral_sq_max_le hg hg0 x) hq
    simp only [integral_sum_eval_eq_zero hint hg0, sub_zero] at h
    rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_ofNat]
    refine h.trans ((mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.sub_one_div_one_sub_rpow_le (by linarith)))
      (?_ : _ ≤ 2 * v)).trans_eq ?_)
    · refine (eLpNorm_add_const_le _ s hq1).trans ?_
      rw [eNorm_eq_self, hv', two_mul]
      gcongr
    · rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
  refine eLpNorm_le_two_rpow_mul_of_posPart_le (measurable_sum_eval hf).aemeasurable
    (by linarith) (key hf h0 fun _ _ => rfl) ?_
  simpa only [Finset.sum_neg_distrib] using key (g := fun i y => -f i y) (fun i => (hf i).neg)
    (fun i => by rw [integral_neg, h0 i, neg_zero]) fun _ _ => neg_sq _

end ProbabilityTheory
