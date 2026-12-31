/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Khintchine
import TauCeti.Probability.Distributions.Rademacher.SecondMoment

/-!
# Products of Rademacher laws

The product of Rademacher laws is the law of independent uniform signs. This file has its
invariance under changes of signs, the exponential moments of partial sums, and Chernoff's bound
with the rate `θ x - log cosh θ`. The bounds for weighted sums are in
`LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail`.

## Main results

* `TauCeti.Probability.hasSubgaussianMGF_id_rademacherMeasure`: a random sign is sub-Gaussian with
  the parameter `1`.
* `TauCeti.Probability.measurePreserving_mul_pi_rademacherMeasure`: invariance under multiplication
  by fixed signs.
* `TauCeti.Probability.measurePreserving_update_neg_pi_rademacherMeasure`: invariance under a change
  of the sign of one coordinate.
* `TauCeti.Probability.integral_exp_mul_sum_pi_rademacherMeasure`: the exponential moments.
* `TauCeti.Probability.measureReal_pi_rademacherMeasure_lt_sum_le`: Chernoff's bound.
* `TauCeti.Probability.integral_abs_sum_add_one_pow_pi_rademacherMeasure_le`: the even moments of
  `|S| + 1`, for a sum `S` of independent signs.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*, Oxford, 2013, Section 2.2.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function Real
open scoped Nat

namespace TauCeti.Probability

/-- Under the Rademacher law almost every number is `1` or `-1`. -/
theorem ae_eq_one_or_eq_neg_one_rademacherMeasure :
    ∀ᵐ x ∂rademacherMeasure, x = 1 ∨ x = -1 :=
  ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (ε := id) Measure.map_id

/-- A random sign has values in `[-1, 1]`. -/
theorem ae_mem_Icc_rademacherMeasure : ∀ᵐ x ∂rademacherMeasure, x ∈ Set.Icc (-1 : ℝ) 1 :=
  ae_eq_one_or_eq_neg_one_rademacherMeasure.mono fun _ hx => by rcases hx with rfl | rfl <;> simp

/-- A random sign has absolute value at most `1`. -/
theorem ae_abs_le_one_rademacherMeasure : ∀ᵐ x ∂rademacherMeasure, |x| ≤ 1 :=
  HasLaw.id.ae_norm_eq_one_of_rademacherMeasure.mono fun _ hx => hx.le

/-- A random sign is sub-Gaussian with the parameter `1`. -/
theorem hasSubgaussianMGF_id_rademacherMeasure : HasSubgaussianMGF id 1 rademacherMeasure := by
  convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero aemeasurable_id
    ae_mem_Icc_rademacherMeasure integral_id_rademacherMeasure
  ext
  norm_num

variable {ι : Type*} [Fintype ι]

/-- The product of Rademacher laws is invariant under multiplication of the coordinates by fixed
signs. -/
theorem measurePreserving_mul_pi_rademacherMeasure {σ : ι → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    MeasurePreserving (fun x j => x j * σ j) (Measure.pi fun _ : ι => rademacherMeasure)
      (Measure.pi fun _ : ι => rademacherMeasure) :=
  measurePreserving_pi (f := fun j x => x * σ j) _ _ fun j => ⟨measurable_mul_const _, by
    rcases hσ j with h | h
    · simp [h]
    · simpa only [h, mul_neg, mul_one] using rademacherMeasure_map_neg⟩

/-- The product of Rademacher laws is invariant under the change of all signs. -/
theorem measurePreserving_neg_pi_rademacherMeasure :
    MeasurePreserving (fun x : ι → ℝ => -x) (Measure.pi fun _ : ι => rademacherMeasure)
      (Measure.pi fun _ : ι => rademacherMeasure) := by
  simpa [Pi.neg_def] using
    measurePreserving_mul_pi_rademacherMeasure (ι := ι) (σ := fun _ => -1) fun _ => .inr rfl

/-- Under the product of Rademacher laws almost every point has the coordinates `1` and `-1`. -/
theorem ae_eq_one_or_eq_neg_one_pi_rademacherMeasure :
    ∀ᵐ x ∂(Measure.pi fun _ : ι => rademacherMeasure), ∀ j, x j = 1 ∨ x j = -1 :=
  Measure.ae_pi_of_ae fun _ => ae_eq_one_or_eq_neg_one_rademacherMeasure

/-- The product of Rademacher laws is invariant under a change of the sign of one coordinate. -/
theorem measurePreserving_update_neg_pi_rademacherMeasure [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun x : ι → ℝ => update x i (-x i))
      (Measure.pi fun _ : ι => rademacherMeasure) (Measure.pi fun _ : ι => rademacherMeasure) := by
  have h := measurePreserving_mul_pi_rademacherMeasure (ι := ι) (σ := update 1 i (-1)) fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [update_of_ne h]
  convert h using 3 with x j
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h]

/-- The coordinates are independent under the product of Rademacher laws. -/
theorem iIndepFun_eval_pi_rademacherMeasure :
    iIndepFun (fun j (x : ι → ℝ) => x j) (Measure.pi fun _ : ι => rademacherMeasure) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

/-- A coordinate has the Rademacher law under the product of Rademacher laws. -/
theorem hasLaw_eval_pi_rademacherMeasure (j : ι) :
    HasLaw (fun x : ι → ℝ => x j) rademacherMeasure (Measure.pi fun _ : ι => rademacherMeasure) :=
  ⟨(measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval (fun _ : ι => rademacherMeasure) j).map_eq⟩

/-- The coordinates are sub-Gaussian with the variance proxy `1` under the law of independent signs.
-/
theorem hasSubgaussianMGF_eval_pi_rademacherMeasure (j : ι) :
    HasSubgaussianMGF (fun y : ι → ℝ ↦ y j) 1 (Measure.pi fun _ : ι ↦ rademacherMeasure) :=
  .of_map (measurable_pi_apply j).aemeasurable (by
    rw [(hasLaw_eval_pi_rademacherMeasure j).map_eq]
    exact hasSubgaussianMGF_id_rademacherMeasure)

/-- The exponential moment of a sum of independent signs. -/
theorem integral_exp_mul_sum_pi_rademacherMeasure (s : Finset ι) (θ : ℝ) :
    ∫ x, exp (θ * ∑ j ∈ s, x j) ∂(Measure.pi fun _ : ι => rademacherMeasure) =
      cosh θ ^ s.card := by
  simpa only [mgf, mul_one, prod_const] using
    iIndepFun_eval_pi_rademacherMeasure.mgf_sum_mul_of_hasLaw_rademacherMeasure
      hasLaw_eval_pi_rademacherMeasure s (fun _ => 1) θ

/-- A sum of at most `N` independent signs exceeds `x N` with an exponentially small weight: the
exponential moment of `θ (S - x N)` is at most `exp (-N (θ x - log cosh θ))`. -/
theorem integral_exp_mul_sum_sub_pi_rademacherMeasure_le (s : Finset ι) (θ x : ℝ) :
    ∫ y, exp (θ * (∑ j ∈ s, y j - x * Fintype.card ι))
        ∂(Measure.pi fun _ : ι => rademacherMeasure) ≤
      exp (-(Fintype.card ι * (θ * x - log (cosh θ)))) := by
  have h1 (y : ι → ℝ) : exp (θ * (∑ j ∈ s, y j - x * Fintype.card ι)) =
      exp (θ * ∑ j ∈ s, y j) / exp (θ * (x * Fintype.card ι)) := by rw [mul_sub, exp_sub]
  simp only [h1, integral_div, integral_exp_mul_sum_pi_rademacherMeasure]
  have h : exp (log (cosh θ) * Fintype.card ι) = cosh θ ^ Fintype.card ι := by
    rw [exp_mul, exp_log (cosh_pos θ), rpow_natCast]
  rw [show -((Fintype.card ι : ℝ) * (θ * x - log (cosh θ))) =
    log (cosh θ) * Fintype.card ι - θ * (x * Fintype.card ι) by ring, exp_sub, h]
  gcongr
  · exact one_le_cosh θ
  · exact card_le_univ s

/-- The exponential of a shifted sum of independent signs is integrable. -/
theorem integrable_exp_mul_sum_sub_pi_rademacherMeasure (s : Finset ι) (θ b : ℝ) :
    Integrable (fun y => exp (θ * (∑ j ∈ s, y j - b)))
      (Measure.pi fun _ : ι => rademacherMeasure) := by
  have h : Integrable (fun y => exp (θ * ∑ j ∈ s, y j))
      (Measure.pi fun _ : ι => rademacherMeasure) := .of_integral_ne_zero (by
    rw [integral_exp_mul_sum_pi_rademacherMeasure]
    exact (pow_pos (cosh_pos θ) _).ne')
  simpa only [mul_sub, exp_sub] using h.div_const (exp (θ * b))

/-- **Chernoff's bound for a sum of independent signs**, for a sum over a part `s` of the sites:
the sum exceeds `x N` with probability at most `exp (-N (θ x - log cosh θ))`, for every `θ ≥ 0`. -/
theorem measureReal_pi_rademacherMeasure_lt_sum_le (s : Finset ι) {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    (Measure.pi fun _ : ι => rademacherMeasure).real {y | x * Fintype.card ι < ∑ j ∈ s, y j} ≤
      exp (-(Fintype.card ι * (θ * x - log (cosh θ)))) := by
  have hind := iIndepFun_eval_pi_rademacherMeasure (ι := ι)
  have h := hind.measureReal_le_sum_mul_le_exp_of_hasLaw_rademacherMeasure
    hasLaw_eval_pi_rademacherMeasure s (fun _ => 1) (x * Fintype.card ι) hθ
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun y hy => hy.le)).trans
    (h.trans (exp_le_exp.2 ?_))
  have h1 : (s.card : ℝ) ≤ Fintype.card ι := Nat.cast_le.2 (card_le_univ s)
  linarith [mul_le_mul_of_nonneg_right h1 (log_nonneg (one_le_cosh θ))]

/-- The second moment of a sum of independent signs is the number of signs. -/
theorem integral_sum_sq_pi_rademacherMeasure (s : Finset ι) :
    ∫ y, (∑ j ∈ s, y j) ^ 2 ∂(Measure.pi fun _ : ι => rademacherMeasure) = s.card := by
  simpa using integral_norm_sum_smul_sq_eq_sum_norm_sq
    (μ := Measure.pi fun _ : ι => rademacherMeasure) (ε := fun j (y : ι → ℝ) => y j) (s := s)
    (fun i _ j _ hij => iIndepFun_eval_pi_rademacherMeasure.indepFun hij)
    (fun j _ => hasLaw_eval_pi_rademacherMeasure j) fun _ => (1 : ℝ)

/-- The even moments of a sum of independent signs are at most the moments of a centred Gaussian
variable with variance `|ι|`, by Khintchine's inequality. -/
theorem integral_sum_pow_pi_rademacherMeasure_le (s : Finset ι) (k : ℕ) :
    ∫ y, (∑ j ∈ s, y j) ^ (2 * k) ∂(Measure.pi fun _ : ι => rademacherMeasure) ≤
      (2 * k - 1)‼ * (Fintype.card ι : ℝ) ^ k := by
  have h := integral_norm_sum_smul_pow_le_doubleFactorial_mul
    (μ := Measure.pi fun _ : ι => rademacherMeasure) (ε := fun j (y : ι → ℝ) => y j)
    iIndepFun_eval_pi_rademacherMeasure s (fun j _ => hasLaw_eval_pi_rademacherMeasure j)
    (fun _ => (1 : ℝ)) k
  simp only [smul_eq_mul, mul_one, norm_eq_abs, (even_two_mul k).pow_abs, abs_one, one_pow,
    sum_const, nsmul_eq_mul] at h
  refine h.trans ?_
  gcongr
  exact card_le_univ s

/-- Every power of `|S| + 1` is integrable, for a sum `S` of independent signs. -/
theorem integrable_abs_sum_add_one_pow_pi_rademacherMeasure (s : Finset ι) (n : ℕ) :
    Integrable (fun y => (|∑ j ∈ s, y j| + 1) ^ n) (Measure.pi fun _ : ι => rademacherMeasure) := by
  refine .of_bound (by fun_prop) (((s.card : ℝ) + 1) ^ n) ?_
  filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure (ι := ι)] with y hy
  have h : |∑ j ∈ s, y j| ≤ s.card := (abs_sum_le_sum_abs _ _).trans_eq (by
    rw [sum_congr rfl fun j _ => show |y j| = 1 by rcases hy j with h | h <;> simp [h]]
    simp)
  rw [norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr

/-- The even moments of `|S| + 1` for a sum `S` of independent signs. For large `|ι|` and small `u`
the first term is close to the Gaussian moment, and the second term does not grow with `|ι|`. -/
theorem integral_abs_sum_add_one_pow_pi_rademacherMeasure_le (s : Finset ι) (k : ℕ) {u : ℝ}
    (hu : 0 < u) :
    ∫ y, (|∑ j ∈ s, y j| + 1) ^ (2 * k) ∂(Measure.pi fun _ : ι => rademacherMeasure) ≤
      (1 + u) ^ (2 * k) * ((2 * k - 1)‼ * (Fintype.card ι : ℝ) ^ k) + (1 + 1 / u) ^ (2 * k) := by
  have hint : Integrable (fun y : ι → ℝ => (∑ j ∈ s, y j) ^ (2 * k))
      (Measure.pi fun _ : ι => rademacherMeasure) := by
    refine (integrable_abs_sum_add_one_pow_pi_rademacherMeasure s (2 * k)).mono' (by fun_prop)
      (ae_of_all _ fun y => ?_)
    rw [norm_pow, norm_eq_abs]
    gcongr
    exact (lt_add_one _).le
  have hpt (y : ι → ℝ) : (|∑ j ∈ s, y j| + 1) ^ (2 * k) ≤
      (1 + u) ^ (2 * k) * (∑ j ∈ s, y j) ^ (2 * k) + (1 + 1 / u) ^ (2 * k) := by
    rw [← (even_two_mul k).pow_abs (∑ j ∈ s, y j), ← mul_pow]
    set a := |∑ j ∈ s, y j| with ha
    have ha0 : 0 ≤ a := abs_nonneg _
    rcases le_total (1 / u) a with h | h
    · have h1 : a + 1 ≤ (1 + u) * a := by
        rw [div_le_iff₀ hu] at h
        linarith
      exact (pow_le_pow_left₀ (by positivity) h1 _).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (le_add_of_nonneg_left (by positivity))
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
    ((hint.const_mul _).add (integrable_const _)) (ae_of_all _ hpt)).trans ?_
  rw [integral_add' (hint.const_mul _) (integrable_const _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  gcongr
  exact integral_sum_pow_pi_rademacherMeasure_le s k

end TauCeti.Probability
