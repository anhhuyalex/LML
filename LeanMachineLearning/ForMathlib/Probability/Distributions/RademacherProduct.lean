/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Rademacher.Khintchine

/-!
# Products of Rademacher laws

The product of Rademacher laws is the law of independent uniform signs. This file has its
invariance under changes of signs, the exponential moments of partial sums, and Chernoff's bound
with the rate `θ x - log cosh θ`.

## Main results

* `TauCeti.Probability.measurePreserving_mul_pi_rademacherMeasure`: invariance under multiplication
  by fixed signs.
* `TauCeti.Probability.measurePreserving_update_neg_pi_rademacherMeasure`: invariance under a change
  of the sign of one coordinate.
* `TauCeti.Probability.integral_exp_mul_sum_pi_rademacherMeasure`: the exponential moments.
* `TauCeti.Probability.measureReal_pi_rademacherMeasure_lt_sum_le`: Chernoff's bound.
* `TauCeti.Probability.measureReal_pi_rademacherMeasure_lt_abs_sum_le`: Hoeffding's bound for the
  absolute value.
* `TauCeti.Probability.integral_abs_sum_add_one_pow_pi_rademacherMeasure_le`: the even moments of
  `|S| + 1`, for a sum `S` of independent signs.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*, Oxford, 2013, Section 2.2.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function Real
open scoped Nat

namespace TauCeti.Probability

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

/-- Under the product of Rademacher laws almost every point has the coordinates `1` and `-1`. -/
theorem ae_eq_one_or_eq_neg_one_pi_rademacherMeasure :
    ∀ᵐ x ∂(Measure.pi fun _ : ι => rademacherMeasure), ∀ j, x j = 1 ∨ x j = -1 :=
  Measure.ae_forall_pi_of_ae _
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (ε := id) Measure.map_id)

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

/-- The exponential moment of a sum of independent signs. -/
theorem integral_exp_mul_sum_pi_rademacherMeasure (s : Finset ι) (θ : ℝ) :
    ∫ x, exp (θ * ∑ j ∈ s, x j) ∂(Measure.pi fun _ : ι => rademacherMeasure) =
      cosh θ ^ s.card := by
  have hind : iIndepFun (fun j (x : ι → ℝ) => x j) (Measure.pi fun _ : ι => rademacherMeasure) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h := hind.mgf_sum (t := θ) (fun j => measurable_pi_apply j) s
  have h1 (j : ι) : mgf (fun x : ι → ℝ => x j) (Measure.pi fun _ : ι => rademacherMeasure) θ =
      cosh θ := by
    rw [← mgf_id_rademacherMeasure, mgf, mgf]
    exact integral_comp_eval (μ := fun _ : ι => rademacherMeasure) (i := j)
      (f := fun x => exp (θ * id x)) (by fun_prop)
  rw [prod_congr rfl fun j _ => h1 j, prod_const] at h
  simpa only [mgf, Finset.sum_apply] using h

/-- The exponential of a sum of independent signs is integrable. -/
theorem integrable_exp_mul_sum_pi_rademacherMeasure (s : Finset ι) (θ : ℝ) :
    Integrable (fun x => exp (θ * ∑ j ∈ s, x j)) (Measure.pi fun _ : ι => rademacherMeasure) :=
  .of_integral_ne_zero (by
    rw [integral_exp_mul_sum_pi_rademacherMeasure]
    exact (pow_pos (cosh_pos θ) _).ne')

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
  simpa only [mul_sub, exp_sub] using
    (integrable_exp_mul_sum_pi_rademacherMeasure s θ).div_const (exp (θ * b))

/-- **Chernoff's bound for a sum of independent signs**, for a sum over a part `s` of the sites:
the sum exceeds `x N` with probability at most `exp (-N (θ x - log cosh θ))`, for every `θ ≥ 0`. -/
theorem measureReal_pi_rademacherMeasure_lt_sum_le (s : Finset ι) {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    (Measure.pi fun _ : ι => rademacherMeasure).real {y | x * Fintype.card ι < ∑ j ∈ s, y j} ≤
      exp (-(Fintype.card ι * (θ * x - log (cosh θ)))) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => (exp_pos _).le)
    (integrable_exp_mul_sum_sub_pi_rademacherMeasure s θ (x * Fintype.card ι)) 1
  rw [one_mul] at h
  exact (measureReal_mono fun y hy => one_le_exp (mul_nonneg hθ (sub_pos.2 hy).le)).trans
    (h.trans (integral_exp_mul_sum_sub_pi_rademacherMeasure_le s θ x))

/-- **Hoeffding's bound for the absolute value of a sum of independent signs**, for a sum over a
part `s` of the sites. -/
theorem measureReal_pi_rademacherMeasure_lt_abs_sum_le (s : Finset ι) {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : ι => rademacherMeasure).real {y | x * Fintype.card ι < |∑ j ∈ s, y j|} ≤
      2 * exp (-(Fintype.card ι * x ^ 2 / 2)) := by
  have hlc : log (cosh x) ≤ x ^ 2 / 2 := by
    rw [log_le_iff_le_exp (cosh_pos _)]
    exact cosh_le_exp_half_sq _
  have h1 : (Measure.pi fun _ : ι => rademacherMeasure).real
      {y | x * Fintype.card ι < ∑ j ∈ s, y j} ≤ exp (-(Fintype.card ι * x ^ 2 / 2)) := by
    refine (measureReal_pi_rademacherMeasure_lt_sum_le s hx x).trans (exp_le_exp.2 ?_)
    nlinarith [mul_le_mul_of_nonneg_left hlc (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  have h2 := (measurePreserving_mul_pi_rademacherMeasure (ι := ι) (σ := fun _ => -1)
    fun _ => Or.inr rfl).measureReal_preimage (s := {y | x * Fintype.card ι < ∑ j ∈ s, y j})
      (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet
  have hsub : {y : ι → ℝ | x * Fintype.card ι < |∑ j ∈ s, y j|} ⊆
      {y | x * Fintype.card ι < ∑ j ∈ s, y j} ∪
        (fun (y : ι → ℝ) j => y j * -1) ⁻¹' {y | x * Fintype.card ι < ∑ j ∈ s, y j} := by
    intro y hy
    simpa [lt_abs] using hy
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [h2]
  linarith

/-- The even moments of a sum of independent signs are at most the moments of a centred Gaussian
variable with variance `|ι|`, by Khintchine's inequality. -/
theorem integral_sum_pow_pi_rademacherMeasure_le (s : Finset ι) (k : ℕ) :
    ∫ y, (∑ j ∈ s, y j) ^ (2 * k) ∂(Measure.pi fun _ : ι => rademacherMeasure) ≤
      (2 * k - 1)‼ * (Fintype.card ι : ℝ) ^ k := by
  have h := integral_norm_sum_smul_pow_le_doubleFactorial_mul
    (μ := Measure.pi fun _ : ι => rademacherMeasure) (ε := fun j (y : ι → ℝ) => y j)
    (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id) s
    (fun j _ => ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : ι => rademacherMeasure) j).map_eq⟩) (fun _ => (1 : ℝ)) k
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
  simp only [Pi.add_apply]
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  gcongr
  exact integral_sum_pow_pi_rademacherMeasure_le s k

end TauCeti.Probability
