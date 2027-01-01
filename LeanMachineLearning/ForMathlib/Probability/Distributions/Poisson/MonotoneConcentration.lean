/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ModifiedLogSobolev
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# Concentration of a nondecreasing function of a Poisson variable

Let `X` be a Poisson variable with the mean `r`, and let `f` be a nondecreasing sequence with
increments of size at most `1`. Let the squared increments `(f (n + 1) - f n)²` be at most `w n`,
for a nonincreasing sequence `w`. Then, with `v = r 𝔼 w(X)`,
`log 𝔼 exp (t (f(X) - 𝔼 f(X))) ≤ v t (exp t - 1)` for `t ≥ 0`.
The number `v` is the bound for the variance from the Poisson Poincaré inequality. The proof uses
the modified logarithmic Sobolev inequality. The increments are small where `f` is large, so
Chebyshev's association inequality separates the weight `w` from the exponential.

For `f n = √n` the sequence `w n = 1 / (4 n + 1)` is admissible, and `v ≤ 1`.

## Main results

* `ProbabilityTheory.integrable_and_cgf_poissonMeasure_le_of_monotone`: the exponential moments.
* `ProbabilityTheory.measureReal_poissonMeasure_ge_le_of_monotone`: the upper tail.
* `ProbabilityTheory.mul_integral_one_div_four_mul_add_one_poissonMeasure_le_one`: `v ≤ 1` for the
  square root.
* `ProbabilityTheory.cgf_sqrt_poissonMeasure_le`, `ProbabilityTheory.cgf_sqrt_poissonMeasure_le_div`
  and `ProbabilityTheory.measureReal_sqrt_poissonMeasure_ge_le`: the square root of a Poisson
  variable.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.12.
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

variable {f w : ℕ → ℝ} {t : ℝ}

/-- The integrand of the modified logarithmic Sobolev inequality for the exponential of `s f`. -/
private theorem exp_sub_exp_mul_log_sub_le (hf : Monotone f) (h1 : ∀ n, f (n + 1) - f n ≤ 1)
    (hfw : ∀ n, (f (n + 1) - f n) ^ 2 ≤ w n) {s : ℝ} (hs : s ∈ Ioo 0 t) (n : ℕ) :
    (exp (s * f (n + 1)) - exp (s * f n)) * (log (exp (s * f (n + 1))) - log (exp (s * f n))) ≤
      s ^ 2 * ((exp t - 1) / t) * (exp (s * f n) * w n) := by
  have ht := hs.1.trans hs.2
  have hd : 0 ≤ f (n + 1) - f n := sub_nonneg.2 (hf n.le_succ)
  have hc {a b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) : exp (b * a) - 1 ≤ b * (exp a - 1) := by
    have h := convexOn_exp.2 (mem_univ 0) (mem_univ a) (sub_nonneg.2 hb') hb (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero] at h
    linarith
  have h2 := hc (a := t) (div_nonneg hs.1.le ht.le) ((div_le_one ht).2 hs.2.le)
  rw [div_mul_cancel₀ _ ht.ne', div_mul_eq_mul_div, mul_div_assoc] at h2
  have h3 := (hc (a := s) hd (h1 n)).trans (mul_le_mul_of_nonneg_left h2 hd)
  have h4 : exp (s * f (n + 1)) - exp (s * f n) =
      exp (s * f n) * (exp ((f (n + 1) - f n) * s) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]
    ring_nf
  have h5 : 0 ≤ (exp t - 1) / t := div_nonneg (sub_nonneg.2 (one_le_exp ht.le)) ht.le
  rw [log_exp, log_exp, h4, ← mul_sub]
  calc exp (s * f n) * (exp ((f (n + 1) - f n) * s) - 1) * (s * (f (n + 1) - f n))
      ≤ exp (s * f n) * ((f (n + 1) - f n) * (s * ((exp t - 1) / t))) *
          (s * (f (n + 1) - f n)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (exp_pos _).le)
          (mul_nonneg hs.1.le hd)
    _ = s ^ 2 * ((exp t - 1) / t) * (exp (s * f n) * (f (n + 1) - f n) ^ 2) := by ring
    _ ≤ _ := by gcongr; exact hfw n

/-- If the increments of `f` are at most `C`, then `exp (t f)` is integrable for every Poisson law
and every `t ≥ 0`. -/
theorem integrable_exp_mul_poissonMeasure_of_succ_sub_le {C : ℝ} (h : ∀ n, f (n + 1) - f n ≤ C)
    (r : ℝ≥0) (ht : 0 ≤ t) : Integrable (fun n ↦ exp (t * f n)) (poissonMeasure r) := by
  have hlin (n : ℕ) : f n ≤ f 0 + n * C := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith [h n]
  refine ((integrable_pow_poissonMeasure r (exp (t * C))).const_mul (exp (t * f 0))).mono'
    .of_discrete (ae_of_all _ fun n ↦ ?_)
  rw [norm_of_nonneg (exp_pos _).le, ← exp_natCast_mul, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (hlin n) ht]

/-- **Exponential moments of a nondecreasing function of a Poisson variable** with increments of
size at most `1`. If the squared increments are at most `w n` for a nonincreasing sequence `w`, and
`v = r 𝔼 w(X)`, then `log 𝔼 exp (t (f(X) - 𝔼 f(X))) ≤ v t (exp t - 1)`. -/
theorem integrable_and_cgf_poissonMeasure_le_of_monotone (hf : Monotone f)
    (h1 : ∀ n, f (n + 1) - f n ≤ 1) (hw : Antitone w) (hfw : ∀ n, (f (n + 1) - f n) ^ 2 ≤ w n)
    (r : ℝ≥0) (ht : 0 ≤ t) :
    Integrable (fun n ↦ exp (t * f n)) (poissonMeasure r) ∧
      cgf f (poissonMeasure r) t ≤ t * ∫ n, f n ∂poissonMeasure r +
        r * (∫ n, w n ∂poissonMeasure r) * (t * (exp t - 1)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hw0 (n : ℕ) : 0 ≤ w n := (sq_nonneg _).trans (hfw n)
  have hwi : Integrable w (poissonMeasure r) := .of_bound .of_discrete (w 0)
    (ae_of_all _ fun n ↦ by rw [norm_of_nonneg (hw0 n)]; exact hw n.zero_le)
  have hinc (n : ℕ) : ‖f (n + 1) - f n‖ ≤ (1 : ℝ≥0) := by
    rw [norm_of_nonneg (sub_nonneg.2 (hf n.le_succ))]
    exact h1 n
  have hexp {s : ℝ} (hs : 0 ≤ s) : Integrable (fun n ↦ exp (s * f n)) (poissonMeasure r) :=
    integrable_exp_mul_poissonMeasure_of_succ_sub_le h1 r hs
  refine ⟨hexp ht.le, ?_⟩
  refine (TauCeti.cgf_le_of_entropy_le (v := 2 * (r * (∫ n, w n ∂poissonMeasure r) *
    ((exp t - 1) / t))) (integrable_poissonMeasure_of_norm_succ_sub_le hinc r) ht (hexp ht.le)
    fun s hs ↦ ?_).trans_eq (by field_simp)
  have hle := exp_sub_exp_mul_log_sub_le hf h1 hfw hs
  have hprod : Integrable (fun n ↦ exp (s * f n) * w n) (poissonMeasure r) :=
    (hexp hs.1.le).mul_bdd (c := w 0) .of_discrete
      (ae_of_all _ fun n ↦ by rw [norm_of_nonneg (hw0 n)]; exact hw n.zero_le)
  have hi : Integrable (fun n ↦ (exp (s * f (n + 1)) - exp (s * f n)) *
      (log (exp (s * f (n + 1))) - log (exp (s * f n)))) (poissonMeasure r) :=
    (hprod.const_mul (s ^ 2 * ((exp t - 1) / t))).mono' .of_discrete
    (ae_of_all _ fun n ↦ by
      rw [norm_of_nonneg]
      · exact hle n
      · simp only [log_exp]
        have h := mul_le_mul_of_nonneg_left (hf n.le_succ) hs.1.le
        exact mul_nonneg (sub_nonneg.2 (exp_le_exp.2 h)) (sub_nonneg.2 h))
  have hent := (integrable_and_entropy_poissonMeasure_le_integral_mul (fun n ↦ exp_pos (s * f n))
    hi).2.2
  have hcheb := integral_comp_mul_integral_comp_le (μ := poissonMeasure r) (X := fun n : ℕ ↦ n)
    (f := fun n ↦ exp (s * f n)) (g := fun n ↦ -w n)
    (fun _ _ h ↦ exp_le_exp.2 (mul_le_mul_of_nonneg_left (hf h) hs.1.le))
    (fun _ _ h ↦ neg_le_neg (hw h)) (hexp hs.1.le) hwi.neg (by simpa using hprod.neg)
  simp only [mul_neg, integral_neg, neg_le_neg_iff] at hcheb
  refine hent.trans ?_
  calc r * ∫ n, _ ∂poissonMeasure r
      ≤ r * (s ^ 2 * ((exp t - 1) / t) * ∫ n, exp (s * f n) * w n ∂poissonMeasure r) := by
        rw [← integral_const_mul (s ^ 2 * ((exp t - 1) / t))]
        exact mul_le_mul_of_nonneg_left (integral_mono hi (hprod.const_mul _) hle) r.coe_nonneg
    _ ≤ r * (s ^ 2 * ((exp t - 1) / t) * ((∫ n, exp (s * f n) ∂poissonMeasure r) *
          ∫ n, w n ∂poissonMeasure r)) := by
        have h5 : 0 ≤ (exp t - 1) / t := div_nonneg (sub_nonneg.2 (one_le_exp ht.le)) ht.le
        gcongr
    _ = _ := by rw [mgf]; ring

/-- **The upper tail of a nondecreasing function of a Poisson variable** with increments of size at
most `1`. If the squared increments are at most `w n` for a nonincreasing sequence `w`, and
`v ≥ r 𝔼 w(X)`, then `P (f(X) ≥ 𝔼 f(X) + u) ≤ exp (-(u / 2) log (1 + u / (2 v)))`. -/
theorem measureReal_poissonMeasure_ge_le_of_monotone (hf : Monotone f)
    (h1 : ∀ n, f (n + 1) - f n ≤ 1) (hw : Antitone w) (hfw : ∀ n, (f (n + 1) - f n) ^ 2 ≤ w n)
    (r : ℝ≥0) {v : ℝ} (hv : 0 < v) (hrv : r * ∫ n, w n ∂poissonMeasure r ≤ v) {u : ℝ}
    (hu : 0 ≤ u) :
    (poissonMeasure r).real {n | ∫ n, f n ∂poissonMeasure r + u ≤ f n} ≤
      exp (-(u / 2 * log (1 + u / (2 * v)))) := by
  have hpos : 0 < 1 + u / (2 * v) := by positivity
  have ht : 0 ≤ log (1 + u / (2 * v)) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have key := integrable_and_cgf_poissonMeasure_le_of_monotone hf h1 hw hfw r ht
  refine (measure_ge_le_exp_cgf _ ht key.1).trans (exp_le_exp.2 ?_)
  have h2 := key.2
  rw [exp_log hpos, add_sub_cancel_left] at h2
  have h3 : r * (∫ n, w n ∂poissonMeasure r) * (log (1 + u / (2 * v)) * (u / (2 * v))) ≤
      v * (log (1 + u / (2 * v)) * (u / (2 * v))) := by gcongr
  have h4 : v * (log (1 + u / (2 * v)) * (u / (2 * v))) = u / 2 * log (1 + u / (2 * v)) := by
    field_simp
  linarith

section Sqrt

private theorem integrable_one_div_four_mul_add_one (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 1)) (poissonMeasure r) :=
  .of_bound .of_discrete 1 (ae_of_all _ fun n ↦ by
    rw [norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))

/-- The bound `r 𝔼 [1 / (4 X + 1)]` for the variance of the square root of a Poisson variable is at
most `1`. -/
theorem mul_integral_one_div_four_mul_add_one_poissonMeasure_le_one (r : ℝ≥0) :
    r * ∫ n : ℕ, 1 / (4 * (n : ℝ) + 1) ∂poissonMeasure r ≤ 1 := by
  have h := integral_natCast_smul_poissonMeasure r fun n : ℕ ↦ (n : ℝ)⁻¹
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  have hi : Integrable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) (poissonMeasure r) :=
    .of_bound .of_discrete 1 (ae_of_all _ fun n ↦ by
      rw [norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left n.cast_nonneg))
  calc r * ∫ n : ℕ, 1 / (4 * (n : ℝ) + 1) ∂poissonMeasure r
      ≤ r * ∫ n : ℕ, ((n : ℝ) + 1)⁻¹ ∂poissonMeasure r := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_one_div_four_mul_add_one r) hi
          fun n ↦ ?_) r.coe_nonneg
        simp only [one_div]
        gcongr
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    _ = ∫ n : ℕ, (n : ℝ) * (n : ℝ)⁻¹ ∂poissonMeasure r := h.symm
    _ ≤ ∫ _ : ℕ, (1 : ℝ) ∂poissonMeasure r :=
        integral_mono_of_nonneg (ae_of_all _ fun n ↦ by positivity) (integrable_const 1)
          (ae_of_all _ fun n ↦ mul_inv_le_one)
    _ = 1 := by simp

private theorem sqrt_natCast_increments (n : ℕ) :
    √((n + 1 : ℕ) : ℝ) - √n ≤ 1 ∧ (√((n + 1 : ℕ) : ℝ) - √n) ^ 2 ≤ 1 / (4 * (n : ℝ) + 1) := by
  have h : (√((n + 1 : ℕ) : ℝ) - √n) ^ 2 ≤ 1 / (4 * (n : ℝ) + 1) := by
    push_cast
    exact sq_sqrt_add_one_sub_sqrt_le n.cast_nonneg
  refine ⟨(le_abs_self _).trans (abs_le_one_iff_mul_self_le_one.2 ?_), h⟩
  rw [← sq]
  exact h.trans ((div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))

private theorem monotone_sqrt_natCast : Monotone fun n : ℕ ↦ √(n : ℝ) :=
  fun _ _ h ↦ sqrt_le_sqrt (Nat.cast_le.2 h)

private theorem antitone_one_div_four_mul_add_one :
    Antitone fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 1) := by
  intro m n h
  beta_reduce
  gcongr

/-- **Exponential moments of the square root of a Poisson variable** (Boucheron, Lugosi and Massart,
Exercise 6.12, second inequality). -/
theorem cgf_sqrt_poissonMeasure_le (r : ℝ≥0) (ht : 0 ≤ t) :
    cgf (fun n : ℕ ↦ √n) (poissonMeasure r) t ≤ t * ∫ n : ℕ, √n ∂poissonMeasure r +
      r * (∫ n : ℕ, 1 / (4 * (n : ℝ) + 1) ∂poissonMeasure r) * (t * (exp t - 1)) :=
  (integrable_and_cgf_poissonMeasure_le_of_monotone monotone_sqrt_natCast
    (fun n ↦ (sqrt_natCast_increments n).1) antitone_one_div_four_mul_add_one
    (fun n ↦ (sqrt_natCast_increments n).2) r ht).2

/-- **The square root of a Poisson variable is sub-gamma with constants that do not depend on the
mean.** The first inequality of Exercise 6.12 of Boucheron, Lugosi and Massart has the larger bound
`t² / (1 - 2 t)`, for `t < 1 / 2`. -/
theorem cgf_sqrt_poissonMeasure_le_div (r : ℝ≥0) (ht : 0 ≤ t) (ht1 : t < 1) :
    cgf (fun n : ℕ ↦ √n) (poissonMeasure r) t ≤
      t * ∫ n : ℕ, √n ∂poissonMeasure r + t ^ 2 / (1 - t) := by
  have h1 : 0 < 1 - t := sub_pos.2 ht1
  have h2 : exp t - 1 ≤ t / (1 - t) := by
    have h := exp_bound_div_one_sub_of_interval ht ht1
    have h3 : 1 / (1 - t) = t / (1 - t) + 1 := by field_simp; ring
    linarith
  refine (cgf_sqrt_poissonMeasure_le r ht).trans (add_le_add_right ?_ _)
  calc r * (∫ n : ℕ, 1 / (4 * (n : ℝ) + 1) ∂poissonMeasure r) * (t * (exp t - 1))
      ≤ 1 * (t * (t / (1 - t))) := by
        refine mul_le_mul (mul_integral_one_div_four_mul_add_one_poissonMeasure_le_one r)
          (mul_le_mul_of_nonneg_left h2 ht) (mul_nonneg ht (sub_nonneg.2 (one_le_exp ht)))
          zero_le_one
    _ = t ^ 2 / (1 - t) := by ring

/-- **The upper tail of the square root of a Poisson variable** (Boucheron, Lugosi and Massart,
Exercise 6.12), with `v = r 𝔼 [1 / (4 X + 1)]`. -/
theorem measureReal_sqrt_poissonMeasure_ge_le {r : ℝ≥0} (hr : r ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    (poissonMeasure r).real {n : ℕ | ∫ n : ℕ, √n ∂poissonMeasure r + u ≤ √n} ≤
      exp (-(u / 2 * log (1 + u / (2 * (r *
        ∫ n : ℕ, 1 / (4 * (n : ℝ) + 1) ∂poissonMeasure r))))) := by
  refine measureReal_poissonMeasure_ge_le_of_monotone monotone_sqrt_natCast
    (fun n ↦ (sqrt_natCast_increments n).1) antitone_one_div_four_mul_add_one
    (fun n ↦ (sqrt_natCast_increments n).2) r ?_ le_rfl hu
  refine mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr)) ?_
  have h : Function.support (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 1)) = univ :=
    eq_univ_of_forall fun n ↦ by rw [Function.mem_support]; positivity
  refine (integral_pos_iff_support_of_nonneg (fun n ↦ by positivity)
    (integrable_one_div_four_mul_add_one r)).2 ?_
  rw [h, measure_univ]
  exact one_pos

end Sqrt

end ProbabilityTheory
