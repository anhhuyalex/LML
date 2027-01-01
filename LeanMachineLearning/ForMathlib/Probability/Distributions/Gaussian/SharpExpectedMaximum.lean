/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.RandomField.CanonicalDist
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.LocallyLipschitz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.StandardGaussianOperator
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ProcessComparison
import LeanMachineLearning.ForMathlib.Probability.MaximumDistributionFunction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChapmanKolmogorov
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.HasLaw

/-!
# The expected maximum of independent Gaussian variables, with the best constant

Let `m n` be the expected maximum of `n` independent standard Gaussian variables. Then
`m n ≥ √(log n / (π log 2))` for all `n ≥ 1`, with equality for `n = 2`, and `m n ≥ √(log n / 2)`
for `n ≥ 3`. The second bound fails for `n = 2`, where `m 2 = 1 / √π`.

The proof compares the process `c x_i + s y_k` on a product of two index sets, for independent
standard Gaussian `x_i` and `y_k` and `c² + s² = 1`, with independent variables. By the
Sudakov–Fernique inequality, `c m(a) + s m(b) ≤ m(a b)`, hence `m(a)² + m(b)² ≤ m(a b)²`. So lower
bounds for a few small `n` give a bound for all `n`. The values for small `n` come from the formula
`m n = n (n - 1) / (2 √π) 𝔼 Φ(Z) ^ (n - 2)`, where `Z` has the variance `1 / 2`.

## Main results

* `ProbabilityTheory.integral_iSup_pi_gaussianReal`: the formula for `m n`.
* `ProbabilityTheory.sq_integral_iSup_pi_gaussianReal_add_sq_le`: `m(a)² + m(b)² ≤ m(a b)²`.
* `ProbabilityTheory.sqrt_log_card_div_le_integral_iSup_pi_gaussianReal`,
  `ProbabilityTheory.sqrt_log_card_div_two_le_integral_iSup_pi_gaussianReal`: the lower bounds.
* `ProbabilityTheory.integral_iSup_pi_gaussianReal_lt_of_card_eq_two`: the case `n = 2`.
* `ProbabilityTheory.IsGaussianProcess.mul_sqrt_log_card_div_le_integral_sup'`: **Sudakov's
  inequality with the best constant**.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.6, corrected, and Theorem 13.4.
* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Lemma 6.4 and Theorem 6.5.
-/

public section

open MeasureTheory Set TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The standard Gaussian density is integrable for every finite measure. -/
private theorem integrable_gaussianPDFReal_zero_one (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (gaussianPDFReal 0 1) μ :=
  .of_bound (measurable_gaussianPDFReal _ _).aestronglyMeasurable (gaussianPDFReal 0 1 0)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_le_self 0 1 x)

/-- **The expected maximum of `n` independent standard Gaussian variables** is
`n (n - 1) / (2 √π) * 𝔼 Φ(Z) ^ (n - 2)`, where `Φ` is the standard Gaussian distribution function
and `Z` is a centered Gaussian variable with variance `1 / 2`. -/
theorem integral_iSup_pi_gaussianReal [Nonempty ι] :
    ∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) =
      Fintype.card ι * (Fintype.card ι - 1) / (2 * √Real.pi) *
        ∫ x, cdf (gaussianReal 0 1) x ^ (Fintype.card ι - 2) ∂gaussianReal 0 (1 / 2) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set Φ := cdf (gaussianReal 0 1)
  set n := Fintype.card ι with hn
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hd : deriv ((Φ : ℝ → ℝ) ^ (n - 1)) = fun x ↦
      (n - 1) * (Φ x ^ (n - 2) * gaussianPDFReal 0 1 x) := by
    ext x
    rw [((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).pow (n - 1)).deriv, mul_assoc]
    rw [Nat.cast_sub hn1, Nat.cast_one, Nat.sub_sub]
  have hpdf := integrable_gaussianPDFReal_zero_one (gaussianReal 0 1)
  have hstein := ((contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).pow
    (n - 1)).locallyLipschitz.integral_id_mul_gaussianReal
    (v := 1) (by
      refine (integrable_cdf_pow_mul (gaussianReal 0 1)
        (IsGaussian.integrable_id (μ := gaussianReal 0 1)) (n - 1)).congr (ae_of_all _ fun x ↦ ?_)
      exact mul_comm _ _)
    (by
      refine ((integrable_cdf_pow_mul (gaussianReal 0 1) hpdf (n - 2)).const_mul (n - 1 : ℝ)).congr
        (ae_of_all _ fun x ↦ ?_)
      exact (congrFun hd x).symm)
  have hd' : deriv (fun x ↦ Φ x ^ (n - 1)) =
      fun x ↦ (n - 1) * (Φ x ^ (n - 2) * gaussianPDFReal 0 1 x) := hd
  have hmax := integral_iSup_pi_eq_integral_mul_cdf_pow (ι := ι) (ν := gaussianReal 0 1)
    measurable_id
  simp only [id_eq] at hmax
  have hsq : ∫ x, Φ x ^ (n - 2) * gaussianPDFReal 0 1 x ∂gaussianReal 0 1 =
      (2 * √Real.pi)⁻¹ * ∫ x, Φ x ^ (n - 2) ∂gaussianReal 0 (1 / 2) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h := sq_gaussianPDFReal 0 x 1
    simp only [NNReal.coe_one, mul_one] at h
    simp only [smul_eq_mul]
    linear_combination Φ x ^ (n - 2) * h
  rw [hd', integral_const_mul, hsq] at hstein
  rw [NNReal.coe_one, one_mul] at hstein
  have hcomm : ∫ x, Φ x ^ (n - 1) * x ∂gaussianReal 0 1 =
      ∫ x, x * Φ x ^ (n - 1) ∂gaussianReal 0 1 :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [hmax, hcomm, hstein]
  ring

/-- The mean of the standard Gaussian distribution function at a centered Gaussian variable is
`1 / 2`. -/
theorem integral_cdf_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, cdf (gaussianReal 0 1) x ∂gaussianReal 0 v = 1 / 2 := by
  have hi : Integrable (cdf (gaussianReal 0 1)) (gaussianReal 0 v) := by
    simpa using integrable_cdf_pow_mul (gaussianReal 0 1) (integrable_const (1 : ℝ)) 1
  have h : ∫ x, cdf (gaussianReal 0 1) x ∂gaussianReal 0 v =
      ∫ x, (1 - cdf (gaussianReal 0 1) x) ∂gaussianReal 0 v := by
    nth_rw 1 [← neg_zero, ← gaussianReal_map_neg (μ := 0)]
    rw [integral_map (by fun_prop) (monotone_cdf _).measurable.aestronglyMeasurable]
    simp only [cdf_gaussianReal_zero_one_neg]
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h
  linarith

/-- **The covariance of a centered Gaussian variable `Z` with variance `v` and `Φ(Z)`** is
`v / √(2 π (1 + v))`, where `Φ` is the standard Gaussian distribution function. -/
theorem integral_id_mul_cdf_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x * cdf (gaussianReal 0 1) x ∂gaussianReal 0 v = v / √(2 * Real.pi * (1 + v)) := by
  have hxΦ : Integrable (fun x ↦ x * cdf (gaussianReal 0 1) x) (gaussianReal 0 v) := by
    simpa [mul_comm] using integrable_cdf_pow_mul (gaussianReal 0 1)
      (IsGaussian.integrable_id (μ := gaussianReal 0 v)) 1
  have hd : deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 :=
    funext fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv
  have hst := (contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).locallyLipschitz
    |>.integral_id_mul_gaussianReal hxΦ (by
      rw [hd]
      exact integrable_gaussianPDFReal_zero_one _)
  have hint : ∫ x, gaussianPDFReal 0 1 x ∂gaussianReal 0 v = (√(2 * Real.pi * (1 + v)))⁻¹ := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, gaussianPDFReal_comm 0 1]
    rw [integral_gaussianPDFReal_mul_gaussianPDFReal 0 0 hv one_ne_zero, gaussianPDFReal]
    simp [add_comm]
  rw [hst, hd, hint, div_eq_mul_inv]

/-- The second moment of `Φ(Z)` for a centered Gaussian variable `Z` with variance `1 / 2` is at
least `1 / 4 + 1 / (6 π)`: this is Bessel's inequality for the linear part of `Φ`. -/
private theorem integral_cdf_gaussianReal_sq_ge :
    1 / 4 + 1 / (6 * Real.pi) ≤ ∫ x, cdf (gaussianReal 0 1) x ^ 2 ∂gaussianReal 0 (1 / 2) := by
  set Φ := cdf (gaussianReal 0 1)
  set ν := gaussianReal 0 (1 / 2)
  have hΦ : Integrable Φ ν := by
    simpa using integrable_cdf_pow_mul (gaussianReal 0 1) (integrable_const (1 : ℝ)) 1
  have hΦ2 : Integrable (fun x ↦ Φ x ^ 2) ν := by
    simpa using integrable_cdf_pow_mul (gaussianReal 0 1) (integrable_const (1 : ℝ)) 2
  have hid : Integrable (fun x : ℝ ↦ x) ν := IsGaussian.integrable_id
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) ν := (IsGaussian.memLp_two_id (μ := ν)).integrable_sq
  have hxΦ : Integrable (fun x ↦ x * Φ x) ν := by
    simpa [mul_comm] using integrable_cdf_pow_mul (gaussianReal 0 1) hid 1
  set l := (√(3 * Real.pi))⁻¹ with hl
  have hl2 : l ^ 2 = 1 / (3 * Real.pi) := by
    rw [hl, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hcov : ∫ x, x * Φ x ∂ν = l / 2 := by
    have h3 : 2 * Real.pi * (1 + ((1 / 2 : ℝ≥0) : ℝ)) = 3 * Real.pi := by
      push_cast
      ring
    rw [integral_id_mul_cdf_gaussianReal (by norm_num), h3, hl]
    push_cast
    ring
  have hvar : ∫ x, x ^ 2 ∂ν = 1 / 2 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1 / 2)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
    simpa [ν] using h
  have hl0 : ∫ x, l * x ∂ν = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have h0 : 0 ≤ ∫ x, (Φ x - 1 / 2 - l * x) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg _
  have he : ∫ x, (Φ x - 1 / 2 - l * x) ^ 2 ∂ν =
      (∫ x, Φ x ^ 2 ∂ν) - 1 / 4 - l ^ 2 / 2 := by
    have hexp (x : ℝ) : (Φ x - 1 / 2 - l * x) ^ 2 =
        Φ x ^ 2 + 1 / 4 + l ^ 2 * x ^ 2 - Φ x - 2 * l * (x * Φ x) + l * x := by ring
    have h1 : Integrable (fun x ↦ Φ x ^ 2 + 1 / 4) ν := hΦ2.add (integrable_const _)
    have h2 : Integrable (fun x ↦ Φ x ^ 2 + 1 / 4 + l ^ 2 * x ^ 2) ν := h1.add (hx2.const_mul _)
    have h3 : Integrable (fun x ↦ Φ x ^ 2 + 1 / 4 + l ^ 2 * x ^ 2 - Φ x) ν := h2.sub hΦ
    have h4 : Integrable (fun x ↦ Φ x ^ 2 + 1 / 4 + l ^ 2 * x ^ 2 - Φ x - 2 * l * (x * Φ x)) ν :=
      h3.sub (hxΦ.const_mul _)
    simp only [hexp]
    rw [integral_add h4 (hid.const_mul _), integral_sub h3 (hxΦ.const_mul _), integral_sub h2 hΦ]
    rw [integral_add h1 (hx2.const_mul _), integral_add hΦ2 (integrable_const _), hl0]
    simp only [integral_const_mul, hcov, hvar, integral_cdf_gaussianReal_zero, ν, Φ,
      integral_const, probReal_univ, one_smul]
    ring
  rw [he, hl2] at h0
  have : 1 / (3 * Real.pi) / 2 = 1 / (6 * Real.pi) := by field_simp; norm_num
  linarith

/-- A coordinate of a standard Gaussian vector is centered and square integrable. -/
private theorem memLp_eval_and_integral_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) :
    MemLp (fun x : ι → ℝ ↦ x i) 2 (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
      ∫ x : ι → ℝ, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) = 0 := by
  have h : HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal 0 1) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw
  exact ⟨h.memLp_comp IsGaussian.memLp_two_id, h.integral_eq.trans integral_id_gaussianReal⟩

/-- The squared increments of a standard Gaussian vector have mean `2`. -/
private theorem integral_sq_sub_pi_gaussianReal {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    ∫ x : ι → ℝ, (x i - x j) ^ 2 ∂Measure.pi (fun _ ↦ gaussianReal 0 1) = 2 := by
  set P := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hlaw (k : ι) : HasLaw (fun x : ι → ℝ ↦ x k) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).hasLaw
  have hmean (k : ι) := (memLp_eval_and_integral_eval_pi_gaussianReal k).2
  have hL2 (k : ι) := (memLp_eval_and_integral_eval_pi_gaussianReal k).1
  have hvar (k : ι) : Var[fun x : ι → ℝ ↦ x k; P] = 1 := by
    rw [(hlaw k).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hind : IndepFun (fun x : ι → ℝ ↦ x i) (fun x ↦ x j) P :=
    (iIndepFun_pi (X := fun _ : ι ↦ id) fun _ ↦ aemeasurable_id).indepFun hij
  have hsub : MemLp (fun x : ι → ℝ ↦ x i - x j) 2 P := (hL2 i).sub (hL2 j)
  have h0 : ∫ x, (x i - x j) ∂P = 0 := by
    rw [integral_sub ((hL2 i).integrable one_le_two) ((hL2 j).integrable one_le_two), hmean,
      hmean, sub_zero]
  rw [← variance_of_integral_eq_zero hsub.aemeasurable h0, variance_fun_sub (hL2 i) (hL2 j)]
  rw [hind.covariance_eq_zero (hL2 i) (hL2 j), hvar, hvar]
  norm_num

/-- The maximum of a standard Gaussian vector is integrable. -/
theorem integrable_iSup_pi_gaussianReal (ι : Type*) [Fintype ι] [Nonempty ι] :
    Integrable (fun x : ι → ℝ ↦ ⨆ i, x i) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have h : Integrable (fun x : ι → ℝ ↦ x) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    IsGaussian.integrable_id
  refine h.norm.mono' (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
  rw [← hi]
  exact norm_le_pi_norm x i

/-- The maximum of a sum of two functions of different variables is the sum of the maxima. -/
private theorem ciSup_mul_add_mul {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]
    {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (x : ι → ℝ) (y : κ → ℝ) :
    ⨆ p : ι × κ, (c * x p.1 + s * y p.2) = c * (⨆ i, x i) + s * ⨆ k, y k := by
  refine le_antisymm (ciSup_le fun p ↦ ?_) ?_
  · gcongr
    · exact le_ciSup (finite_range x).bddAbove p.1
    · exact le_ciSup (finite_range y).bddAbove p.2
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := y)
    rw [← hi, ← hk]
    exact le_ciSup (f := fun p : ι × κ ↦ c * x p.1 + s * y p.2) (finite_range _).bddAbove (i, k)

/-- The mean squared increments of a standard Gaussian vector. -/
private theorem integral_sq_sub_pi_gaussianReal_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    ∫ x : ι → ℝ, (x i - x j) ^ 2 ∂Measure.pi (fun _ ↦ gaussianReal 0 1) =
      if i = j then 0 else 2 := by
  split_ifs with h
  · simp [h]
  · exact integral_sq_sub_pi_gaussianReal h

/-- The mean of a linear combination of two functions of different variables. -/
private theorem integral_mul_fst_add_mul_snd {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure E} {Q : Measure F} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : E → ℝ}
    {g : F → ℝ} (hf : Integrable f P) (hg : Integrable g Q) (c s : ℝ) :
    ∫ z, (c * f z.1 + s * g z.2) ∂P.prod Q = c * ∫ x, f x ∂P + s * ∫ y, g y ∂Q := by
  rw [integral_add ((hf.comp_fst Q).const_mul c) ((hg.comp_snd P).const_mul s)]
  simp only [integral_const_mul, integral_fun_fst, integral_fun_snd, probReal_univ, one_smul]

/-- The increments of `c x_i + s y_k` are at most those of a family of independent variables, if
`c ^ 2 + s ^ 2 ≤ 1`. -/
private theorem integral_sq_increment_le {ι κ : Type*} [Fintype ι] [Fintype κ] {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 ≤ 1) (p q : ι × κ) :
    ∫ z : (ι → ℝ) × (κ → ℝ), (c * z.1 p.1 + s * z.2 p.2 - (c * z.1 q.1 + s * z.2 q.2)) ^ 2
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ∫ z : ι × κ → ℝ, (z p - z q) ^ 2 ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
  classical
  set P := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set Q := Measure.pi fun _ : κ ↦ gaussianReal 0 1
  have hPi (i : ι) := (memLp_eval_and_integral_eval_pi_gaussianReal i).1
  have hQi (i : κ) := (memLp_eval_and_integral_eval_pi_gaussianReal i).1
  have hP (i : ι) := (memLp_eval_and_integral_eval_pi_gaussianReal i).2
  have hU : MemLp (fun x : ι → ℝ ↦ x p.1 - x q.1) 2 P := (hPi _).sub (hPi _)
  have hV : MemLp (fun y : κ → ℝ ↦ y p.2 - y q.2) 2 Q := (hQi _).sub (hQi _)
  have hU0 : ∫ x, (x p.1 - x q.1) ∂P = 0 := by
    rw [integral_sub ((hPi _).integrable one_le_two) ((hPi _).integrable one_le_two), hP, hP,
      sub_zero]
  have hexp (z : (ι → ℝ) × (κ → ℝ)) :
      (c * z.1 p.1 + s * z.2 p.2 - (c * z.1 q.1 + s * z.2 q.2)) ^ 2 =
      c ^ 2 * (z.1 p.1 - z.1 q.1) ^ 2 + s ^ 2 * (z.2 p.2 - z.2 q.2) ^ 2 +
        2 * c * s * ((z.1 p.1 - z.1 q.1) * (z.2 p.2 - z.2 q.2)) := by
    ring
  have h1 := (hU.integrable_sq.comp_fst Q).const_mul (c ^ 2)
  have h2 := (hV.integrable_sq.comp_snd P).const_mul (s ^ 2)
  have h3 := ((hU.integrable one_le_two).mul_prod (hV.integrable one_le_two)).const_mul
    (2 * c * s)
  have h12 : Integrable (fun z : (ι → ℝ) × (κ → ℝ) ↦ c ^ 2 * (z.1 p.1 - z.1 q.1) ^ 2 +
      s ^ 2 * (z.2 p.2 - z.2 q.2) ^ 2) (P.prod Q) := h1.add h2
  simp only [hexp]
  rw [integral_add h12 h3,
    integral_mul_fst_add_mul_snd hU.integrable_sq hV.integrable_sq (c ^ 2) (s ^ 2),
    integral_const_mul,
    integral_prod_mul (fun x : ι → ℝ ↦ x p.1 - x q.1) (fun y : κ → ℝ ↦ y p.2 - y q.2)]
  simp only [hU0, P, Q, integral_sq_sub_pi_gaussianReal_eq_ite, zero_mul, mul_zero, add_zero,
    Prod.ext_iff]
  have := sq_nonneg c
  have := sq_nonneg s
  split_ifs <;> first | linarith | tauto

/-- **Comparison of the maximum of a product family with independent maxima**: for `c, s ≥ 0` with
`c ^ 2 + s ^ 2 ≤ 1`, the expected maximum of `|ι| |κ|` independent standard Gaussian variables is at
least `c` times the one of `|ι|` variables plus `s` times the one of `|κ|` variables. This is the
Sudakov–Fernique inequality for the process `c x_i + s y_k`. -/
theorem mul_integral_iSup_pi_gaussianReal_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 ≤ 1) :
    c * (∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) +
        s * (∫ x : κ → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ≤
      ∫ x : ι × κ → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
  set P := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set Q := Measure.pi fun _ : κ ↦ gaussianReal 0 1
  set R := Measure.pi fun _ : ι × κ ↦ gaussianReal 0 1
  let A (p : ι × κ) : (ι → ℝ) × (κ → ℝ) →L[ℝ] ℝ :=
    c • (ContinuousLinearMap.proj p.1).comp (ContinuousLinearMap.fst ℝ _ _) +
      s • (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.snd ℝ _ _)
  have hA (p : ι × κ) (z) : A p z = c * z.1 p.1 + s * z.2 p.2 := by simp [A]
  have hX : IsGaussianProcess (fun p z ↦ A p z) (P.prod Q) := isGaussianProcess_strongDual A
  have hY : IsGaussianProcess (fun (p : ι × κ) (z : ι × κ → ℝ) ↦ z p) R :=
    isGaussianProcess_strongDual (μ := R) fun p ↦ ContinuousLinearMap.proj (φ := fun _ ↦ ℝ) p
  have hP (i : ι) := (memLp_eval_and_integral_eval_pi_gaussianReal i).2
  have hQ (i : κ) := (memLp_eval_and_integral_eval_pi_gaussianReal i).2
  have hR (i : ι × κ) := (memLp_eval_and_integral_eval_pi_gaussianReal i).2
  have hPi (i : ι) := (memLp_eval_and_integral_eval_pi_gaussianReal i).1
  have hQi (i : κ) := (memLp_eval_and_integral_eval_pi_gaussianReal i).1
  have hX0 (p : ι × κ) : ∫ z, A p z ∂(P.prod Q) = 0 := by
    simp only [hA]
    rw [integral_mul_fst_add_mul_snd ((hPi p.1).integrable one_le_two)
      ((hQi p.2).integrable one_le_two), hP, hQ]
    simp only [mul_zero, add_zero]
  have key := hX.integral_sup'_le_of_canonicalDist_le hY hX0 hR (F := Finset.univ)
    Finset.univ_nonempty fun p _ q _ ↦ by
      rw [TauCeti.canonicalDist_def, TauCeti.canonicalDist_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [hA]
      exact integral_sq_increment_le hcs p q
  simp only [Finset.sup'_univ_eq_ciSup, hA, ciSup_mul_add_mul hc hs] at key
  rwa [integral_mul_fst_add_mul_snd (integrable_iSup_pi_gaussianReal ι)
    (integrable_iSup_pi_gaussianReal κ)] at key

private theorem log_eight_eq : Real.log 8 = 3 * Real.log 2 := by
  norm_num [← Real.log_rpow]

/-- A nondecreasing function `F` on `ℕ` with `F m + F n ≤ F (m n)` is at least `log n / 2` for
`n ≥ 3`, if this holds with a margin for `n = 3` and `n = 4`. -/
private theorem log_le_of_add_le_mul {F : ℕ → ℝ} (hmono : ∀ m n, 1 ≤ m → m ≤ n → F m ≤ F n)
    (hmul : ∀ m n, 1 ≤ m → 1 ≤ n → F m + F n ≤ F (m * n)) (h3 : Real.log 4 / 2 ≤ F 3)
    (h4 : Real.log 8 / 2 ≤ F 4) {n : ℕ} (hn : 3 ≤ n) : Real.log n / 2 ≤ F n := by
  have hlog {m : ℕ} (h : n ≤ m) : Real.log n ≤ Real.log m :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e4 := Real.log_four_eq
  rcases le_or_gt n 4 with h | h
  · have := hlog h
    push_cast at this
    linarith [hmono 3 n (by norm_num) hn]
  rcases le_or_gt n 8 with h' | h'
  · have := hlog h'
    push_cast at this
    linarith [hmono 4 n (by norm_num) h.le]
  rcases lt_or_ge n 16 with h'' | h''
  · have h16 : Real.log (16 : ℕ) = 4 * Real.log 2 := by
      norm_num [← Real.log_rpow]
    have := hlog h''.le
    linarith [hmul 3 3 (by norm_num) (by norm_num), hmono 9 n (by norm_num) h']
  have hpow (k : ℕ) : (k + 1 : ℝ) * F 4 ≤ F (4 ^ (k + 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hmul (4 ^ (k + 1)) 4 (Nat.one_le_pow _ _ (by norm_num)) (by norm_num)
      rw [pow_succ]
      push_cast
      linarith
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 4 n = k + 2 := Nat.exists_eq_add_of_le' <|
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h''
  have hlow : 4 ^ (k + 2) ≤ n := hk ▸ Nat.pow_log_le_self 4 (by omega)
  have hup : n ≤ 4 ^ (k + 3) := (hk ▸ Nat.lt_pow_succ_log_self (b := 4) (by norm_num) n).le
  have h1 := hlog hup
  rw [Nat.cast_pow, Real.log_pow] at h1
  push_cast at h1
  have h5 := (hpow (k + 1)).trans (hmono _ n (Nat.one_le_pow _ _ (by norm_num)) hlow)
  push_cast at h5
  have h6 : ((k : ℝ) + 2) * (Real.log 8 / 2) ≤ (k + 2) * F 4 := by gcongr
  rw [Real.log_four_eq] at h1
  rw [log_eight_eq] at h6
  have hk0 : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
  linarith

/-- The expected maximum of independent standard Gaussian variables is nonnegative. -/
theorem integral_iSup_pi_gaussianReal_nonneg (ι : Type*) [Fintype ι] [Nonempty ι] :
    0 ≤ ∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
  rw [integral_iSup_pi_gaussianReal]
  have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have := integral_nonneg (μ := gaussianReal 0 (1 / 2))
    fun x ↦ pow_nonneg (cdf_nonneg (gaussianReal 0 1) x) (Fintype.card ι - 2)
  have : (0 : ℝ) ≤ Fintype.card ι - 1 := by linarith
  positivity

/-- **The squared expected maximum of independent standard Gaussian variables is superadditive in
the logarithm of their number.** -/
theorem sq_integral_iSup_pi_gaussianReal_add_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι]
    [Nonempty κ] :
    (∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ^ 2 +
        (∫ x : κ → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ^ 2 ≤
      (∫ x : ι × κ → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ^ 2 := by
  have ha := integral_iSup_pi_gaussianReal_nonneg ι
  have hb := integral_iSup_pi_gaussianReal_nonneg κ
  have hab := integral_iSup_pi_gaussianReal_nonneg (ι × κ)
  set a := ∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)
  set b := ∫ x : κ → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)
  rcases (by positivity : 0 ≤ a ^ 2 + b ^ 2).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have hr := Real.sqrt_pos.2 h0
  have hr2 := Real.sq_sqrt h0.le
  have h := mul_integral_iSup_pi_gaussianReal_add_le (ι := ι) (κ := κ) (c := a / √(a ^ 2 + b ^ 2))
    (s := b / √(a ^ 2 + b ^ 2)) (by positivity) (by positivity)
    (by
      simp only [div_pow, hr2]
      rw [← add_div, div_self h0.ne'])
  refine (Real.sqrt_le_left hab).1 (le_trans (le_of_eq ?_) h)
  simp only [div_mul_eq_mul_div]
  rw [← add_div, eq_div_iff hr.ne', ← sq, hr2]
  ring

/-- The expected maximum of independent standard Gaussian variables is nondecreasing in their
number. -/
theorem integral_iSup_pi_gaussianReal_mono {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (e : ι ↪ κ) :
    ∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) ≤
      ∫ x : κ → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
  have hlaw : HasLaw (fun (x : κ → ℝ) i ↦ x (e i)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) :=
    hasLaw_pi_iff.2 ⟨(iIndepFun_pi (X := fun _ : κ ↦ id) fun _ ↦ aemeasurable_id).precomp
      e.injective, fun i ↦
        (measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) (e i)).hasLaw⟩
  have hint := (hlaw.integrable_comp_iff
    (integrable_iSup_pi_gaussianReal ι).aestronglyMeasurable).2 (integrable_iSup_pi_gaussianReal ι)
  rw [← hlaw.integral_comp (integrable_iSup_pi_gaussianReal ι).aestronglyMeasurable]
  exact integral_mono hint (integrable_iSup_pi_gaussianReal κ) fun x ↦
    ciSup_le fun i ↦ le_ciSup (finite_range x).bddAbove (e i)

/-- The case of three variables, where the mean is `3 / (2 √π)`. -/
private theorem log_four_div_two_le_sq_integral_iSup_pi_gaussianReal :
    Real.log 4 / 2 ≤ (∫ x : Fin 3 → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ^ 2 := by
  have hpos := Real.pi_pos
  simp only [integral_iSup_pi_gaussianReal, Fintype.card_fin]
  have h1 : ∫ x, cdf (gaussianReal 0 1) x ^ (3 - 2) ∂gaussianReal 0 (1 / 2) = 1 / 2 := by
    simpa using integral_cdf_gaussianReal_zero (1 / 2)
  have h2 : ((3 : ℕ) * ((3 : ℕ) - 1) / (2 * √Real.pi) * (1 / 2) : ℝ) ^ 2 =
      9 / 4 / Real.pi := by
    have := Real.sq_sqrt hpos.le
    have : √Real.pi ≠ 0 := by positivity
    field_simp
    norm_num
    linarith
  rw [h1, h2, Real.log_four_eq, le_div_iff₀ hpos]
  nlinarith [Real.log_two_lt_d9, Real.pi_lt_d2, Real.log_pos one_lt_two]

/-- The case of four variables. -/
private theorem log_eight_div_two_le_sq_integral_iSup_pi_gaussianReal :
    Real.log 8 / 2 ≤ (∫ x : Fin 4 → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ^ 2 := by
  have hpos := Real.pi_pos
  simp only [integral_iSup_pi_gaussianReal, Fintype.card_fin]
  set I := ∫ x, cdf (gaussianReal 0 1) x ^ (4 - 2) ∂gaussianReal 0 (1 / 2)
  have h1 : 1 / 4 + 1 / (6 * Real.pi) ≤ I := integral_cdf_gaussianReal_sq_ge
  have h0 : 3029 / 10000 ≤ I := by
    refine le_trans ?_ h1
    have : 1 / (6 * (3.15 : ℝ)) ≤ 1 / (6 * Real.pi) := by
      gcongr
      exact Real.pi_lt_d2.le
    norm_num at this ⊢
    linarith
  have h2 : ((4 : ℕ) * ((4 : ℕ) - 1) / (2 * √Real.pi) * I : ℝ) ^ 2 = 36 * I ^ 2 / Real.pi := by
    have hs := Real.sq_sqrt hpos.le
    have : √Real.pi ≠ 0 := by positivity
    field_simp
    norm_num
    linear_combination -144 * hs
  rw [h2, log_eight_eq, le_div_iff₀ hpos]
  have h3 : (3029 / 10000) ^ 2 ≤ I ^ 2 := by gcongr
  nlinarith [Real.log_two_lt_d9, Real.pi_lt_d2, Real.log_pos one_lt_two]

/-- The squared expected maximum of `n ≥ 3` independent standard Gaussian variables is at least
`log n / 2`. -/
private theorem log_div_two_le_sq_integral_iSup_pi_gaussianReal {n : ℕ} (hn : 3 ≤ n) :
    Real.log n / 2 ≤ (∫ x : Fin n → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ^ 2 := by
  refine log_le_of_add_le_mul (F := fun n ↦
    (∫ x : Fin n → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ^ 2) ?_ ?_
    log_four_div_two_le_sq_integral_iSup_pi_gaussianReal
    log_eight_div_two_le_sq_integral_iSup_pi_gaussianReal hn
  · intro m n hm hmn
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    exact pow_le_pow_left₀ (integral_iSup_pi_gaussianReal_nonneg _)
      (integral_iSup_pi_gaussianReal_mono (Fin.castLEEmb hmn)) 2
  · intro m n hm hn
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    refine sq_integral_iSup_pi_gaussianReal_add_sq_le.trans
      (pow_le_pow_left₀ (integral_iSup_pi_gaussianReal_nonneg _)
      (integral_iSup_pi_gaussianReal_mono finProdFinEquiv.toEmbedding) 2)

/-- **The expected maximum of `n ≥ 3` independent standard Gaussian variables is at least
`√(log n / 2)`.** This fails for `n = 2`, by
`ProbabilityTheory.integral_iSup_pi_gaussianReal_lt_of_card_eq_two`. -/
theorem sqrt_log_card_div_two_le_integral_iSup_pi_gaussianReal [Nonempty ι]
    (h : 3 ≤ Fintype.card ι) :
    √(Real.log (Fintype.card ι) / 2) ≤
      ∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
  have : NeZero (Fintype.card ι) := ⟨by omega⟩
  exact (Real.sqrt_le_left (integral_iSup_pi_gaussianReal_nonneg _)).2
    (log_div_two_le_sq_integral_iSup_pi_gaussianReal h) |>.trans
    (integral_iSup_pi_gaussianReal_mono (Fintype.equivFin ι).symm.toEmbedding)

/-- The expected maximum of two independent standard Gaussian variables is `1 / √π`. -/
theorem integral_iSup_pi_gaussianReal_of_card_eq_two [Nonempty ι] (h : Fintype.card ι = 2) :
    ∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) = (√Real.pi)⁻¹ := by
  rw [integral_iSup_pi_gaussianReal, h]
  norm_num
  ring

/-- The expected maximum of two independent standard Gaussian variables is less than `√(log 2 / 2)`.
-/
theorem integral_iSup_pi_gaussianReal_lt_of_card_eq_two [Nonempty ι] (h : Fintype.card ι = 2) :
    ∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) <
      √(Real.log (Fintype.card ι) / 2) := by
  rw [integral_iSup_pi_gaussianReal_of_card_eq_two h, h, ← Real.sqrt_inv]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [inv_lt_iff_one_lt_mul₀ Real.pi_pos]
  push_cast
  nlinarith [Real.log_two_gt_d9, Real.pi_gt_three]

/-- **The expected maximum of `n` independent standard Gaussian variables** is at least
`√(log n / (π log 2))` for every `n ≥ 1`. There is equality for `n = 1` and `n = 2`, so the constant
is the best possible one. -/
theorem sqrt_log_card_div_le_integral_iSup_pi_gaussianReal [Nonempty ι] :
    √(Real.log (Fintype.card ι) / (Real.pi * Real.log 2)) ≤
      ∫ x : ι → ℝ, ⨆ i, x i ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
  have h2 := Real.log_pos one_lt_two
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  rcases lt_or_ge 2 (Fintype.card ι) with h | h
  · refine le_trans (Real.sqrt_le_sqrt ?_)
      (sqrt_log_card_div_two_le_integral_iSup_pi_gaussianReal h)
    have : 2 ≤ Real.pi * Real.log 2 := by nlinarith [Real.log_two_gt_d9, Real.pi_gt_three]
    gcongr
  · interval_cases hc : Fintype.card ι
    · simpa using integral_iSup_pi_gaussianReal_nonneg ι
    · rw [integral_iSup_pi_gaussianReal_of_card_eq_two hc, Nat.cast_ofNat,
        div_mul_cancel_right₀ h2.ne', Real.sqrt_inv]

/-- A simpler form of the lower bound for the expected maximum: `1 / √(π log 2)` is larger than
`2 / 3`. -/
theorem two_div_three_mul_sqrt_log_le (n : ℕ) :
    2 / 3 * √(Real.log n) ≤ √(Real.log n / (Real.pi * Real.log 2)) := by
  have hn := Real.log_natCast_nonneg n
  have h2 := Real.log_pos one_lt_two
  have h : Real.pi * Real.log 2 ≤ 9 / 4 := by nlinarith [Real.log_two_lt_d9, Real.pi_lt_d2]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hn, le_div_iff₀ (by positivity)]
  nlinarith

/-- **The expected maximum of independent standard Gaussian variables**, with the best possible
constant, for variables on any probability space. -/
theorem iIndepFun.sqrt_log_card_div_le_integral_sup' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Nonempty ι] {X : ι → Ω → ℝ} (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    √(Real.log (Fintype.card ι) / (Real.pi * Real.log 2)) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  have h : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P :=
    hasLaw_pi_iff.2 ⟨hX, hlaw⟩
  simp only [Finset.sup'_univ_eq_ciSup]
  exact sqrt_log_card_div_le_integral_iSup_pi_gaussianReal.trans_eq
    (h.integral_comp (integrable_iSup_pi_gaussianReal ι).aestronglyMeasurable).symm

/-- **Sudakov's inequality with the best possible constant**: if the points of a finite set `F` have
mutual canonical distance at least `ε`, then `𝔼 max_F X ≥ ε √(log |F| / (2 π log 2))`. There is
equality for two points at distance `ε`. Tau Ceti's
`ProbabilityTheory.IsGaussianProcess.sudakov_minoration` has the constant `1 / 156`. -/
theorem IsGaussianProcess.mul_sqrt_log_card_div_le_integral_sup' {Ω T : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) {F : Finset T} (hF : F.Nonempty) {ε : ℝ}
    (hsep : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ε ≤ TauCeti.canonicalDist X P s t) :
    ε * √(Real.log F.card / (2 * Real.pi * Real.log 2)) ≤
      ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂P := by
  classical
  have : Nonempty F := hF.to_subtype
  set δ := max ε 0 / √2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ^ 2 * 2 = max ε 0 ^ 2 := by
    rw [hδ, div_pow, Real.sq_sqrt zero_le_two, div_mul_cancel₀ _ two_ne_zero]
  set R := Measure.pi fun _ : F ↦ gaussianReal 0 1
  have hY : IsGaussianProcess (fun (s : F) (z : F → ℝ) ↦ δ * z s) R :=
    isGaussianProcess_strongDual (μ := R) fun s ↦ δ • ContinuousLinearMap.proj (φ := fun _ ↦ ℝ) s
  have hY0 (s : F) : ∫ z, δ * z s ∂R = 0 := by
    rw [integral_const_mul, (memLp_eval_and_integral_eval_pi_gaussianReal s).2, mul_zero]
  have key := hY.integral_sup'_le_of_canonicalDist_le (hX.comp_right Subtype.val) hY0
    (fun s ↦ h0 s) (F := Finset.univ) Finset.univ_nonempty fun s _ t _ ↦ by
      have hsq (z : F → ℝ) : (δ * z s - δ * z t) ^ 2 = δ ^ 2 * (z s - z t) ^ 2 := by ring
      rw [TauCeti.canonicalDist_def]
      simp only [hsq]
      rw [integral_const_mul, integral_sq_sub_pi_gaussianReal_eq_ite]
      split_ifs with h
      · simpa using TauCeti.canonicalDist_nonneg ..
      · rw [hδ2, Real.sqrt_sq (le_max_right _ _)]
        have hst := hsep s s.property t t.property (Subtype.coe_injective.ne h)
        rw [TauCeti.canonicalDist_def] at hst
        rw [TauCeti.canonicalDist_def]
        exact max_le hst (Real.sqrt_nonneg _)
  have hsup (ω : Ω) : Finset.univ.sup' Finset.univ_nonempty (fun s : F ↦ X s ω) =
      F.sup' hF fun t ↦ X t ω := Finset.sup'_coe_sort hF fun t ↦ X t ω
  have hpull (z : F → ℝ) : ⨆ s, δ * z s = δ * ⨆ s, z s := (Real.mul_iSup_of_nonneg hδ0 z).symm
  simp only [Function.comp_apply, hsup] at key
  simp only [Finset.sup'_univ_eq_ciSup, hpull, integral_const_mul] at key
  refine le_trans ?_ key
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    sqrt_log_card_div_le_integral_iSup_pi_gaussianReal hδ0)
  have hs : √(Real.log F.card / (2 * Real.pi * Real.log 2)) =
      (√2)⁻¹ * √(Real.log F.card / (Real.pi * Real.log 2)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [Fintype.card_coe, hs, ← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_left ε 0) (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg _)

end ProbabilityTheory
