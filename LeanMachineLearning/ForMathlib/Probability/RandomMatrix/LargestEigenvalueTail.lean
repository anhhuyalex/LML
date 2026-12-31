/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Probability.PointProcess.ParticleCount
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Measure
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.PolynomialMoments
import LeanMachineLearning.ForMathlib.Probability.PointProcess.MeanParticleCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Determinantal.LinearStatistic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues

/-!
# The upper tail of the largest eigenvalue of the Gaussian unitary ensemble

The eigenvalues `λ i` of the Gaussian unitary ensemble of size `n`, normalized so that the bulk is
`[-2, 2]`, satisfy `P(max λ ≥ 2 (1 + t)) ≤ exp (-n t^(3/2)) / (2 √t)` for every `t > 0` and every
`n`. The deviations above the edge are therefore of order at most `n^(-2/3)`, whereas Gaussian
concentration only gives `n^(-1/2)` around the mean.

The mean number of eigenvalues in a set is a sum of Gaussian integrals of squared Hermite
polynomials. Hypercontractivity bounds each of them by a power of the Gaussian measure of the set.

## Main results

* `ProbabilityTheory.integral_sum_orderedEigenvalues_gueMeasure`: the mean of a linear statistic.
* `ProbabilityTheory.integral_particleCount_gueMeasure_le`: the mean number of eigenvalues in a set.
* `ProbabilityTheory.measureReal_gueMeasure_exists_le_orderedEigenvalues_le`: the tail bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 5.25 and Theorem 5.22. The matrix there is half of the matrix here, and `t ≤ 1` is
  assumed there.
* M. Ledoux, *A remark on hypercontractivity and tail inequalities for the largest eigenvalues of
  random matrices*, Séminaire de Probabilités XXXVII (2003).
-/

public section

open MeasureTheory Polynomial Real Set TauCeti TauCeti.Probability
open scoped ENNReal Nat

namespace ProbabilityTheory

/-- The squared Hermite function of the ensemble of size `n` is the density of the standard
Gaussian law, rescaled by `√n` and weighted by the squared normalized Hermite polynomial. -/
private theorem hermiteEnsembleFunction_sq (n k : ℕ) (x : ℝ) :
    hermiteEnsembleFunction n k x ^ 2 =
      √n * ((k ! : ℝ)⁻¹ * (gaussianPDFReal 0 1 (√n * x) * aeval (√n * x) (hermite k) ^ 2)) := by
  have hexp : rexp (-(n * x ^ 2 / 4)) ^ 2 = rexp (-(√n * x) ^ 2 / 2) := by
    rw [← exp_natCast_mul, mul_pow, sq_sqrt n.cast_nonneg]
    ring_nf
  have hconst : (√(√(n / 2)) / √(k ! * √π)) ^ 2 = √n * ((k ! : ℝ)⁻¹ * (√(2 * π))⁻¹) := by
    rw [div_pow, sq_sqrt (sqrt_nonneg _), sq_sqrt (by positivity)]
    rw [sqrt_div n.cast_nonneg, sqrt_mul zero_le_two]
    field_simp
  simp only [hermiteEnsembleFunction_eq, mul_pow _ _ 2, hexp, hconst, gaussianPDFReal_def,
    NNReal.coe_one, mul_one, sub_zero]
  ring

/-- The eigenvalues, seen as a measurable function of the matrix. -/
private theorem measurable_orderedEigenvalues_complex (n : ℕ) :
    Measurable (selfAdjoint.orderedEigenvalues :
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) → Fin n → ℝ) :=
  selfAdjoint.continuous_orderedEigenvalues.measurable

/-- A linear statistic does not depend on the order of the eigenvalues, so its mean is the mean
under the exchangeable law. -/
private theorem integral_sum_orderedEigenvalues_eq_hermiteBetaEnsemble (n : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ H, ∑ i, f (selfAdjoint.orderedEigenvalues H i) ∂gueMeasure n =
      ∫ x : Fin n → ℝ, ∑ i, f (x i) ∂hermiteBetaEnsemble 2 n := by
  have hF : Measurable fun x : Fin n → ℝ ↦ ∑ i, f (x i) := by fun_prop
  have h1 := integral_map (μ := gueMeasure n)
    (hF.comp (measurable_orderedEigenvalues_complex n)).aemeasurable aestronglyMeasurable_id
  have h2 := integral_map (μ := hermiteBetaEnsemble 2 n) hF.aemeasurable aestronglyMeasurable_id
  rw [map_comp_orderedEigenvalues_gueMeasure hF fun σ x ↦ Equiv.sum_comp σ fun i ↦ f (x i)] at h1
  exact h1.symm.trans h2

/-- **The mean of a linear statistic of the eigenvalues of the Gaussian unitary ensemble** is a sum
of Gaussian integrals against the squared normalized Hermite polynomials. -/
theorem integral_sum_orderedEigenvalues_gueMeasure (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hint : ∀ k < n, Integrable (fun y ↦ aeval y (hermite k) ^ 2 * f (y / √n))
      (gaussianReal 0 1)) :
    ∫ H, ∑ i, f (selfAdjoint.orderedEigenvalues H i) ∂gueMeasure n =
      ∑ k ∈ Finset.range n,
        (k ! : ℝ)⁻¹ * ∫ y, aeval y (hermite k) ^ 2 * f (y / √n) ∂gaussianReal 0 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : √(n : ℝ) ≠ 0 := by positivity
  let g (k : ℕ) (y : ℝ) : ℝ := gaussianPDFReal 0 1 y * (aeval y (hermite k) ^ 2 * f (y / √n))
  have hg (k : ℕ) (hk : k < n) : Integrable (g k) := by
    have h := hint k hk
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
    simpa only [toReal_gaussianPDF, smul_eq_mul] using h
  have hsq (k : ℕ) (x : ℝ) : hermiteEnsembleFunction n k x ^ 2 * f x =
      √n * ((k ! : ℝ)⁻¹ * g k (√n * x)) := by
    simp only [g, hermiteEnsembleFunction_sq, mul_div_cancel_left₀ x hn']
    ring
  have hker (x : ℝ) : RCLike.re (finiteRankKernel
      (fun k : Fin n ↦ hermiteEnsembleFunction n k) x x) • f x =
      ∑ k ∈ Finset.range n, hermiteEnsembleFunction n k x ^ 2 * f x := by
    rw [← hermiteKernel_def, hermiteKernel_eq_sum]
    simp only [RCLike.re_to_real, smul_eq_mul, Finset.sum_mul, sq]
  have hi (k : ℕ) (hk : k ∈ Finset.range n) :
      Integrable fun x ↦ hermiteEnsembleFunction n k x ^ 2 * f x := by
    simp only [hsq]
    exact (((integrable_comp_mul_left_iff _ hn').2 (hg k (Finset.mem_range.1 hk))).const_mul
      _).const_mul _
  calc ∫ H, ∑ i, f (selfAdjoint.orderedEigenvalues H i) ∂gueMeasure n
      = ∫ x : Fin n → ℝ, ∑ i, f (x i) ∂hermiteBetaEnsemble 2 n :=
        integral_sum_orderedEigenvalues_eq_hermiteBetaEnsemble n hf
    _ = ∑ k ∈ Finset.range n, ∫ x, hermiteEnsembleFunction n k x ^ 2 * f x := by
        rw [hermiteBetaEnsemble_two_eq_determinantalEnsemble,
          integral_sum_apply_determinantalEnsemble
            (fun k : Fin n ↦ memLp_two_hermiteEnsembleFunction n k)
            integral_hermiteEnsembleFunction_mul_star_hermiteEnsembleFunction
            (by simpa only [hker] using integrable_finsetSum _ hi)]
        simp only [hker]
        exact integral_finsetSum _ hi
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [hsq]
        rw [integral_const_mul, integral_const_mul, Measure.integral_comp_mul_left (g k),
          integral_gaussianReal_eq_integral_smul one_ne_zero]
        simp only [g, smul_eq_mul, abs_inv, abs_of_nonneg (sqrt_nonneg _)]
        field_simp

/-- The part of the second moment of a Hermite polynomial that lies in a set `B` is at most
`(2 r - 1)^k` times a power of the Gaussian measure of `B`. -/
private theorem setIntegral_hermite_sq_le {r : ℝ} (hr : 1 ≤ r) (k : ℕ) (B : Set ℝ) :
    ∫ y in B, aeval y (hermite k) ^ 2 ∂gaussianReal 0 1 ≤
      (k ! : ℝ) * ((2 * r - 1) ^ k * (gaussianReal 0 1).real B ^ (1 - 1 / r)) := by
  let p : ℝ[X] := (hermite k).map (Int.castRingHom ℝ)
  have hp (y : ℝ) : p.eval y = aeval y (hermite k) := by simp [p, eval_map, aeval_def]
  have hdeg : p.natDegree ≤ k := natDegree_map_le.trans natDegree_hermite.le
  have hmem : MemLp (fun y ↦ p.eval y) 2 (gaussianReal 0 1) :=
    memLp_eval_gaussianReal 0 1 p (by simp)
  have h := (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).eLpNorm_eval_restrict_le
    (q := 2 * r) (by linarith) p hdeg B
  simp only [id_eq] at h
  have hr' : 0 ≤ 2 * r - 1 := by linarith
  have hnorm : ∫ y, ‖p.eval y‖ ^ 2 ∂gaussianReal 0 1 = k ! := by
    simp only [norm_eq_abs, sq_abs, hp]
    simp only [sq]
    rw [integral_hermite_mul_hermite_gaussianReal, ite_eq_left rfl]
  have he : 0 ≤ 1 / 2 - 1 / (2 * r) :=
    sub_nonneg.2 (one_div_le_one_div_of_le two_pos (by linarith))
  rw [(hmem.restrict B).eLpNorm_two_eq_ofReal_sqrt_integral,
    hmem.eLpNorm_two_eq_ofReal_sqrt_integral, hnorm, ← ofReal_measureReal] at h
  rw [ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg he, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  have hk : ((2 * r - 1) ^ ((k : ℝ) / 2)) ^ 2 = (2 * r - 1) ^ k := by
    rw [← rpow_mul_natCast hr', ← rpow_natCast]
    congr 1
    push_cast
    ring
  have hB : ((gaussianReal 0 1).real B ^ (1 / 2 - 1 / (2 * r))) ^ 2 =
      (gaussianReal 0 1).real B ^ (1 - 1 / r) := by
    rw [← rpow_mul_natCast measureReal_nonneg]
    congr 1
    push_cast
    field_simp
  simp only [mul_pow, hk, hB, sq_sqrt (Nat.cast_nonneg _), norm_eq_abs, sq_abs, hp] at hsq
  rw [sq_sqrt (integral_nonneg fun _ ↦ by positivity)] at hsq
  linarith

/-- **The mean number of eigenvalues of the Gaussian unitary ensemble in a set.** It is at most
`(2 r - 1)^n / (2 r - 2)` times the power `1 - 1 / r` of the Gaussian measure of the set rescaled
by `√n`, for every `r > 1`. -/
theorem integral_particleCount_gueMeasure_le (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) {r : ℝ}
    (hr : 1 < r) :
    ∫ H, (particleCount (selfAdjoint.orderedEigenvalues H) B : ℝ) ∂gueMeasure n ≤
      (2 * r - 1) ^ n / (2 * r - 2) *
        (gaussianReal 0 1).real ((· / √n) ⁻¹' B) ^ (1 - 1 / r) := by
  have hB' : MeasurableSet ((· / √n) ⁻¹' B) := (measurable_id.div_const _) hB
  have hprod (k : ℕ) (y : ℝ) : aeval y (hermite k) ^ 2 * B.indicator (1 : ℝ → ℝ) (y / √n) =
      ((· / √n) ⁻¹' B).indicator (fun y ↦ aeval y (hermite k) ^ 2) y := by
    classical
    simp only [indicator_apply, mem_preimage, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hsq (k : ℕ) : Integrable (fun y ↦ aeval y (hermite k) ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_eval_gaussianReal 0 1 ((hermite k).map (Int.castRingHom ℝ))
      (p := 2) (by simp)).integrable_sq
    simpa [eval_map, aeval_def] using h
  have hcount (H : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
      (particleCount (selfAdjoint.orderedEigenvalues H) B : ℝ) =
        ∑ i, B.indicator (1 : ℝ → ℝ) (selfAdjoint.orderedEigenvalues H i) := by
    classical
    rw [particleCount_eq_sum_indicator, Nat.cast_sum]
    simp only [indicator_apply, Pi.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [hcount]
  rw [integral_sum_orderedEigenvalues_gueMeasure n (measurable_one.indicator hB) fun k _ ↦ by
    simpa only [hprod] using (hsq k).indicator hB']
  simp only [hprod, integral_indicator hB']
  calc ∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹ *
        ∫ y in (· / √n) ⁻¹' B, aeval y (hermite k) ^ 2 ∂gaussianReal 0 1
      ≤ ∑ k ∈ Finset.range n, (2 * r - 1) ^ k *
          (gaussianReal 0 1).real ((· / √n) ⁻¹' B) ^ (1 - 1 / r) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [inv_mul_le_iff₀ (by positivity)]
        exact setIntegral_hermite_sq_le hr.le k _
    _ ≤ _ := by
        rw [← Finset.sum_mul, geom_sum_eq (by linarith), show 2 * r - 1 - 1 = 2 * r - 2 by ring]
        gcongr
        · linarith
        · exact sub_le_self _ zero_le_one

/-- The elementary inequality that turns the choice `r = 1 + s` into the exponent `s³`. -/
private theorem log_one_add_two_mul_add_pow_le {s : ℝ} (hs : 0 ≤ s) :
    log (1 + 2 * s) + s ^ 3 ≤ 2 * (1 + s ^ 2) ^ 2 * (1 - 1 / (1 + s)) := by
  have h1 : 0 < 1 + 2 * s := by positivity
  have h := self_le_sinh_iff.2 (log_nonneg (by linarith : 1 ≤ 1 + 2 * s))
  rw [sinh_log h1] at h
  refine (add_le_add_left h _).trans ?_
  rw [← sub_nonneg]
  have : 2 * (1 + s ^ 2) ^ 2 * (1 - 1 / (1 + s)) - ((1 + 2 * s - (1 + 2 * s)⁻¹) / 2 + s ^ 3) =
      s ^ 3 * (1 + 5 * s + 4 * s ^ 3) / ((1 + s) * (1 + 2 * s)) := by
    field_simp
    ring
  rw [this]
  positivity

/-- **The upper tail of the largest eigenvalue of the Gaussian unitary ensemble.** The probability
that some eigenvalue is at least `2 (1 + t)` is at most `exp (-n t^(3/2)) / (2 √t)`, for every
`t > 0` and every size `n`. -/
theorem measureReal_gueMeasure_exists_le_orderedEigenvalues_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (gueMeasure n).real {H | ∃ i, 2 * (1 + t) ≤ selfAdjoint.orderedEigenvalues H i} ≤
      rexp (-(n * t ^ (3 / 2 : ℝ))) / (2 * √t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < √t := sqrt_pos.2 ht
  have hn' : 0 < √(n : ℝ) := by positivity
  refine ((measureReal_exists_mem_le_integral_particleCount
    (measurable_orderedEigenvalues_complex n).aemeasurable measurableSet_Ici).trans
    (integral_particleCount_gueMeasure_le n measurableSet_Ici (lt_add_of_pos_right 1 hs))).trans ?_
  have hpre : (· / √(n : ℝ)) ⁻¹' Ici (2 * (1 + t)) = Ici (2 * (1 + t) * √n) := by
    ext y
    exact le_div_iff₀ hn'
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have htail : (gaussianReal 0 1).real (Ici (2 * (1 + t) * √n)) ≤
      rexp (-(2 * n * (1 + t) ^ 2)) := by
    have h := one_sub_cdf_gaussianReal_le_exp_div_two (r := 2 * (1 + t) * √n) (by positivity)
    rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
      measureReal_congr Ioi_ae_eq_Ici] at h
    refine h.trans ((half_le_self (exp_nonneg _)).trans_eq (congrArg rexp ?_))
    rw [mul_pow, sq_sqrt n.cast_nonneg]
    ring
  have hlog := log_one_add_two_mul_add_pow_le hs.le
  rw [sq_sqrt ht.le] at hlog
  have hpow : √t ^ 3 = t ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast ht.le]
    norm_num
  have hexp0 : 0 ≤ 1 - 1 / (1 + √t) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  rw [hpre, show 2 * (1 + √t) - 1 = 1 + 2 * √t by ring, show 2 * (1 + √t) - 2 = 2 * √t by ring,
    div_mul_eq_mul_div]
  gcongr
  calc (1 + 2 * √t) ^ n * (gaussianReal 0 1).real (Ici (2 * (1 + t) * √n)) ^ (1 - 1 / (1 + √t))
      ≤ (1 + 2 * √t) ^ n * rexp (-(2 * n * (1 + t) ^ 2)) ^ (1 - 1 / (1 + √t)) := by gcongr
    _ = rexp (n * (log (1 + 2 * √t) - 2 * (1 + t) ^ 2 * (1 - 1 / (1 + √t)))) := by
        have hexp : (1 + 2 * √t) ^ n = rexp (n * log (1 + 2 * √t)) := by
          rw [exp_natCast_mul, exp_log (by positivity)]
        rw [hexp, ← exp_mul, ← exp_add]
        ring_nf
    _ ≤ rexp (-(n * t ^ (3 / 2 : ℝ))) := by
        rw [← mul_neg]
        gcongr
        linarith

end ProbabilityTheory
