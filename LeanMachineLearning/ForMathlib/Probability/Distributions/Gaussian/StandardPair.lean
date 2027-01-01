/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance

/-!
# Two standard Gaussian variables with a given covariance

Let `X` and `Y` be centered jointly Gaussian variables with variance `1`, and let `r` be their
covariance. Then `(X, Y)` has the law of `(z, r z + √(1 - r²) z')` for independent standard Gaussian
variables `z` and `z'`. So the mean of every function of `X` and `Y` depends only on `r`.

## Main results

* `ProbabilityTheory.hasGaussianLaw_prodMk_mul_add_sqrt_mul`: the pair `(z, r z + √(1 - r²) z')`.
* `ProbabilityTheory.HasGaussianLaw.map_prodMk_eq_of_variance_eq_one`: the law of `(X, Y)`.
* `ProbabilityTheory.HasGaussianLaw.integral_comp_prodMk_eq`: the mean of a function of `(X, Y)`.
* `ProbabilityTheory.map_multivariateGaussian_fin_two_eq`: the bivariate Gaussian law with any two
  variances and any correlation.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ} {r : ℝ}

/-- The mean and the variance of a linear function of two jointly Gaussian variables. -/
private theorem HasGaussianLaw.integral_and_variance_map_prodMk
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂(P.map fun ω => (X ω, Y ω)) = L (1, 0) * P[X] + L (0, 1) * P[Y] ∧
      Var[L; P.map fun ω => (X ω, Y ω)] = L (1, 0) ^ 2 * Var[X; P] +
        2 * (L (1, 0) * (L (0, 1) * cov[X, Y; P])) + L (0, 1) ^ 2 * Var[Y; P] := by
  have := h.isProbabilityMeasure
  have hXm := h.fst.memLp_two
  have hYm := h.snd.memLp_two
  have hL (ω : Ω) : L (X ω, Y ω) = L (1, 0) * X ω + L (0, 1) * Y ω := by
    have e : ((X ω, Y ω) : ℝ × ℝ) = X ω • (1, 0) + Y ω • (0, 1) := by simp
    rw [e, map_add, map_smul, map_smul]
    rw [smul_eq_mul, smul_eq_mul, mul_comm (X ω), mul_comm (Y ω)]
  rw [integral_map h.aemeasurable (by fun_prop), variance_map (by fun_prop) h.aemeasurable]
  simp only [Function.comp_def, hL]
  constructor
  · rw [integral_add ((hXm.integrable one_le_two).const_mul _)
      ((hYm.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul]
  · rw [variance_fun_add (hXm.const_mul _) (hYm.const_mul _), variance_const_mul]
    rw [variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]

/-- The law of two jointly Gaussian variables depends only on the means and the
covariances. -/
theorem HasGaussianLaw.map_prodMk_eq_map_prodMk {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {X' Y' : Ω' → ℝ} (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (h' : HasGaussianLaw (fun ω => (X' ω, Y' ω)) P') (hX : P[X] = P'[X']) (hY : P[Y] = P'[Y'])
    (hXX : Var[X; P] = Var[X'; P']) (hXY : cov[X, Y; P] = cov[X', Y'; P'])
    (hYY : Var[Y; P] = Var[Y'; P']) :
    P.map (fun ω => (X ω, Y ω)) = P'.map fun ω => (X' ω, Y' ω) := by
  have := h.isGaussian_map
  have := h'.isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have h1 := h.integral_and_variance_map_prodMk L
  have h2 := h'.integral_and_variance_map_prodMk L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  simp only [integral_complex_ofReal, h1, h2, hX, hY, hXX, hXY, hYY]

/-- **The model of a standard Gaussian pair with the covariance `r`:** for independent standard
Gaussian variables `z` and `z'`, the variables `z` and `r z + √(1 - r²) z'` are jointly Gaussian and
centered, with variance `1` and covariance `r`. -/
theorem hasGaussianLaw_prodMk_mul_add_sqrt_mul (hr : r ∈ Set.Icc (-1) 1) :
    HasGaussianLaw (fun z : ℝ × ℝ => (z.1, r * z.1 + √(1 - r ^ 2) * z.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ z : ℝ × ℝ, r * z.1 + √(1 - r ^ 2) * z.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 ∧
      Var[fun z : ℝ × ℝ => r * z.1 + √(1 - r ^ 2) * z.2;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 ∧
      cov[fun z : ℝ × ℝ => z.1, fun z => r * z.1 + √(1 - r ^ 2) * z.2;
        (gaussianReal 0 1).prod (gaussianReal 0 1)] = r := by
  set γ := gaussianReal 0 1
  have hi : HasGaussianLaw (fun z : ℝ × ℝ => z) (γ.prod γ) :=
    ⟨aemeasurable_id, by rw [Measure.map_id']; infer_instance⟩
  have h1 : HasGaussianLaw (fun z : ℝ × ℝ => (z.1, r * z.1 + √(1 - r ^ 2) * z.2)) (γ.prod γ) :=
    hi.map ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (r • ContinuousLinearMap.fst ℝ ℝ ℝ + √(1 - r ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hid : MemLp (fun x : ℝ => x) 2 γ := memLp_id_gaussianReal 2
  have hfst : MemLp (fun z : ℝ × ℝ => z.1) 2 (γ.prod γ) := hid.comp_fst γ
  have hsnd : MemLp (fun z : ℝ × ℝ => z.2) 2 (γ.prod γ) := hid.comp_snd γ
  have hv : Var[fun x : ℝ => x; γ] = 1 := by simp [γ, variance_fun_id_gaussianReal]
  have hvf : Var[fun z : ℝ × ℝ => z.1; γ.prod γ] = 1 :=
    ((measurePreserving_fst (μ := γ) (ν := γ)).variance_fun_comp
      (f := fun x : ℝ => x) (by fun_prop)).trans hv
  have hvs : Var[fun z : ℝ × ℝ => z.2; γ.prod γ] = 1 :=
    ((measurePreserving_snd (μ := γ) (ν := γ)).variance_fun_comp
      (f := fun x : ℝ => x) (by fun_prop)).trans hv
  have hind : cov[fun z : ℝ × ℝ => z.1, fun z => z.2; γ.prod γ] = 0 :=
    (indepFun_prod (X := fun x : ℝ => x) (Y := fun x : ℝ => x) (by fun_prop)
      (by fun_prop)).covariance_eq_zero hfst hsnd
  have hs : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one r).2 (abs_le.2 hr)))
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [integral_add ((hfst.integrable one_le_two).const_mul _)
      ((hsnd.integrable one_le_two).const_mul _), integral_const_mul]
    rw [integral_const_mul,
      integral_fun_fst (fun x => x), integral_fun_snd (fun x => x)]
    simp [γ]
  · rw [variance_fun_add (hfst.const_mul _) (hsnd.const_mul _), variance_const_mul,
      variance_const_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right, hvf]
    rw [hvs, hind, hs]
    ring
  · refine (covariance_add_right (Y := fun z : ℝ × ℝ => r * z.1)
      (Z := fun z => √(1 - r ^ 2) * z.2) hfst (hfst.const_mul _) (hsnd.const_mul _)).trans ?_
    rw [covariance_const_mul_right, covariance_const_mul_right]
    rw [hind,
      covariance_self (by fun_prop), hvf]
    ring

/-- **The law of two centered jointly Gaussian variables with variance `1`** and covariance `r` is
the law of `(z, r z + √(1 - r²) z')` for independent standard Gaussian variables `z` and `z'`. -/
theorem HasGaussianLaw.map_prodMk_eq_of_variance_eq_one
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (hX : P[X] = 0) (hY : P[Y] = 0)
    (hXX : Var[X; P] = 1) (hYY : Var[Y; P] = 1) (hr : r ∈ Set.Icc (-1) 1)
    (hXY : cov[X, Y; P] = r) : P.map (fun ω => (X ω, Y ω)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z =>
        (z.1, r * z.1 + √(1 - r ^ 2) * z.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hasGaussianLaw_prodMk_mul_add_sqrt_mul hr
  refine h.map_prodMk_eq_map_prodMk h1 (hX.trans ?_) (hY.trans h2.symm) (hXX.trans ?_)
    (hXY.trans h4.symm) (hYY.trans h3.symm)
  · rw [integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) fun x => x]
    simp
  · simpa using ((measurePreserving_fst (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).variance_fun_comp (f := fun x : ℝ => x) (by fun_prop)).symm

/-- **The mean of a function of two standard Gaussian variables** depends only on their covariance
`𝔼 X Y`, which is in `[-1, 1]`. -/
theorem HasGaussianLaw.integral_comp_prodMk_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (hX : P[X] = 0) (hY : P[Y] = 0)
    (hXX : ∫ ω, X ω ^ 2 ∂P = 1) (hYY : ∫ ω, Y ω ^ 2 ∂P = 1) (hXY : ∫ ω, X ω * Y ω ∂P = r)
    {F : ℝ × ℝ → E} (hF : StronglyMeasurable F) :
    r ∈ Set.Icc (-1) 1 ∧ ∫ ω, F (X ω, Y ω) ∂P =
      ∫ z : ℝ × ℝ, F (z.1, r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have := h.isProbabilityMeasure
  have hXm := h.fst.memLp_two
  have hYm := h.snd.memLp_two
  have h1 : Var[X; P] = 1 := by
    rw [variance_of_integral_eq_zero h.fst.aemeasurable hX]; simpa using hXX
  have h2 : Var[Y; P] = 1 := by
    rw [variance_of_integral_eq_zero h.snd.aemeasurable hY]; simpa using hYY
  have h3 : cov[X, Y; P] = r := by
    rw [covariance_eq_sub hXm hYm, hX, zero_mul, sub_zero]; exact hXY
  have hr : r ∈ Set.Icc (-1) 1 := by
    have := abs_covariance_le_sqrt_variance_mul_sqrt_variance hXm hYm
    rw [h1, h2] at this
    rw [h3, Real.sqrt_one, one_mul] at this
    exact abs_le.1 this
  refine ⟨hr, ?_⟩
  rw [← integral_map (φ := fun ω => (X ω, Y ω)) h.aemeasurable hF.aestronglyMeasurable,
    h.map_prodMk_eq_of_variance_eq_one hX hY h1 h2 hr h3,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- **The bivariate Gaussian law with the standard deviations `a`, `b` and the correlation `r`** is
the law of `(a z, b (r z + √(1 - r²) z'))` for independent standard Gaussian variables `z` and
`z'`. -/
theorem map_multivariateGaussian_fin_two_eq (a b : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![a ^ 2, a * b * r; a * b * r, b ^ 2]).map (fun x => (x 0, x 1)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        fun z => (a * z.1, b * (r * z.1 + √(1 - r ^ 2) * z.2)) := by
  have h1 := Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one r).2 hr))
  set v : Fin 2 → Fin 2 → ℝ := ![![a, 0], ![b * r, b * √(1 - r ^ 2)]] with hv
  have hS : (!![a ^ 2, a * b * r; a * b * r, b ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => v i ⬝ᵥ v j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hv, dotProduct, Fin.sum_univ_two] <;> grind
  have hm : Measurable fun ξ : Fin 2 → ℝ => WithLp.toLp 2 fun i => v i ⬝ᵥ ξ :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => by
      simp only [dotProduct]
      fun_prop)
  rw [hS, ← map_toLp_dotProduct_pi_gaussianReal, Measure.map_map (by fun_prop) hm]
  rw [← ((measurePreserving_finTwoArrow (gaussianReal 0 1)).symm _).map_eq,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  congr 1
  ext z <;> simp [hv, dotProduct, Fin.sum_univ_two, mul_add, mul_assoc]

end ProbabilityTheory
