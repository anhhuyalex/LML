/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.Covariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition

/-!
# Correlated Gaussian pairs with equal variances

The mean of `f (Y 0) f (Y 1)` for a centered Gaussian pair depends on the covariance of the pair
like a Lipschitz function. When all the variables have the same variance, the constant is the mean
of `f'²` under the one-dimensional law (of `‖Df‖²` for the explicit
pair in an inner product space). This is sharper than
`ProbabilityTheory.abs_integral_comp_mul_comp_sub_le`, whose constant is a supremum.

## Main declarations

* `ProbabilityTheory.HasGaussianLaw.integral_comp_eq_integral_gaussianReal`: the mean of a function
  of a centered Gaussian variable of variance `w²`.
* `ProbabilityTheory.abs_integral_comp_mul_comp_sub_le_of_variance_eq`: two general pairs.
* `ProbabilityTheory.abs_integral_comp_mul_comp_sub_le_mul_integral_fderiv_sq`: an explicit pair
  against the diagonal pair.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Fin 2 → Ω → ℝ}

/-- A centered Gaussian variable `Z` of variance `w²` has the law of `w z`, for a standard Gaussian
variable `z`: `𝔼 φ (Z) = 𝔼 φ (w z)`. The sign of `w` is arbitrary. -/
theorem HasGaussianLaw.integral_comp_eq_integral_gaussianReal {Z : Ω → ℝ}
    (hZ : HasGaussianLaw Z P) (h0 : ∫ ω, Z ω ∂P = 0) {w : ℝ} (hv : ∫ ω, Z ω * Z ω ∂P = w ^ 2)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (Z ω) ∂P = ∫ z, φ (w * z) ∂gaussianReal 0 1 := by
  have hvar : Var[Z; P] = w ^ 2 := by
    rw [variance_of_integral_eq_zero hZ.aemeasurable h0, ← hv]
    simp only [sq]
  have h1 := hZ.map_eq_gaussianReal
  have h2 := gaussianReal_map_const_mul (μ := 0) (v := 1) w
  rw [h0, hvar] at h1
  rw [← integral_map hZ.aemeasurable hφ.aestronglyMeasurable,
    ← integral_map (φ := fun z => w * z) (by fun_prop) hφ.aestronglyMeasurable, h1, h2]
  congr 2
  · simp
  · ext
    simp [sq_nonneg]

/-- The partial derivatives of `(y₀, y₁) ↦ f y₀ f y₁` are bounded by `M₁ M₀`. -/
private theorem abs_fderiv_pair_mul_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) {M0 M1 : ℝ}
    (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1) (l : Fin 2) (y : Fin 2 → ℝ) :
    |fderiv ℝ (fun y : Fin 2 → ℝ => f (y 0) * f (y 1)) y (Pi.single l 1)| ≤ M1 * M0 := by
  rw [fderiv_pair_mul hf hf]
  split_ifs
  · exact abs_mul_le_mul_of_abs_le (h1 _) (h0 _)
  · rw [mul_comm]; exact abs_mul_le_mul_of_abs_le (h1 _) (h0 _)

/-- The second partial derivatives of `(y₀, y₁) ↦ f y₀ f y₁` are bounded by `M₂ M₀ + M₁²`. -/
private theorem abs_fderiv_fderiv_pair_mul_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M0 M1 M2 : ℝ}
    (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1) (h2 : ∀ x, |deriv (deriv f) x| ≤ M2)
    (k l : Fin 2) (y : Fin 2 → ℝ) :
    |fderiv ℝ (fun y => fderiv ℝ (fun y : Fin 2 → ℝ => f (y 0) * f (y 1)) y (Pi.single l 1)) y
      (Pi.single k 1)| ≤ M2 * M0 + M1 * M1 := by
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (h0 0)
  have hM2 : 0 ≤ M2 := (abs_nonneg _).trans (h2 0)
  have e1 (x y : ℝ) : |deriv (deriv f) x * f y| ≤ M2 * M0 + M1 * M1 :=
    (abs_mul_le_mul_of_abs_le (h2 _) (h0 _)).trans
      (le_add_of_nonneg_right (mul_self_nonneg M1))
  have e2 (x y : ℝ) : |deriv f x * deriv f y| ≤ M2 * M0 + M1 * M1 :=
    (abs_mul_le_mul_of_abs_le (h1 _) (h1 _)).trans (le_add_of_nonneg_left (by positivity))
  rw [fderiv_fderiv_pair_mul hf hf]
  split_ifs
  · exact e1 _ _
  · exact e2 _ _
  · exact e2 _ _
  · rw [mul_comm]; exact e1 _ _

/-- **The covariance of a function of two correlated Gaussian variables.** Let `(X 0, X 1)` and
`(Y 0, Y 1)` be independent centered Gaussian pairs, and let all four variables have the variance
`w²`. Then the means of `f (X 0) f (X 1)` and `f (Y 0) f (Y 1)` differ at most by the difference of
the covariances, times the mean of `f'²` under the common law. -/
theorem abs_integral_comp_mul_comp_sub_le_of_variance_eq
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {w : ℝ}
    (hXv : ∀ l, ∫ ω, X l ω * X l ω ∂P = w ^ 2) (hYv : ∀ l, ∫ ω, Y l ω * Y l ω ∂P = w ^ 2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M0 M1 M2 : ℝ} (h0' : ∀ x, |f x| ≤ M0)
    (h1 : ∀ x, |deriv f x| ≤ M1) (h2 : ∀ x, |deriv (deriv f) x| ≤ M2) :
    |∫ ω, f (Y 0 ω) * f (Y 1 ω) ∂P - ∫ ω, f (X 0 ω) * f (X 1 ω) ∂P| ≤
      |∫ ω, Y 0 ω * Y 1 ω ∂P - ∫ ω, X 0 ω * X 1 ω ∂P| *
        ∫ z, deriv f (w * z) ^ 2 ∂gaussianReal 0 1 := by
  have hd := fun s => hasDerivAt_integral_comp_trig hXY hX hY h0
    (F := fun y : Fin 2 → ℝ => f (y 0) * f (y 1)) (contDiff_pair_mul hf hf)
    (C₀ := M0 * M0) (c₀ := 0) (fun y => by
      simpa using abs_mul_le_mul_of_abs_le (h0' (y 0)) (h0' (y 1)))
    (D := fun _ => M1 * M0) (c₁ := 0) (fun l y => by
      simpa using abs_fderiv_pair_mul_le (hf.differentiable (by norm_num)) h0' h1 l y)
    (D2 := fun k l => M2 * M0 + M1 * M1) (c₂ := 0) (fun k l y => by
      simpa using abs_fderiv_fderiv_pair_mul_le hf h0' h1 h2 k l y) s
  set E := ∫ z, deriv f (w * z) ^ 2 ∂gaussianReal 0 1 with hE
  have hsymm (Z : Fin 2 → Ω → ℝ) : ∫ ω, Z 1 ω * Z 0 ω ∂P = ∫ ω, Z 0 ω * Z 1 ω ∂P := by
    simp only [mul_comm]
  have hP := hXY.isProbabilityMeasure
  -- the path has the variance `w²`
  have hZ (s : ℝ) (l : Fin 2) :
      ∫ ω, deriv f (Real.cos s * X l ω + Real.sin s * Y l ω) ^ 2 ∂P = E := by
    refine ((hXY.cos_sin_combination s).eval l).integral_comp_eq_integral_gaussianReal
      (integral_lincomb_eq_zero hX hY (fun l => (hXY.eval (Sum.inl l)).integrable)
        (fun l => (hXY.eval (Sum.inr l)).integrable) _ _ l) ?_
      ((measurable_deriv f).pow_const 2)
    rw [integral_lincomb_mul_lincomb (fun i => (hXY.eval i).memLp_two) h0, hXv, hYv]
    linear_combination w ^ 2 * Real.cos_sq_add_sin_sq s
  have hcross (s : ℝ) : |∫ ω, deriv f (Real.cos s * X 0 ω + Real.sin s * Y 0 ω) *
      deriv f (Real.cos s * X 1 ω + Real.sin s * Y 1 ω) ∂P| ≤ E := by
    have hm (l : Fin 2) :
        MemLp (fun ω => deriv f (Real.cos s * X l ω + Real.sin s * Y l ω)) 2 P :=
      .of_bound ((measurable_deriv f).comp_aemeasurable
        ((hXY.cos_sin_combination s).eval l).aemeasurable).aestronglyMeasurable
        M1 (.of_forall fun ω => h1 _)
    have h := abs_integral_mul_le_weighted_add (hm 0) (hm 1) one_pos
    rw [hZ, hZ] at h
    linarith
  have key := Real.abs_sub_le_half_of_abs_deriv_le
    (φ := fun s => ∫ ω, f (Real.cos s * X 0 ω + Real.sin s * Y 0 ω) *
      f (Real.cos s * X 1 ω + Real.sin s * Y 1 ω) ∂P)
    (K := 2 * (|∫ ω, Y 0 ω * Y 1 ω ∂P - ∫ ω, X 0 ω * X 1 ω ∂P| * E)) hd
    (fun s hs => by
      obtain ⟨hsin, hcos⟩ := Real.sin_nonneg_and_cos_nonneg_of_mem_Icc hs
      simp only [Fin.sum_univ_two, fderiv_fderiv_pair_mul hf hf, hXv, hYv, sub_self, zero_mul,
        ite_true, one_ne_zero, ite_false, zero_add, add_zero, hsymm, ← two_mul]
      simp only [abs_mul, abs_of_nonneg hsin, abs_of_nonneg hcos, abs_two]
      rw [mul_comm]
      gcongr
      exact hcross s)
  simp only [Real.cos_zero, Real.sin_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul,
    one_mul, zero_add, add_zero] at key
  linarith

/-- **The covariance estimate for a pair with a common part and an antisymmetric part**: the mean
of `f (h + s₁ y₁ + s₂ y₂) f (h + s₁ y₁ - s₂ y₂)` is compared with the mean of `f²`, for a
Lipschitz `f`. The covariance of the two arguments is `w² - 2 s₂²`. Both arguments have the law of
`h + w z`, so the difference is half the mean squared increment, which the Gaussian Poincaré
inequality bounds (`integral_sq_comp_add_sub_comp_sub_le`). -/
theorem abs_integral_comp_mul_comp_sub_le_mul_integral_fderiv_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (h : E) {s₁ s₂ w : ℝ}
    (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) :
    |∫ y : E × E, f (h + s₁ • y.1 + s₂ • y.2) * f (h + s₁ • y.1 - s₂ • y.2)
          ∂(stdGaussian E).prod (stdGaussian E) -
        ∫ z, f (h + w • z) ^ 2 ∂stdGaussian E| ≤
      2 * s₂ ^ 2 * ∫ z, ‖fderiv ℝ f (h + w • z)‖ ^ 2 ∂stdGaussian E := by
  set γ := stdGaussian E with hγ
  set g : E → ℝ := fun x => f (h + x) with hg
  have hgK : LipschitzWith K g := by
    simpa [hg, Function.comp_def] using hf.comp (IsometryEquiv.addLeft h).isometry.lipschitzWith
  have hlaw {c : ℝ} (hc : c ^ 2 = s₂ ^ 2) :
      (γ.prod γ).map (fun y => s₁ • y.1 + c • y.2) = γ.map (w • ·) :=
    map_smul_add_smul_prod_stdGaussian (by rw [hc, hw])
  have hgw : MemLp g 2 (γ.map (w • ·)) := by
    have hid : MemLp id 2 (γ.map (w • ·)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
        (IsGaussian.memLp_two_id.const_smul w)
    have h0 := hgK.sub (LipschitzWith.const (g 0))
    exact ((h0.comp_memLp (sub_self _) hid).add (memLp_const (g 0))).ae_eq
      (.of_forall fun x => sub_add_cancel _ _)
  have hcomp {c : ℝ} (hc : c ^ 2 = s₂ ^ 2) {φ : E → ℝ} (hφ : Measurable φ) :
      ∫ y, φ (s₁ • y.1 + c • y.2) ∂(γ.prod γ) = ∫ z, φ (w • z) ∂γ := by
    rw [← integral_map (φ := fun y : E × E => s₁ • y.1 + c • y.2) (by fun_prop)
      hφ.aestronglyMeasurable, hlaw hc, integral_map (by fun_prop) hφ.aestronglyMeasurable]
  have hL {c : ℝ} (hc : c ^ 2 = s₂ ^ 2) :
      MemLp (fun y : E × E => g (s₁ • y.1 + c • y.2)) 2 (γ.prod γ) :=
    (hlaw hc ▸ hgw).comp_of_map (by fun_prop)
  have hinc := integral_sq_comp_add_sub_comp_sub_le hgK s₁ s₂
  rw [← hγ, hcomp rfl ((measurable_fderiv ℝ g).norm.pow_const 2)] at hinc
  have hA := hL (c := s₂) rfl
  have hB := hL (c := -s₂) (neg_sq s₂)
  simp only [neg_smul, ← sub_eq_add_neg] at hB
  have hAB : Integrable (fun y : E × E => g (s₁ • y.1 + s₂ • y.2) * g (s₁ • y.1 - s₂ • y.2))
      (γ.prod γ) := hA.integrable_mul hB
  have hexp : ∫ y, (g (s₁ • y.1 + s₂ • y.2) - g (s₁ • y.1 - s₂ • y.2)) ^ 2 ∂(γ.prod γ) =
      2 * ∫ z, g (w • z) ^ 2 ∂γ -
        2 * ∫ y, g (s₁ • y.1 + s₂ • y.2) * g (s₁ • y.1 - s₂ • y.2) ∂(γ.prod γ) := by
    have hm : Measurable fun x => g x ^ 2 := hgK.continuous.measurable.pow_const 2
    have h1 := hcomp (c := s₂) rfl hm
    have h2 := hcomp (c := -s₂) (neg_sq s₂) hm
    simp only [neg_smul, ← sub_eq_add_neg] at h2
    simp only [sub_sq, mul_assoc]
    rw [integral_add, integral_sub, integral_const_mul, h1, h2]
    · ring
    exacts [hA.integrable_sq, hAB.const_mul 2, hA.integrable_sq.sub (hAB.const_mul 2),
      hB.integrable_sq]
  have h0 := integral_nonneg (μ := γ.prod γ)
    (f := fun y => (g (s₁ • y.1 + s₂ • y.2) - g (s₁ • y.1 - s₂ • y.2)) ^ 2) fun _ => sq_nonneg _
  have hd : fderiv ℝ g = fun x => fderiv ℝ f (h + x) := funext fun _ => fderiv_comp_add_left h
  rw [hd, hexp] at hinc
  rw [hexp] at h0
  simp only [hg, ← add_assoc, ← add_sub_assoc] at hinc h0
  rw [abs_of_nonpos (by linarith)]
  linarith

end ProbabilityTheory
