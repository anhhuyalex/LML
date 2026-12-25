/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.Covariance

/-!
# Correlated Gaussian pairs with equal variances

The mean of `f (Y 0) f (Y 1)` for a centered Gaussian pair depends on the covariance of the pair
like a Lipschitz function. When all the variables have the same variance, the constant is the mean
of `f'²` under the one-dimensional law. This is sharper than
`ProbabilityTheory.abs_integral_comp_mul_comp_sub_le`, whose constant is a supremum.

## Main declarations

* `ProbabilityTheory.HasGaussianLaw.integral_comp_eq_integral_gaussianReal`: the mean of a function
  of a centered Gaussian variable of variance `w²`.
* `ProbabilityTheory.abs_integral_comp_mul_comp_sub_le_of_variance_eq`: two general pairs.
* `ProbabilityTheory.abs_integral_comp_mul_comp_sub_le_mul_integral_deriv_sq`: an explicit pair
  against the diagonal pair.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix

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

/-- The mean of a linear combination of two independent standard Gaussian variables is `0`, and the
covariance of two such combinations is the inner product of the coefficients. -/
private theorem integral_lincomb_prod_gaussianReal (a b c d : ℝ) :
    ∫ q : ℝ × ℝ, (a * q.1 + b * q.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 ∧
      ∫ q : ℝ × ℝ, (a * q.1 + b * q.2) * (c * q.1 + d * q.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = a * c + b * d := by
  have hm (c : ℝ) : MemLp (fun x : ℝ => c * x) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).const_mul c
  have h0 (c : ℝ) : ∫ x, c * x ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hsq (c d : ℝ) : ∫ x, c * x * (d * x) ∂gaussianReal 0 1 = c * d := by
    have e (x : ℝ) : c * x * (d * x) = c * d * x ^ 2 := by ring
    simp only [e, integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one]
  constructor
  · rw [integral_add_prod ((hm _).integrable one_le_two) ((hm _).integrable one_le_two), h0, h0,
      add_zero]
  · rw [integral_add_mul_add_prod (hm _) (hm _) (hm _) (hm _) (h0 _) (h0 _), hsq, hsq]

/-- The covariance estimate for a pair with a common part and an antisymmetric part: the mean of
`f (h + s₁ y₁ + s₂ y₂) f (h + s₁ y₁ - s₂ y₂)` is compared with the mean of `f²`. The covariance of
the two arguments is `w² - 2 s₂²`. -/
theorem abs_integral_comp_mul_comp_sub_le_mul_integral_deriv_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M0 M1 M2 : ℝ} (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1)
    (h2 : ∀ x, |deriv (deriv f) x| ≤ M2) (h : ℝ) {s₁ s₂ w : ℝ} (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) :
    |∫ y : ℝ × ℝ, f (h + s₁ * y.1 + s₂ * y.2) * f (h + s₁ * y.1 - s₂ * y.2)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) -
        ∫ z, f (h + w * z) ^ 2 ∂gaussianReal 0 1| ≤
      2 * s₂ ^ 2 * ∫ z, deriv f (h + w * z) ^ 2 ∂gaussianReal 0 1 := by
  set γ := gaussianReal 0 1 with hγ
  let X : Fin 2 → (ℝ × ℝ) × ℝ → ℝ := fun _ p => w * p.2
  let Y : Fin 2 → (ℝ × ℝ) × ℝ → ℝ := fun l p => s₁ * p.1.1 + (if l = 0 then s₂ else -s₂) * p.1.2
  let L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ := .fst ℝ (ℝ × ℝ) ℝ
  have hXY : HasGaussianLaw (fun p s => Sum.elim X Y s p) ((γ.prod γ).prod γ) := by
    have h3 := (IsGaussian.hasGaussianLaw_id (μ := (γ.prod γ).prod γ)).map_fun
      (ContinuousLinearMap.pi (Sum.elim (fun _ : Fin 2 => w • .snd ℝ (ℝ × ℝ) ℝ)
        fun l : Fin 2 => s₁ • (.comp (.fst ℝ ℝ ℝ) L) +
          (if l = 0 then s₂ else -s₂) • (.comp (.snd ℝ ℝ ℝ) L)))
    refine h3.congr (.of_forall fun p => ?_)
    ext (l | l) <;> rfl
  have hYY (c d : ℝ) : ∫ p : (ℝ × ℝ) × ℝ, (s₁ * p.1.1 + c * p.1.2) * (s₁ * p.1.1 + d * p.1.2)
      ∂((γ.prod γ).prod γ) = s₁ * s₁ + c * d := by
    rw [integral_fun_fst (fun q : ℝ × ℝ => (s₁ * q.1 + c * q.2) * (s₁ * q.1 + d * q.2)),
      (integral_lincomb_prod_gaussianReal _ _ _ _).2, probReal_univ, one_smul]
  have hY0 (c : ℝ) : ∫ q : ℝ × ℝ, (s₁ * q.1 + c * q.2) ∂(γ.prod γ) = 0 :=
    (integral_lincomb_prod_gaussianReal _ _ 0 0).1
  have hXX (l k : Fin 2) : ∫ p, X l p * X k p ∂((γ.prod γ).prod γ) = w ^ 2 := by
    simp only [X, mul_mul_mul_comm w, integral_const_mul]
    rw [integral_fun_snd (fun x : ℝ => x * x)]
    simp only [probReal_univ, one_smul, ← sq, hγ, integral_sq_gaussianReal_zero_one, mul_one]
  have hd : deriv (fun x => f (h + x)) = (deriv f <| h + ·) := funext (deriv_comp_const_add f h)
  have key := abs_integral_comp_mul_comp_sub_le_of_variance_eq hXY
    (fun l => by
      simp only [X, integral_const_mul]
      rw [integral_fun_snd fun x : ℝ => x, integral_id_gaussianReal, smul_zero, mul_zero])
    (fun l => by
      simp only [Y]
      rw [integral_fun_fst (fun q : ℝ × ℝ => s₁ * q.1 + (if l = 0 then s₂ else -s₂) * q.2), hY0,
        smul_zero])
    (fun l k => by
      simp only [X, Y, mul_comm (w * _)]
      rw [integral_prod_mul (fun q : ℝ × ℝ => s₁ * q.1 + (if k = 0 then s₂ else -s₂) * q.2)
        fun x => w * x, hY0, zero_mul])
    (fun l => hXX l l) (w := w) (fun l => by
      simp only [Y]
      rw [hYY, ← hw]
      split_ifs <;> ring)
    (f := fun x => f (h + x)) (hf.comp (contDiff_const.add contDiff_id)) (fun x => h0 _)
    (fun x => by simpa only [hd] using h1 _)
    (fun x => by simpa only [hd, deriv_comp_const_add] using h2 _)
  rw [hXX 0 1, hd] at key
  simp only [X, Y, ite_true, one_ne_zero, ite_false, hYY] at key
  have habs : |s₁ * s₁ + s₂ * -s₂ - w ^ 2| = 2 * s₂ ^ 2 :=
    (abs_of_nonpos (by nlinarith [sq_nonneg s₂])).trans (by linear_combination -hw)
  rw [integral_fun_fst (fun q : ℝ × ℝ => f (h + (s₁ * q.1 + s₂ * q.2)) *
    f (h + (s₁ * q.1 + -s₂ * q.2))), integral_fun_snd (fun x => f (h + w * x) * f (h + w * x)),
    habs] at key
  simpa only [probReal_univ, one_smul, ← add_assoc, neg_mul, ← sub_eq_add_neg, ← add_sub_assoc,
    ← sq] using key

end ProbabilityTheory
