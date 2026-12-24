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

* `ProbabilityTheory.abs_integral_comp_mul_comp_sub_le_of_variance_eq`: two general pairs.
* `ProbabilityTheory.abs_integral_comp_mul_comp_sub_le_mul_integral_deriv_sq`: an explicit pair
  against the diagonal pair.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Fin 2 → Ω → ℝ}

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
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans (h1 0)
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (h0' 0)
  have hM2 : 0 ≤ M2 := (abs_nonneg _).trans (h2 0)
  have hd := fun s => hasDerivAt_integral_comp_trig hXY hX hY h0
    (F := fun y : Fin 2 → ℝ => f (y 0) * f (y 1)) (contDiff_pair_mul hf hf)
    (C₀ := M0 * M0) (c₀ := 0) (fun y => by
      simpa using abs_mul_le_mul_of_abs_le (h0' (y 0)) (h0' (y 1)))
    (D := fun _ => M1 * M0) (c₁ := 0) (fun l y => by
      rw [fderiv_pair_mul hf1 hf1, zero_mul, Real.exp_zero, mul_one]
      split_ifs
      · exact abs_mul_le_mul_of_abs_le (h1 _) (h0' _)
      · rw [mul_comm]; exact abs_mul_le_mul_of_abs_le (h1 _) (h0' _))
    (D2 := fun k l => M2 * M0 + M1 * M1) (c₂ := 0) (fun k l y => by
      have e1 (x y : ℝ) : |deriv (deriv f) x * f y| ≤ M2 * M0 + M1 * M1 :=
        (abs_mul_le_mul_of_abs_le (h2 _) (h0' _)).trans (le_add_of_nonneg_right (by positivity))
      have e2 (x y : ℝ) : |deriv f x * deriv f y| ≤ M2 * M0 + M1 * M1 :=
        (abs_mul_le_mul_of_abs_le (h1 _) (h1 _)).trans (le_add_of_nonneg_left (by positivity))
      rw [fderiv_fderiv_pair_mul hf hf, zero_mul, Real.exp_zero, mul_one]
      split_ifs
      · exact e1 _ _
      · exact e2 _ _
      · exact e2 _ _
      · rw [mul_comm]; exact e1 _ _) s
  set E := ∫ z, deriv f (w * z) ^ 2 ∂gaussianReal 0 1 with hE
  have hsymm (Z : Fin 2 → Ω → ℝ) : ∫ ω, Z 1 ω * Z 0 ω ∂P = ∫ ω, Z 0 ω * Z 1 ω ∂P := by
    simp only [mul_comm]
  have hP := hXY.isProbabilityMeasure
  have hdm : Measurable (deriv f) := measurable_deriv f
  -- the path has the variance `w²`
  have hZ (s : ℝ) (l : Fin 2) :
      ∫ ω, deriv f (Real.cos s * X l ω + Real.sin s * Y l ω) ^ 2 ∂P = E := by
    have hlaw : HasGaussianLaw (fun ω (_ : Unit) => Real.cos s * X l ω + Real.sin s * Y l ω) P :=
      hXY.map_fun (ContinuousLinearMap.pi fun _ : Unit =>
        Real.cos s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 => ℝ) (.inl l) +
        Real.sin s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 => ℝ) (.inr l))
    have hXm : MemLp (X l) 2 P := (hXY.eval (.inl l)).memLp_two
    have hYm : MemLp (Y l) 2 P := (hXY.eval (.inr l)).memLp_two
    have h3 := identDistrib_dotProduct_family (K := Unit) (fun (_ : Unit) (_ : Unit) => w) hlaw
      (fun _ => by
        rw [integral_add ((hXm.integrable one_le_two).const_mul _)
          ((hYm.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, hX, hY]
        ring)
      (fun _ _ => by
        have i1 := (hXm.integrable_mul hXm).const_mul (Real.cos s ^ 2)
        have i2 := (hYm.integrable_mul hYm).const_mul (Real.sin s ^ 2)
        have i3 := (hXm.integrable_mul hYm).const_mul (2 * Real.sin s * Real.cos s)
        have h4 := integral_add' (i1.add i2) i3
        rw [integral_add' i1 i2] at h4
        simp only [Pi.mul_apply, integral_const_mul, hXv, hYv, h0] at h4
        refine (integral_congr_ae (.of_forall fun ω => ?_)).trans (h4.trans ?_)
        · simp only [Pi.add_apply]; ring
        · simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
          linear_combination w ^ 2 * Real.cos_sq_add_sin_sq s)
    have hm : Measurable fun y : Unit → ℝ => deriv f (y ()) ^ 2 := by fun_prop
    have h5 := (h3.comp hm).integral_eq
    simp only [Function.comp_def, dotProduct, Finset.univ_unique, Finset.sum_singleton] at h5
    rw [h5, hE]
    exact (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).hasLaw.integral_comp
      (f := fun z => deriv f (w * z) ^ 2) (by fun_prop : Measurable _).aestronglyMeasurable
  have hcross (s : ℝ) : |∫ ω, deriv f (Real.cos s * X 0 ω + Real.sin s * Y 0 ω) *
      deriv f (Real.cos s * X 1 ω + Real.sin s * Y 1 ω) ∂P| ≤ E := by
    have hm (l : Fin 2) :
        MemLp (fun ω => deriv f (Real.cos s * X l ω + Real.sin s * Y l ω)) 2 P :=
      .of_bound ((hdm.comp_aemeasurable
        (((hXY.eval (.inl l)).aemeasurable.const_mul _).add
          ((hXY.eval (.inr l)).aemeasurable.const_mul _))).aestronglyMeasurable)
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
      rw [abs_mul, abs_of_nonneg (mul_nonneg hsin hcos), abs_mul, abs_mul, abs_two, mul_comm]
      gcongr
      exact hcross s)
  simp only [Real.cos_zero, Real.sin_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul,
    one_mul, zero_add, add_zero] at key
  linarith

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
  let L₁ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := .comp (.fst ℝ ℝ ℝ) (.fst ℝ (ℝ × ℝ) ℝ)
  let L₂ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := .comp (.snd ℝ ℝ ℝ) (.fst ℝ (ℝ × ℝ) ℝ)
  let L₃ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := .snd ℝ (ℝ × ℝ) ℝ
  have hXY : HasGaussianLaw (fun p s => Sum.elim X Y s p) ((γ.prod γ).prod γ) := by
    have h3 := (IsGaussian.hasGaussianLaw_id (μ := (γ.prod γ).prod γ)).map_fun
      (ContinuousLinearMap.pi (Sum.elim (fun _ : Fin 2 => w • L₃)
        fun l : Fin 2 => s₁ • L₁ + (if l = 0 then s₂ else -s₂) • L₂))
    refine h3.congr (.of_forall fun p => ?_)
    funext s
    rcases s with l | l <;> rfl
  have hm (c : ℝ) : MemLp (fun x : ℝ => c * x) 2 γ := (memLp_id_gaussianReal 2).const_mul c
  have h00 (c : ℝ) : ∫ x, c * x ∂γ = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hsq (c d : ℝ) : ∫ x, c * x * (d * x) ∂γ = c * d := by
    have e : ∀ x : ℝ, c * x * (d * x) = c * d * x ^ 2 := fun x => by ring
    simp only [e, integral_const_mul, hγ, integral_sq_gaussianReal_zero_one, mul_one]
  have hYY (c d : ℝ) : ∫ p : (ℝ × ℝ) × ℝ, (s₁ * p.1.1 + c * p.1.2) * (s₁ * p.1.1 + d * p.1.2)
      ∂((γ.prod γ).prod γ) = s₁ * s₁ + c * d := by
    rw [integral_fun_fst (fun q : ℝ × ℝ => (s₁ * q.1 + c * q.2) * (s₁ * q.1 + d * q.2)),
      integral_add_mul_add_prod (hm _) (hm _) (hm _) (hm _) (h00 _) (h00 _), hsq, hsq]
    simp
  have hY0 (c : ℝ) : ∫ q : ℝ × ℝ, (s₁ * q.1 + c * q.2) ∂(γ.prod γ) = 0 := by
    rw [integral_add_prod ((hm _).integrable one_le_two) ((hm _).integrable one_le_two), h00, h00,
      add_zero]
  have hXX (l k : Fin 2) : ∫ p, X l p * X k p ∂((γ.prod γ).prod γ) = w ^ 2 := by
    simp only [X]
    rw [integral_fun_snd (fun x : ℝ => w * x * (w * x)), hsq]
    simp [sq]
  have hd : deriv (fun x => f (h + x)) = fun x => deriv f (h + x) :=
    funext fun x => by rw [deriv_comp_const_add]
  have key := abs_integral_comp_mul_comp_sub_le_of_variance_eq hXY
    (fun l => by simp only [X]; rw [integral_fun_snd (fun x : ℝ => w * x), h00, smul_zero])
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
    (fun x => by rw [hd]; exact h1 _)
    (fun x => by
      rw [hd, deriv_comp_const_add]
      exact h2 _)
  rw [hXX 0 1, hd] at key
  simp only [X, Y, ite_true, one_ne_zero, ite_false, hYY] at key
  rw [integral_fun_fst (fun q : ℝ × ℝ => f (h + (s₁ * q.1 + s₂ * q.2)) *
    f (h + (s₁ * q.1 + -s₂ * q.2))), integral_fun_snd (fun x => f (h + w * x) * f (h + w * x)),
    show s₁ * s₁ + s₂ * -s₂ - w ^ 2 = -(2 * s₂ ^ 2) by rw [← hw]; ring, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2 * s₂ ^ 2)] at key
  simpa only [probReal_univ, one_smul, ← add_assoc, neg_mul, ← sub_eq_add_neg, ← add_sub_assoc,
    ← sq] using key

end ProbabilityTheory
