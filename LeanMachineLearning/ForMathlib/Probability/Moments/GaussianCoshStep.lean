/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RadialAntitone
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianAffineDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianCosh
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianTiltedAbsMonotone

/-!
# A Gaussian step tilted by `cosh`

For a function `φ`, let

`(T φ)(x) = 𝔼 [φ(x + s Z) cosh(x + s Z)] / 𝔼 [cosh(x + s Z)]`,

with a standard Gaussian variable `Z`. This is the mean of `φ` after one step of a Markov chain on
the line, whose transition law is a Gaussian law with a density proportional to `cosh`. It is the
mixture of the Gaussian laws with the means `x ± s²` and the variance `s²`, with the weights
`(1 ± tanh x) / 2`; this formula is the definition `coshStep`, since it needs no normalization.

The step appears in the replica symmetry breaking bounds of the Sherrington–Kirkpatrick model with
the parameter `m = 1 / 2` for two replicas: the sum over the two spins gives `cosh²`, and its square
root is the density.

## Main declarations

* `ProbabilityTheory.coshStep`: the step.
* `ProbabilityTheory.integral_comp_mul_cosh_gaussianReal`: the formula with the density `cosh`.
* `ProbabilityTheory.hasDerivAt_coshStep`: the derivative in `s` is `2 s T(φ'' / 2 + tanh φ')`.
* `ProbabilityTheory.hasDerivAt_integral_coshStep`: the derivative of the mean of a step from a
  random point.
* `ProbabilityTheory.integral_tilted_log_cosh_eq_coshStep`: the step is the mean under the Gaussian
  law tilted by `log cosh`.
* `ProbabilityTheory.integral_cosh_sq_mul_coshStep_le`: the step is reversible for `cosh² x dx`, so
  it decreases the correlation of two similarly ordered functions.
* `ProbabilityTheory.integral_coshStep_comp_add_mul_gaussianReal_le`: if `φ` is a nonincreasing
  function of `|x|`, then one step from a Gaussian point with mean `h` and variance `w² ≥ |h|`
  decreases the mean of `φ`.
-/

@[expose] public section

open MeasureTheory
namespace ProbabilityTheory

variable {φ φ' φ'' : ℝ → ℝ} {C L s x : ℝ}

/-- **A Gaussian step tilted by `cosh`:** the mean of `φ` under the mixture of the Gaussian laws
with the means `x ± s²` and the variance `s²`, with the weights `(1 ± tanh x) / 2`. -/
noncomputable def coshStep (φ : ℝ → ℝ) (s x : ℝ) : ℝ :=
  (1 + Real.tanh x) / 2 * ∫ z, φ (x + s ^ 2 + s * z) ∂gaussianReal 0 1 +
    (1 - Real.tanh x) / 2 * ∫ z, φ (x - s ^ 2 + s * z) ∂gaussianReal 0 1

/-- The defining formula of `coshStep`, for rewriting. -/
theorem coshStep_def (φ : ℝ → ℝ) (s x : ℝ) :
    coshStep φ s x = (1 + Real.tanh x) / 2 * ∫ z, φ (x + s ^ 2 + s * z) ∂gaussianReal 0 1 +
      (1 - Real.tanh x) / 2 * ∫ z, φ (x - s ^ 2 + s * z) ∂gaussianReal 0 1 := rfl

private theorem integrable_comp (hφ : Measurable φ) (hC : ∀ y, |φ y| ≤ C) (x s : ℝ) :
    Integrable (fun z => φ (x + s * z)) (gaussianReal 0 1) :=
  .of_bound (by fun_prop : Measurable _).aestronglyMeasurable C (.of_forall fun _ => hC _)

/-- A mean with the density `exp (± (x + s z))` is a mean around the shifted point `x ± s²`. -/
private theorem integral_comp_mul_exp (φ : ℝ → ℝ) (s x e : ℝ) (he : e ^ 2 = 1) :
    ∫ z, φ (x + s * z) * Real.exp (e * (x + s * z)) ∂gaussianReal 0 1 =
      Real.exp (s ^ 2 / 2 + e * x) * ∫ z, φ (x + e * s ^ 2 + s * z) ∂gaussianReal 0 1 := by
  have h := integral_gaussianReal_add_const_eq (fun z => φ (x + s * z)) (e * s)
  have h2 : ∀ z : ℝ, x + s * (z + e * s) = x + e * s ^ 2 + s * z := fun z => by ring
  simp only [h2] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  linear_combination (s ^ 2 / 2) * he

/-- The two means with the densities `cosh` and `sinh`. -/
private theorem integral_comp_mul_cosh_sinh (hφ : Measurable φ) (hC : ∀ y, |φ y| ≤ C) (s x : ℝ) :
    ∫ z, φ (x + s * z) * Real.cosh (x + s * z) ∂gaussianReal 0 1 =
        Real.exp (s ^ 2 / 2) * Real.cosh x * coshStep φ s x ∧
      ∫ z, φ (x + s * z) * Real.sinh (x + s * z) ∂gaussianReal 0 1 =
        Real.exp (s ^ 2 / 2) * Real.cosh x *
          ((1 + Real.tanh x) / 2 * ∫ z, φ (x + s ^ 2 + s * z) ∂gaussianReal 0 1 -
            (1 - Real.tanh x) / 2 * ∫ z, φ (x - s ^ 2 + s * z) ∂gaussianReal 0 1) := by
  have hi (e : ℝ) : Integrable (fun z => φ (x + s * z) * Real.exp (e * (x + s * z)))
      (gaussianReal 0 1) := by
    refine Integrable.bdd_mul (c := C) ?_
      (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun _ => hC _)
    have := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (e * s)).const_mul (Real.exp (e * x))
    refine this.congr (.of_forall fun z => ?_)
    simp only [← Real.exp_add]
    ring_nf
  have h1 := integral_comp_mul_exp φ s x 1 (by norm_num)
  have h2 := integral_comp_mul_exp φ s x (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  have i1 : Integrable (fun z => φ (x + s * z) * Real.exp (x + s * z)) (gaussianReal 0 1) := by
    simpa only [one_mul] using hi 1
  have i2 : Integrable (fun z => φ (x + s * z) * Real.exp (-(x + s * z))) (gaussianReal 0 1) := by
    simpa only [neg_one_mul] using hi (-1)
  have ht : Real.cosh x * Real.tanh x = Real.sinh x := by
    rw [Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos x).ne']
  have hp : Real.exp (s ^ 2 / 2 + x) = Real.exp (s ^ 2 / 2) * (Real.cosh x + Real.sinh x) := by
    rw [Real.exp_add, Real.cosh_add_sinh]
  have hm : Real.exp (s ^ 2 / 2 - x) = Real.exp (s ^ 2 / 2) * (Real.cosh x - Real.sinh x) := by
    rw [Real.cosh_sub_sinh, ← Real.exp_add, sub_eq_add_neg]
  rw [hp, ← ht] at h1
  rw [hm, ← ht] at h2
  constructor
  · calc _ = ∫ z, (φ (x + s * z) * Real.exp (x + s * z) +
          φ (x + s * z) * Real.exp (-(x + s * z))) / 2 ∂gaussianReal 0 1 :=
          integral_congr_ae (.of_forall fun z => by simp only [Real.cosh_eq]; ring)
      _ = _ := by rw [integral_div, integral_add i1 i2, h1, h2, coshStep_def]; ring
  · calc _ = ∫ z, (φ (x + s * z) * Real.exp (x + s * z) -
          φ (x + s * z) * Real.exp (-(x + s * z))) / 2 ∂gaussianReal 0 1 :=
          integral_congr_ae (.of_forall fun z => by simp only [Real.sinh_eq]; ring)
      _ = _ := by rw [integral_div, integral_sub i1 i2, h1, h2]; ring

/-- **The Gaussian mean with the density `cosh`.** -/
theorem integral_comp_mul_cosh_gaussianReal (hφ : Measurable φ) (hC : ∀ y, |φ y| ≤ C) (s x : ℝ) :
    ∫ z, φ (x + s * z) * Real.cosh (x + s * z) ∂gaussianReal 0 1 =
      Real.exp (s ^ 2 / 2) * Real.cosh x * coshStep φ s x :=
  (integral_comp_mul_cosh_sinh hφ hC s x).1

/-- Multiplication by `tanh` changes the sign of the second term of the step. -/
theorem coshStep_tanh_mul (hφ : Measurable φ) (hC : ∀ y, |φ y| ≤ C) (s x : ℝ) :
    coshStep (fun y => Real.tanh y * φ y) s x =
      (1 + Real.tanh x) / 2 * ∫ z, φ (x + s ^ 2 + s * z) ∂gaussianReal 0 1 -
        (1 - Real.tanh x) / 2 * ∫ z, φ (x - s ^ 2 + s * z) ∂gaussianReal 0 1 := by
  have hb : ∀ y, |Real.tanh y * φ y| ≤ C := fun y => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one y).le).trans (hC y)
  have h1 := integral_comp_mul_cosh_gaussianReal (by fun_prop) hb s x
  have h2 := (integral_comp_mul_cosh_sinh hφ hC s x).2
  have h3 : ∀ y, Real.tanh y * φ y * Real.cosh y = φ y * Real.sinh y := fun y => by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  simp only [h3] at h1
  exact mul_left_cancel₀ (mul_pos (Real.exp_pos _) (Real.cosh_pos x)).ne' (h1.symm.trans h2)

/-- **The generator of the step.**  The derivative of the step in `s` is the step applied to
`φ'' / 2 + tanh φ'`, times `2 s`. The step is a function of the variance `s²`; the parameter `s`
makes it differentiable at `0`. -/
theorem hasDerivAt_coshStep (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ' : ∀ y, HasDerivAt φ' (φ'' y) y)
    {C₁ C₂ : ℝ} (h1 : ∀ y, |φ' y| ≤ C₁) (h2 : ∀ y, |φ'' y| ≤ C₂) (x s : ℝ) :
    HasDerivAt (fun s => coshStep φ s x)
      (2 * s * coshStep (fun y => φ'' y / 2 + Real.tanh y * φ' y) s x) s := by
  have hm1 : Measurable φ' := (show φ' = deriv φ from funext fun y => (hφ y).deriv.symm) ▸
    measurable_deriv φ
  have hm2 : Measurable φ'' := (show φ'' = deriv φ' from funext fun y => (hφ' y).deriv.symm) ▸
    measurable_deriv φ'
  have hstein (m : ℝ) : ∫ z, z * φ' (m + s * z) ∂gaussianReal 0 1 =
      s * ∫ z, φ'' (m + s * z) ∂gaussianReal 0 1 := by
    simpa [add_comm] using integral_id_smul_deriv_comp_affine_gaussianReal (k := 0) hφ'
      (fun y => by simpa using h2 y) m s
  have hD (e : ℝ) : HasDerivAt (fun s => ∫ z, φ (x + e * s ^ 2 + s * z) ∂gaussianReal 0 1)
      (2 * s * (e * ∫ z, φ' (x + e * s ^ 2 + s * z) ∂gaussianReal 0 1 +
        (∫ z, φ'' (x + e * s ^ 2 + s * z) ∂gaussianReal 0 1) / 2)) s := by
    have h := hasDerivAt_integral_comp_add_mul_gaussianReal (m₀ := 0) (v₀ := 1) (k := 0) (t := s)
      (m := fun s => x + e * s ^ 2) (m' := fun s => 2 * e * s) (σ := fun s => s) (σ' := fun _ => 1)
      hφ (fun y => by simpa using h1 y)
      (.of_forall fun s => by
        have := ((hasDerivAt_pow 2 s).const_mul e).const_add x
        exact this.congr_deriv (by push_cast; ring))
      (.of_forall fun s => hasDerivAt_id s) (by fun_prop) (by fun_prop)
    refine h.congr_deriv ?_
    have hi := integrable_comp hm1 h1 (x + e * s ^ 2) s
    have hi2 : Integrable (fun z => z * φ' (x + e * s ^ 2 + s * z)) (gaussianReal 0 1) := by
      have := ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).mul_bdd (c := C₁)
        (g := fun z => φ' (x + e * s ^ 2 + s * z))
        (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun z => h1 _)
      simpa using this
    calc _ = ∫ z, (2 * e * s * φ' (x + e * s ^ 2 + s * z) +
          z * φ' (x + e * s ^ 2 + s * z)) ∂gaussianReal 0 1 :=
          integral_congr_ae (.of_forall fun z => by ring)
      _ = _ := by
          rw [integral_add (hi.const_mul _) hi2, integral_const_mul, hstein]
          ring
  have hp := hD 1
  have hn := hD (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hp hn
  refine ((hp.const_mul ((1 + Real.tanh x) / 2)).add
    (hn.const_mul ((1 - Real.tanh x) / 2))).congr_deriv ?_
  have hadd : coshStep (fun y => φ'' y / 2 + Real.tanh y * φ' y) s x =
      coshStep φ'' s x / 2 + coshStep (fun y => Real.tanh y * φ' y) s x := by
    have hb : ∀ y, |Real.tanh y * φ' y| ≤ C₁ := fun y => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one y).le).trans (h1 y)
    have ha (m : ℝ) := integral_add ((integrable_comp hm2 h2 m s).div_const 2)
      (integrable_comp (φ := fun y => Real.tanh y * φ' y) (by fun_prop) hb m s)
    simp only [coshStep_def, ha, integral_div]
    ring
  rw [hadd, coshStep_tanh_mul hm1 h1, coshStep_def]
  ring
/-- The step fixes the constants. -/
theorem coshStep_const (c s x : ℝ) : coshStep (fun _ => c) s x = c := by
  simp only [coshStep_def, integral_const, probReal_univ, one_smul]
  ring

/-- The step preserves the bounds of a function. -/
theorem abs_coshStep_le (hC : ∀ y, |φ y| ≤ C) (s x : ℝ) : |coshStep φ s x| ≤ C := by
  have h (m : ℝ) : |∫ z, φ (m + s * z) ∂gaussianReal 0 1| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := C)
      (f := fun z => φ (m + s * z)) (.of_forall fun z => hC (m + s * z))
  have ht := abs_lt.1 (Real.abs_tanh_lt_one x)
  have h1 := abs_le.1 (h (x + s ^ 2))
  have h2 := abs_le.1 (h (x - s ^ 2))
  rw [coshStep_def, abs_le]
  constructor <;> nlinarith

/-- The step is measurable in the starting point. -/
theorem measurable_coshStep (hφ : Measurable φ) (s : ℝ) : Measurable (coshStep φ s) := by
  have h (e : ℝ) : Measurable fun x => ∫ z, φ (x + e + s * z) ∂gaussianReal 0 1 :=
    (StronglyMeasurable.integral_prod_right (f := fun x z => φ (x + e + s * z))
      (by fun_prop : Measurable _).stronglyMeasurable).measurable
  have h1 := h (s ^ 2)
  have h2 := h (-s ^ 2)
  simp only [← sub_eq_add_neg] at h2
  simp only [funext (coshStep_def φ s)]
  fun_prop

/-- The step preserves the even functions. -/
theorem even_coshStep (hφ : φ.Even) (s : ℝ) : (coshStep φ s).Even := fun x => by
  have h (m : ℝ) : ∫ z, φ (-m + s * z) ∂gaussianReal 0 1 =
      ∫ z, φ (m + s * z) ∂gaussianReal 0 1 := by
    rw [← integral_neg_gaussianReal]
    exact integral_congr_ae (.of_forall fun z => by simp only [mul_neg, ← neg_add, hφ.eq])
  have h1 := h (x + s ^ 2)
  have h2 := h (x - s ^ 2)
  rw [neg_add'] at h1
  rw [neg_sub', sub_neg_eq_add] at h2
  rw [coshStep_def, coshStep_def, h1, h2, Real.tanh_neg]
  ring

/-- **The step is reversible for the measure `cosh² x dx`,** hence it decreases the correlation of
two similarly ordered functions under this measure. -/
theorem integral_cosh_sq_mul_coshStep_le (hφ : Measurable φ) (hC : ∀ y, |φ y| ≤ C) {b : ℝ → ℝ}
    (hb : Integrable fun x => Real.cosh x ^ 2 * b x)
    (h : ∀ x y, 0 ≤ (φ x - φ y) * (b x - b y)) (s : ℝ) :
    ∫ x, Real.cosh x ^ 2 * b x * coshStep φ s x ≤ ∫ x, Real.cosh x ^ 2 * b x * φ x := by
  let μ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod volume
  let θ : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2 + s * p.1)
  let K : ℝ × ℝ → ℝ := fun p => Real.cosh p.2 * Real.cosh (p.2 + s * p.1)
  have hneg : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by simp⟩
  have hθ : MeasurePreserving θ μ μ :=
    hneg.skew_product (g := fun z x => x + s * z) (by fun_prop)
      (.of_forall fun z => (measurePreserving_add_right volume (s * z)).map_eq)
  have hinv : Function.Involutive θ := fun p => by simp [θ]
  have hKb : Integrable (fun p => K p * b p.2) μ := by
    have ht : Integrable fun x => Real.tanh x * (Real.cosh x ^ 2 * b x) :=
      hb.bdd_mul (c := 1) (by fun_prop : Measurable _).aestronglyMeasurable
        (.of_forall fun x => (Real.abs_tanh_lt_one x).le)
    have hexp (e : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (e * s)
    have hc : Integrable (fun z => Real.cosh (s * z)) (gaussianReal 0 1) :=
      (((hexp 1).add (hexp (-1))).div_const 2).congr (.of_forall fun z => by
        simp only [Pi.add_apply, Real.cosh_eq]; ring_nf)
    have hs : Integrable (fun z => Real.sinh (s * z)) (gaussianReal 0 1) :=
      (((hexp 1).sub (hexp (-1))).div_const 2).congr (.of_forall fun z => by
        simp only [Pi.sub_apply, Real.sinh_eq]; ring_nf)
    refine ((hc.mul_prod hb).add (hs.mul_prod ht)).congr (.of_forall fun p => ?_)
    simp only [Pi.add_apply, K, Real.cosh_add, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hbdd {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hfC : ∀ p, |f p| ≤ C) :
      Integrable (fun p => K p * (f p * b p.2)) μ :=
    (hKb.bdd_mul (c := C) hf.aestronglyMeasurable (.of_forall hfC)).congr
      (.of_forall fun p => mul_left_comm _ _ _)
  have h1 := hbdd (f := fun p => φ p.2) (by fun_prop) fun p => hC _
  have h2 := hbdd (f := fun p => φ (p.2 + s * p.1)) (by fun_prop) fun p => hC _
  have key := integral_mul_comp_le_of_involutive (K := K) (a := fun p => φ p.2)
    (b := fun p => b p.2) hθ hinv
    (fun p => (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).le)
    (fun p => by simp only [K, θ, mul_neg, add_neg_cancel_right, mul_comm]) h1 h2
    (.of_forall fun p => h _ _)
  have e1 : ∫ p, K p * (φ (p.2 + s * p.1) * b p.2) ∂μ =
      Real.exp (s ^ 2 / 2) * ∫ x, Real.cosh x ^ 2 * b x * coshStep φ s x := by
    rw [integral_prod_symm _ h2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    calc _ = ∫ z, Real.cosh x * b x * (φ (x + s * z) * Real.cosh (x + s * z)) ∂gaussianReal 0 1 :=
          integral_congr_ae (.of_forall fun z => by simp only [K]; ring)
      _ = _ := by rw [integral_const_mul, integral_comp_mul_cosh_gaussianReal hφ hC]; ring
  have e2 : ∫ p, K p * (φ p.2 * b p.2) ∂μ =
      Real.exp (s ^ 2 / 2) * ∫ x, Real.cosh x ^ 2 * b x * φ x := by
    rw [integral_prod_symm _ h1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h3 := integral_comp_mul_cosh_gaussianReal (φ := fun _ => 1) (C := 1) (by fun_prop)
      (by simp) s x
    simp only [one_mul, coshStep_const, mul_one] at h3
    calc _ = ∫ z, Real.cosh x * b x * φ x * Real.cosh (x + s * z) ∂gaussianReal 0 1 :=
          integral_congr_ae (.of_forall fun z => by simp only [K]; ring)
      _ = _ := by rw [integral_const_mul, h3]; ring
  rw [e1, e2] at key
  exact le_of_mul_le_mul_left key (Real.exp_pos _)

/-- **A step decreases the mean of a function of `|x|` that is nonincreasing,** if the starting
point is Gaussian with mean `h` and variance `w²` and `|h| ≤ w²`. -/
theorem integral_coshStep_comp_add_mul_gaussianReal_le (hφ : Measurable φ) (hC : ∀ y, |φ y| ≤ C)
    (hanti : ∀ x y, |x| ≤ |y| → φ y ≤ φ x) {h w : ℝ} (hh : |h| ≤ w ^ 2) (s : ℝ) :
    ∫ z, coshStep φ s (h + w * z) ∂gaussianReal 0 1 ≤ ∫ z, φ (h + w * z) ∂gaussianReal 0 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · obtain rfl : h = 0 := by simpa using hh
    simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul, coshStep_def,
      Real.tanh_zero, zero_add, zero_sub, sub_zero]
    have hle (m : ℝ) : ∫ z, φ (m + s * z) ∂gaussianReal 0 1 ≤ φ 0 := by
      simpa using integral_mono (integrable_comp hφ hC m s) (integrable_const (φ 0))
        fun z => hanti 0 _ (by simp)
    linarith [hle (s ^ 2), hle (-s ^ 2)]
  have heven : φ.Even := fun x =>
    le_antisymm (hanti _ _ (abs_neg x).ge) (hanti _ _ (abs_neg x).le)
  have hexp {F : ℝ → ℝ} (hF : Measurable F) (hFC : ∀ y, |F y| ≤ C) (a : ℝ) :
      Integrable (fun y => Real.exp (a * y) * F (w * y)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal a).mul_bdd (c := C)
      (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun y => hFC _)
  let b : ℝ → ℝ := fun x =>
    gaussianPDFReal 0 1 (w⁻¹ * x) * (Real.cosh (h / w ^ 2 * x) / Real.cosh x ^ 2)
  have hmean {F : ℝ → ℝ} (hF : Measurable F) (hFC : ∀ y, |F y| ≤ C) (hFe : F.Even) :
      ∫ z, F (h + w * z) ∂gaussianReal 0 1 =
        Real.exp (-((h / w) ^ 2 / 2)) * (|w⁻¹| * ∫ x, Real.cosh x ^ 2 * b x * F x) := by
    rw [integral_comp_add_mul_gaussianReal_of_even hFe hw h (hexp hF hFC),
      integral_gaussianReal_eq_integral_smul one_ne_zero, ← smul_eq_mul |w⁻¹|,
      ← Measure.integral_comp_mul_left]
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hc := (Real.cosh_pos (w * y)).ne'
    have e : h / w ^ 2 * (w * y) = h / w * y := by field_simp
    simp only [b, smul_eq_mul, inv_mul_cancel_left₀ hw, e]
    field_simp
  rw [hmean hφ hC heven, hmean (measurable_coshStep hφ s) (abs_coshStep_le hC s)
    (even_coshStep heven s)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_cosh_sq_mul_coshStep_le hφ hC ?_ ?_ s) (abs_nonneg _)) (Real.exp_pos _).le
  · have hi : Integrable (fun y => gaussianPDFReal 0 1 y * Real.cosh (h / w * y)) := by
      have hc : Integrable (fun y => Real.cosh (h / w * y)) (gaussianReal 0 1) :=
        (((integrable_exp_mul_gaussianReal (h / w)).add
          (integrable_exp_mul_gaussianReal (-(h / w)))).div_const 2).congr (.of_forall fun y => by
            simp only [Pi.add_apply, Real.cosh_eq, neg_mul])
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul₀'
        (by fun_prop) (.of_forall fun _ => gaussianPDF_lt_top)] at hc
      simpa only [toReal_gaussianPDF, smul_eq_mul] using hc
    refine (hi.comp_mul_left' (inv_ne_zero hw)).congr (.of_forall fun x => ?_)
    have hc := (Real.cosh_pos x).ne'
    have e : h / w * (w⁻¹ * x) = h / w ^ 2 * x := by field_simp
    simp only [b, e]
    field_simp
  · have hb : ∀ x y, |x| ≤ |y| → b y ≤ b x := fun x y hxy => by
      have h1 : gaussianPDFReal 0 1 (w⁻¹ * y) ≤ gaussianPDFReal 0 1 (w⁻¹ * x) :=
        gaussianPDFReal_zero_le_of_abs_le 1 (by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _))
      have h2 := Real.cosh_mul_cosh_le_cosh_mul_cosh (a := h / w ^ 2) (b := 1) (z := x) (w := y)
        (by rw [abs_div, abs_of_pos (by positivity : 0 < w ^ 2), abs_one]
            exact div_le_one_of_le₀ hh (by positivity)) hxy
      have h3 := Real.cosh_le_cosh.2 hxy
      have px := Real.cosh_pos x
      have py := Real.cosh_pos y
      simp only [one_mul] at h2
      refine mul_le_mul h1 ?_ (by positivity) (gaussianPDFReal_nonneg _ _ _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul h2 h3 px.le (mul_pos py (Real.cosh_pos _)).le]
    intro x y
    rcases le_total |x| |y| with hxy | hxy
    · exact mul_nonneg (sub_nonneg.2 (hanti _ _ hxy)) (sub_nonneg.2 (hb _ _ hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hanti _ _ hxy))
        (sub_nonpos.2 (hb _ _ hxy))

section Mean

variable {ψ : ℝ → ℝ}

/-- A step of length zero does not move the point. -/
@[simp]
theorem coshStep_zero (φ : ℝ → ℝ) (x : ℝ) : coshStep φ 0 x = φ x := by
  simp only [coshStep_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sub_zero, zero_mul, integral_const, probReal_univ, one_smul]
  ring

/-- The step is monotone. -/
theorem coshStep_le_coshStep (hφ : Measurable φ) (hψ : Measurable ψ) {C' : ℝ}
    (hC : ∀ y, |φ y| ≤ C) (hC' : ∀ y, |ψ y| ≤ C') (h : ∀ y, φ y ≤ ψ y) (s x : ℝ) :
    coshStep φ s x ≤ coshStep ψ s x := by
  have ht := abs_lt.1 (Real.abs_tanh_lt_one x)
  have h1 (m : ℝ) : ∫ z, φ (m + s * z) ∂gaussianReal 0 1 ≤ ∫ z, ψ (m + s * z) ∂gaussianReal 0 1 :=
    integral_mono (integrable_comp hφ hC m s) (integrable_comp hψ hC' m s) fun z => h _
  rw [coshStep_def, coshStep_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (h1 _) (by linarith))
    (mul_le_mul_of_nonneg_left (h1 _) (by linarith))

/-- The step is linear. -/
theorem coshStep_add_const_mul (hφ : Measurable φ) (hψ : Measurable ψ) {C' : ℝ}
    (hC : ∀ y, |φ y| ≤ C) (hC' : ∀ y, |ψ y| ≤ C') (c s x : ℝ) :
    coshStep (fun y => φ y + c * ψ y) s x = coshStep φ s x + c * coshStep ψ s x := by
  have h (m : ℝ) := integral_add (integrable_comp hφ hC m s)
    ((integrable_comp hψ hC' m s).const_mul c)
  simp only [coshStep_def, h, integral_const_mul]
  ring

/-- The step commutes with the reflection `φ ↦ c - φ`. -/
theorem coshStep_const_sub (hφ : Measurable φ) (hC : ∀ y, |φ y| ≤ C) (c s x : ℝ) :
    coshStep (fun y => c - φ y) s x = c - coshStep φ s x := by
  simpa only [neg_one_mul, ← sub_eq_add_neg, coshStep_const] using
    coshStep_add_const_mul (measurable_const (a := c)) hφ (fun _ => le_rfl) hC (-1) s x

/-- The derivative of the mean of a step from a random point. -/
theorem hasDerivAt_integral_coshStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (hφ : ∀ y, HasDerivAt φ (φ' y) y)
    (hφ' : ∀ y, HasDerivAt φ' (φ'' y) y) {C₁ C₂ : ℝ} (hC : ∀ y, |φ y| ≤ C) (h1 : ∀ y, |φ' y| ≤ C₁)
    (h2 : ∀ y, |φ'' y| ≤ C₂) (s : ℝ) :
    HasDerivAt (fun s => ∫ ω, coshStep φ s (X ω) ∂μ)
      (2 * s * ∫ ω, coshStep (fun y => φ'' y / 2 + Real.tanh y * φ' y) s (X ω) ∂μ) s := by
  have hm0 : Measurable φ := (Differentiable.continuous fun y => (hφ y).differentiableAt).measurable
  have hm1 : Measurable φ' := (Differentiable.continuous fun y =>
    (hφ' y).differentiableAt).measurable
  have hm2 : Measurable φ'' := (show φ'' = deriv φ' from funext fun y => (hφ' y).deriv.symm) ▸
    measurable_deriv φ'
  have hb (y : ℝ) : |φ'' y / 2 + Real.tanh y * φ' y| ≤ C₂ / 2 + C₁ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (h2 y) zero_le_two
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one y).le).trans (h1 y)
  have hK : 0 ≤ C₂ / 2 + C₁ := (abs_nonneg _).trans (hb 0)
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => 2 * (|s| + 1) * (C₂ / 2 + C₁)) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun r => ((measurable_coshStep hm0 r).comp_aemeasurable hX).aestronglyMeasurable)
    (.of_bound ((measurable_coshStep hm0 s).comp_aemeasurable hX).aestronglyMeasurable C
      (.of_forall fun ω => abs_coshStep_le hC s _))
    (((measurable_coshStep (by fun_prop) s).comp_aemeasurable hX).const_mul _).aestronglyMeasurable
    (.of_forall fun ω r hr => ?_) (integrable_const _)
    (.of_forall fun ω r _ => hasDerivAt_coshStep hφ hφ' h1 h2 (X ω) r)).2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have hr' : |r| ≤ |s| + 1 := by
    have := (abs_sub_abs_le_abs_sub r s).trans (Metric.mem_ball.1 hr).le
    linarith
  gcongr
  exact abs_coshStep_le hb r _

end Mean

section Tilted

/-- The density of the step is integrable. -/
theorem integrable_exp_log_cosh_add_mul (x s : ℝ) :
    Integrable (fun z => Real.exp (Real.log (Real.cosh (x + s * z)))) (gaussianReal 0 1) := by
  simpa only [Real.exp_log (Real.cosh_pos _), pow_one, add_comm] using
    integrable_cosh_pow_gaussianReal (m := 0) (v := 1) 1 s x

/-- **The step is a tilted Gaussian mean:** the density is `cosh`. -/
theorem integral_tilted_log_cosh_eq_coshStep {φ : ℝ → ℝ} {C : ℝ} (hφ : Measurable φ)
    (hC : ∀ y, |φ y| ≤ C) (s x : ℝ) :
    ∫ z, φ (x + s * z) ∂(gaussianReal 0 1).tilted (fun z => Real.log (Real.cosh (x + s * z))) =
      coshStep φ s x := by
  have h1 := integral_comp_mul_cosh_gaussianReal (φ := fun _ => 1) (C := 1) measurable_const
    (fun _ => by simp) s x
  simp only [coshStep_const, one_mul, mul_one] at h1
  rw [integral_tilted]
  simp only [Real.exp_log (Real.cosh_pos _), h1, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have hc := (Real.cosh_pos x).ne'
  rw [div_eq_iff (by positivity), ← mul_comm (Real.exp _ * _),
    ← integral_comp_mul_cosh_gaussianReal hφ hC]
  simp only [mul_comm]

/-- The mean of `tanh (s Z)` under the density `cosh (x + s Z)` is a multiple of `tanh x`. -/
theorem integral_tanh_tilted_log_cosh (s x : ℝ) :
    ∫ z, Real.tanh (s * z) ∂(gaussianReal 0 1).tilted
        (fun z => Real.log (Real.cosh (x + s * z))) =
      Real.exp (-(s ^ 2 / 2)) * (∫ z, Real.tanh (s * z) * Real.sinh (s * z) ∂gaussianReal 0 1) *
        Real.tanh x := by
  have h1 := integral_comp_mul_cosh_gaussianReal (φ := fun _ => 1) (C := 1) measurable_const
    (fun _ => by simp) s x
  simp only [coshStep_const, one_mul, mul_one] at h1
  have hc := (Real.cosh_pos x).ne'
  have hi : Integrable (fun z => Real.sinh (s * z)) (gaussianReal 0 1) := by
    refine (integrable_exp_log_cosh_add_mul 0 s).mono' (by fun_prop) (.of_forall fun z => ?_)
    rw [Real.exp_log (Real.cosh_pos _), zero_add, Real.norm_eq_abs, Real.abs_sinh,
      ← Real.cosh_abs (s * z)]
    exact (Real.sinh_lt_cosh _).le
  have hi2 : Integrable (fun z => Real.tanh (s * z) * Real.sinh (s * z)) (gaussianReal 0 1) :=
    hi.bdd_mul (c := 1) (by fun_prop) (.of_forall fun z => (Real.abs_tanh_lt_one _).le)
  have h0 : ∫ z, Real.sinh (s * z) ∂gaussianReal 0 1 = 0 := by
    have h := integral_neg_gaussianReal (f := fun z : ℝ => Real.sinh (s * z))
    simp only [mul_neg, Real.sinh_neg, integral_neg] at h
    linarith
  rw [integral_tilted]
  simp only [Real.exp_log (Real.cosh_pos _), h1, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have e : ∀ z, Real.cosh (x + s * z) * Real.tanh (s * z) =
      Real.cosh x * Real.sinh (s * z) + Real.sinh x * (Real.tanh (s * z) * Real.sinh (s * z)) :=
    fun z => by
      have := (Real.cosh_pos (s * z)).ne'
      rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh]
      field_simp
  simp only [e]
  rw [integral_add (hi.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul, h0,
    Real.tanh_eq_sinh_div_cosh x, Real.exp_neg]
  field_simp
  ring

/-- A lower bound for the coefficient in `integral_tanh_tilted_log_cosh`. -/
theorem one_sub_exp_le_exp_mul_integral_tanh_mul_sinh (s : ℝ) :
    1 - Real.exp (-(s ^ 2 / 2)) ≤
      Real.exp (-(s ^ 2 / 2)) * ∫ z, Real.tanh (s * z) * Real.sinh (s * z) ∂gaussianReal 0 1 := by
  have h1 := integral_comp_mul_cosh_gaussianReal (φ := fun _ => 1) (C := 1) measurable_const
    (fun _ => by simp) s 0
  simp only [coshStep_const, one_mul, mul_one, zero_add, Real.cosh_zero] at h1
  have hi : Integrable (fun z => Real.cosh (s * z)) (gaussianReal 0 1) := by
    simpa only [zero_add, Real.exp_log (Real.cosh_pos _)] using integrable_exp_log_cosh_add_mul 0 s
  have h2 : Real.exp (s ^ 2 / 2) - 1 ≤
      ∫ z, Real.tanh (s * z) * Real.sinh (s * z) ∂gaussianReal 0 1 := by
    have e := integral_sub hi (integrable_const (μ := gaussianReal 0 1) (1 : ℝ))
    rw [h1, integral_const, probReal_univ, one_smul] at e
    rw [← e]
    have hle (z : ℝ) : Real.cosh (s * z) - 1 ≤ Real.tanh (s * z) * Real.sinh (s * z) := by
      have hc := Real.cosh_pos (s * z)
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, le_div_iff₀ hc, ← sq, Real.sinh_sq]
      linarith [Real.one_le_cosh (s * z)]
    refine integral_mono (hi.sub (integrable_const _)) (hi.mono' (by fun_prop)
      (.of_forall fun z => ?_)) hle
    have hc := Real.cosh_pos (s * z)
    rw [Real.norm_eq_abs, Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, ← sq, abs_div,
      abs_of_nonneg (sq_nonneg _), abs_of_pos hc, div_le_iff₀ hc, Real.sinh_sq]
    linarith
  calc 1 - Real.exp (-(s ^ 2 / 2)) = Real.exp (-(s ^ 2 / 2)) * (Real.exp (s ^ 2 / 2) - 1) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

end Tilted

end ProbabilityTheory
