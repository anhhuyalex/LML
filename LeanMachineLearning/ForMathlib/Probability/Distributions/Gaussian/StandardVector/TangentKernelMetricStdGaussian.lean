/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.RidgeSecondMoment

/-!
# The tangent kernel metric of a shallow network with Gaussian weights

For weights `w = σ g` with `g` standard Gaussian, the metric of the neural tangent kernel is a
combination of `⟪u, v⟫` and `⟪x, u⟫ ⟪x, v⟫`, Eqs. (J.153)–(J.157) of J. Zavatone-Veth,
*Statistical mechanics of Bayesian inference and learning in neural networks* (2024).

## Main results

* `ProbabilityTheory.integral_tangentKernelMetric_stdGaussian`
* `ProbabilityTheory.hasDerivAt_tangentKernelMetric_isotropic`
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- A bounded measurable function of one linear form, times two linear forms, is integrable. -/
private lemma integrable_bounded_mul_inner_mul_inner {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (a u v : E) :
    Integrable (fun g => f ⟪a, g⟫ * (⟪u, g⟫ * ⟪v, g⟫)) (stdGaussian E) := by
  have hL : ∀ w : E, MemLp (fun g => ⟪w, g⟫) 2 (stdGaussian E) := fun w =>
    IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ w) 2 (by simp)
  have hm : Measurable fun g : E => ⟪a, g⟫ := by fun_prop
  exact ((hL u).integrable_mul (hL v)).bdd_mul (c := C) (hf.comp hm).aestronglyMeasurable
    (ae_of_all _ fun g => hC _)

/-- The cross term of the tangent kernel metric: one Gaussian integration by parts. -/
private lemma integral_inner_mul_deriv_mul_deriv (w a : E) (b : ℝ) {φ₁ φ₂ φ₃ : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt φ₁ (φ₂ t) t) (h2 : ∀ t, HasDerivAt φ₂ (φ₃ t) t) {C₁ C₂ C₃ : ℝ}
    (b1 : ∀ t, |φ₁ t| ≤ C₁) (b2 : ∀ t, |φ₂ t| ≤ C₂) (b3 : ∀ t, |φ₃ t| ≤ C₃) :
    ∫ g, ⟪w, g⟫ * (φ₁ (⟪a, g⟫ + b) * φ₂ (⟪a, g⟫ + b)) ∂stdGaussian E
      = ⟪w, a⟫ * ∫ g, (φ₂ (⟪a, g⟫ + b) ^ 2 + φ₁ (⟪a, g⟫ + b) * φ₃ (⟪a, g⟫ + b))
          ∂stdGaussian E := by
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans (b1 0)
  exact integral_inner_mul_comp_inner_stdGaussian w a
    (F := fun t => φ₁ (t + b) * φ₂ (t + b))
    (F' := fun t => φ₂ (t + b) ^ 2 + φ₁ (t + b) * φ₃ (t + b))
    (fun t => (((h1 _).comp_add_const t b).mul ((h2 _).comp_add_const t b)).congr_deriv
      (by ring))
    (C := C₁ * C₂) (D := C₂ ^ 2 + C₁ * C₃)
    (fun t => by rw [abs_mul]; exact mul_le_mul (b1 _) (b2 _) (abs_nonneg _) hC1) fun t => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (b2 _) 2
      · rw [abs_mul]; exact mul_le_mul (b1 _) (b3 _) (abs_nonneg _) hC1

private lemma integral_add_const_mul_sum_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₀ f₁ f₂ f₃ f₄ : Ω → ℝ} (i0 : Integrable f₀ μ) (i1 : Integrable f₁ μ)
    (i2 : Integrable f₂ μ) (i3 : Integrable f₃ μ) (i4 : Integrable f₄ μ) (k c r : ℝ) :
    ∫ x, (f₀ x + k * (f₁ x * c + f₂ x + f₃ x + f₄ x * r)) ∂μ
      = ∫ x, f₀ x ∂μ + k * ((∫ x, f₁ x ∂μ) * c + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ
          + (∫ x, f₄ x ∂μ) * r) := by
  have j1 := i1.mul_const c
  have j4 := i4.mul_const r
  have j12 : Integrable (fun x => f₁ x * c + f₂ x) μ := j1.add i2
  have j123 : Integrable (fun x => f₁ x * c + f₂ x + f₃ x) μ := j12.add i3
  have j : Integrable (fun x => f₁ x * c + f₂ x + f₃ x + f₄ x * r) μ := j123.add j4
  rw [integral_add i0 (j.const_mul k), integral_const_mul, integral_add j123 j4,
    integral_add j12 i3, integral_add j1 i2, integral_mul_const, integral_mul_const]

/-- **The Gaussian tangent kernel metric**, Eq. (J.157), for an activation with bounded derivatives
`φ₁, …, φ₄`, weights `σ g` and a fixed bias `b`. -/
theorem integral_tangentKernelMetric_stdGaussian (u v x : E) (σ ξ b : ℝ)
    {φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt φ₁ (φ₂ t) t)
    (h2 : ∀ t, HasDerivAt φ₂ (φ₃ t) t) (h3 : ∀ t, HasDerivAt φ₃ (φ₄ t) t)
    {C₁ C₂ C₃ C₄ : ℝ} (b1 : ∀ t, |φ₁ t| ≤ C₁) (b2 : ∀ t, |φ₂ t| ≤ C₂)
    (b3 : ∀ t, |φ₃ t| ≤ C₃) (b4 : ∀ t, |φ₄ t| ≤ C₄) :
    let z : E → ℝ := fun g => ⟪σ • g, x⟫ + b
    let A := ∫ g, φ₁ (z g) ^ 2 ∂stdGaussian E
    let B := ∫ g, φ₂ (z g) ^ 2 ∂stdGaussian E
    let C := ∫ g, (φ₂ (z g) ^ 2 + φ₁ (z g) * φ₃ (z g)) ∂stdGaussian E
    let D := ∫ g, (φ₃ (z g) ^ 2 + φ₂ (z g) * φ₄ (z g)) ∂stdGaussian E
    ∫ g, (φ₁ (z g) ^ 2 * (⟪σ • g, u⟫ * ⟪σ • g, v⟫)
        + ξ ^ 2 * (φ₂ (z g) ^ 2 * (⟪σ • g, u⟫ * ⟪σ • g, v⟫) * (1 + ‖x‖ ^ 2)
          + φ₁ (z g) * φ₂ (z g) * ⟪σ • g, u⟫ * ⟪x, v⟫
          + φ₁ (z g) * φ₂ (z g) * ⟪σ • g, v⟫ * ⟪x, u⟫
          + φ₁ (z g) ^ 2 * ⟪u, v⟫)) ∂stdGaussian E
      = ((σ ^ 2 + ξ ^ 2) * A + σ ^ 2 * ξ ^ 2 * B * (1 + ‖x‖ ^ 2)) * ⟪u, v⟫
        + 2 * σ ^ 2 * ((σ ^ 2 + ξ ^ 2) * C + σ ^ 2 * ξ ^ 2 * D * (1 + ‖x‖ ^ 2))
          * (⟪x, u⟫ * ⟪x, v⟫) := by
  intro z A B C D
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans (b1 0)
  have hz' : ∀ g : E, ⟪σ • g, x⟫ = ⟪σ • x, g⟫ := fun g => by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm]
  have hz : ∀ g : E, z g = ⟪σ • x, g⟫ + b := fun g => by simp only [z, hz']
  have hg : ∀ g w : E, ⟪σ • g, w⟫ = σ * ⟪w, g⟫ := fun g w => by
    rw [real_inner_smul_left, real_inner_comm]
  have hm : ∀ f f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) → Measurable f := fun f f' hf =>
    (Differentiable.continuous fun t => (hf t).differentiableAt).measurable
  have m1 := hm _ _ h1; have m2 := hm _ _ h2
  have mz : Measurable fun g : E => ⟪σ • x, g⟫ + b := by fun_prop
  have hcross : ∀ t, |φ₁ t * φ₂ t| ≤ C₁ * C₂ := fun t => by
    rw [abs_mul]; exact mul_le_mul (b1 t) (b2 t) (abs_nonneg _) hC1
  have hsq : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ t, |f t| ≤ c) → ∀ t, |f t ^ 2| ≤ c ^ 2 :=
    fun f c h t => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h t) 2
  have i1 := integrable_bounded_mul_inner_mul_inner (E := E)
    (f := fun t => φ₁ (t + b) ^ 2) (by fun_prop) (fun t => hsq _ _ b1 _) (σ • x) u v
  have i2 := integrable_bounded_mul_inner_mul_inner (E := E)
    (f := fun t => φ₂ (t + b) ^ 2) (by fun_prop) (fun t => hsq _ _ b2 _) (σ • x) u v
  have i3 : ∀ w : E, Integrable
      (fun g => ⟪w, g⟫ * (φ₁ (⟪σ • x, g⟫ + b) * φ₂ (⟪σ • x, g⟫ + b))) (stdGaussian E) :=
    fun w => ((IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ w) 2 (by simp)).integrable
      one_le_two).mul_bdd (c := C₁ * C₂) ((m1.comp mz).mul (m2.comp mz)).aestronglyMeasurable
        (ae_of_all _ fun g => hcross _)
  have i4 : Integrable (fun g => φ₁ (⟪σ • x, g⟫ + b) ^ 2) (stdGaussian E) :=
    Integrable.of_bound ((m1.comp mz).pow_const 2).aestronglyMeasurable (C₁ ^ 2)
      (ae_of_all _ fun g => hsq _ _ b1 _)
  have s1 := integral_sq_deriv_mul_inner_mul_inner_stdGaussian u v x σ b h1 h2 b1 b2 b3
  have s2 := integral_sq_deriv_mul_inner_mul_inner_stdGaussian u v x σ b h2 h3 b2 b3 b4
  simp only [hz', hg _ u, hg _ v] at s1 s2
  simp only [hz, hg _ u, hg _ v]
  have j1 : Integrable (fun g => φ₁ (⟪σ • x, g⟫ + b) ^ 2 * (σ * ⟪u, g⟫ * (σ * ⟪v, g⟫)))
      (stdGaussian E) := (i1.const_mul (σ ^ 2)).congr (ae_of_all _ fun g => by ring)
  have j2 : Integrable (fun g => φ₂ (⟪σ • x, g⟫ + b) ^ 2 * (σ * ⟪u, g⟫ * (σ * ⟪v, g⟫)))
      (stdGaussian E) := (i2.const_mul (σ ^ 2)).congr (ae_of_all _ fun g => by ring)
  have j3 : ∀ w w' : E, Integrable (fun g => φ₁ (⟪σ • x, g⟫ + b) * φ₂ (⟪σ • x, g⟫ + b)
      * (σ * ⟪w, g⟫) * ⟪x, w'⟫) (stdGaussian E) := fun w w' =>
    ((i3 w).const_mul (σ * ⟪x, w'⟫)).congr (ae_of_all _ fun g => by ring)
  have v3 : ∀ w w' : E, ∫ g, φ₁ (⟪σ • x, g⟫ + b) * φ₂ (⟪σ • x, g⟫ + b)
      * (σ * ⟪w, g⟫) * ⟪x, w'⟫ ∂stdGaussian E = σ ^ 2 * C * (⟪x, w⟫ * ⟪x, w'⟫) := fun w w' => by
    rw [integral_congr_ae (g := fun g => σ * ⟪x, w'⟫
      * (⟪w, g⟫ * (φ₁ (⟪σ • x, g⟫ + b) * φ₂ (⟪σ • x, g⟫ + b))))
      (ae_of_all _ fun g => by ring), integral_const_mul,
      integral_inner_mul_deriv_mul_deriv w (σ • x) b h1 h2 b1 b2 b3, real_inner_smul_right,
      real_inner_comm w]
    simp only [C, hz]
    ring
  rw [integral_add_const_mul_sum_four j1 j2 (j3 u v) (j3 v u) i4, v3, v3, s1, s2]
  simp only [A, B, C, D, hz]
  ring

/-- **The derivative of the isotropic part of the tangent kernel metric**, Eq. (J.158). Here
`s = ‖x‖²` and the preactivation is `σ √s Z + b`; this gives Eq. (J.159). -/
theorem hasDerivAt_tangentKernelMetric_isotropic (ξ b : ℝ) {σ s : ℝ} (hσ : σ ≠ 0) (hs : 0 < s)
    {φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt φ₁ (φ₂ t) t)
    (h2 : ∀ t, HasDerivAt φ₂ (φ₃ t) t) (h3 : ∀ t, HasDerivAt φ₃ (φ₄ t) t)
    {C₁ C₂ C₃ C₄ : ℝ} (b1 : ∀ t, |φ₁ t| ≤ C₁) (b2 : ∀ t, |φ₂ t| ≤ C₂)
    (b3 : ∀ t, |φ₃ t| ≤ C₃) (b4 : ∀ t, |φ₄ t| ≤ C₄) :
    let E : (ℝ → ℝ) → ℝ → ℝ := fun f s => ∫ z, f (√(σ ^ 2 * s) * z + b) ∂gaussianReal 0 1
    HasDerivAt (fun s => (σ ^ 2 + ξ ^ 2) * E (fun t => φ₁ t ^ 2) s
        + σ ^ 2 * ξ ^ 2 * E (fun t => φ₂ t ^ 2) s * (1 + s))
      (σ ^ 2 * ((σ ^ 2 + ξ ^ 2) * E (fun t => φ₂ t ^ 2 + φ₁ t * φ₃ t) s
          + σ ^ 2 * ξ ^ 2 * E (fun t => φ₃ t ^ 2 + φ₂ t * φ₄ t) s * (1 + s))
        + σ ^ 2 * ξ ^ 2 * E (fun t => φ₂ t ^ 2) s) s := by
  intro E
  have hv : 0 < σ ^ 2 * s := by positivity
  have key : ∀ (f g k : ℝ → ℝ), (∀ t, HasDerivAt f (g t) t) → (∀ t, HasDerivAt g (k t) t) →
      ∀ Cf Cg Ck : ℝ, (∀ t, |f t| ≤ Cf) → (∀ t, |g t| ≤ Cg) → (∀ t, |k t| ≤ Ck) →
      HasDerivAt (E fun t => f t ^ 2) (σ ^ 2 * E (fun t => g t ^ 2 + f t * k t) s) s := by
    intro f g k hf hg Cf Cg Ck bf bg bk
    have hd : ∀ t, HasDerivAt (fun t => f t ^ 2) (2 * (f t * g t)) t := fun t =>
      ((hf t).fun_pow 2).congr_deriv (by ring)
    have hd' : ∀ t, HasDerivAt (fun t => 2 * (f t * g t)) (2 * (g t ^ 2 + f t * k t)) t :=
      fun t => (((hf t).mul (hg t)).const_mul 2).congr_deriv (by ring)
    have hb : ∀ t, ‖2 * (g t ^ 2 + f t * k t)‖ ≤ 2 * (Cg ^ 2 + Cf * Ck) * (1 + |t|) ^ 0 :=
      fun t => by
        rw [pow_zero, mul_one, norm_mul, Real.norm_two]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) two_pos.le
        · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (bg t) 2
        · rw [norm_mul]
          exact mul_le_mul (bf t) (bk t) (norm_nonneg _) ((abs_nonneg _).trans (bf t))
    refine ((hasDerivAt_integral_comp_sqrt_mul_add_gaussianReal hd hd' hb b hv).comp s
      ((hasDerivAt_id s).const_mul (σ ^ 2))).congr_deriv ?_
    rw [integral_const_mul, smul_eq_mul]
    simp only [E]
    ring
  have hA := key φ₁ φ₂ φ₃ h1 h2 C₁ C₂ C₃ b1 b2 b3
  have hB := key φ₂ φ₃ φ₄ h2 h3 C₂ C₃ C₄ b2 b3 b4
  refine ((hA.const_mul (σ ^ 2 + ξ ^ 2)).add
    ((hB.const_mul (σ ^ 2 * ξ ^ 2)).mul ((hasDerivAt_id s).const_add 1))).congr_deriv ?_
  simp only [id]
  ring

end ProbabilityTheory
