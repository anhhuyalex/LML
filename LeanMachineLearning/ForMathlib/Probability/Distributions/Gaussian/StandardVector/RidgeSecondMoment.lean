/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Independence.Integration
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Second moments of a standard Gaussian vector weighted by a ridge function

For a standard Gaussian vector `g` and `Z = ⟪x, g⟫`, the second moment `𝔼 [⟪a, g⟫ ⟪c, g⟫ f Z]` is
`⟪a, c⟫ 𝔼 f Z + ⟪a, x⟫ ⟪c, x⟫ / ‖x‖⁴ · 𝔼 [(Z² - ‖x‖²) f Z]`. No differentiability of `f` is used:
the part of `a` orthogonal to `x` gives a linear form independent of `Z`.

With `f = φ'²` this is the metric induced on input space by an infinitely wide shallow network
with activation `φ` (Zavatone-Veth thesis, (16.13)).

## Main results

* `ProbabilityTheory.integral_inner_mul_inner_mul_comp_inner_stdGaussian`: measurable `f`.
* `ProbabilityTheory.integral_inner_mul_inner_mul_comp_inner_stdGaussian_of_hasDerivAt`: Stein's
  lemma applied twice, `⟪u, v⟫ E h + ⟪u, a⟫ ⟪v, a⟫ E h''`.
* `ProbabilityTheory.integral_sq_deriv_mul_inner_mul_inner_stdGaussian`: the Gaussian process metric
  of a shallow network, thesis (J.96).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : ℝ → ℝ} {x : E}

/-- The diagonal case of `integral_inner_mul_inner_mul_comp_inner_stdGaussian`, for a direction
`a = β x + u` with `u` orthogonal to `x`. -/
private lemma integral_sq_inner_smul_add {β : ℝ} {u : E} (hu : ⟪x, u⟫ = 0) (hf : Measurable f)
    (h0 : Integrable (fun g => f ⟪x, g⟫) (stdGaussian E))
    (h2 : Integrable (fun g => ⟪x, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E)) :
    Integrable (fun g => ⟪β • x + u, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E) ∧
    ∫ g, ⟪β • x + u, g⟫ ^ 2 * f ⟪x, g⟫ ∂stdGaussian E =
      β ^ 2 * ∫ g, ⟪x, g⟫ ^ 2 * f ⟪x, g⟫ ∂stdGaussian E +
        ‖u‖ ^ 2 * ∫ g, f ⟪x, g⟫ ∂stdGaussian E := by
  have h1 : Integrable (fun g => ⟪x, g⟫ * f ⟪x, g⟫) (stdGaussian E) := by
    have hm : Measurable fun g : E => ⟪x, g⟫ := by fun_prop
    refine (h0.norm.add h2.norm).mono' (hm.mul (hf.comp hm)).aestronglyMeasurable
      (.of_forall fun g => ?_)
    have h : |⟪x, g⟫| ≤ 1 + ⟪x, g⟫ ^ 2 := by
      nlinarith [sq_abs ⟪x, g⟫, sq_nonneg (|⟪x, g⟫| - 1)]
    simp only [Pi.add_apply, norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)
  have hind : IndepFun (fun g => ⟪u, g⟫) (fun g => ⟪x, g⟫) (stdGaussian E) := by
    have hG : HasGaussianLaw (fun g => (⟪u, g⟫, ⟪x, g⟫)) (stdGaussian E) :=
      (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
        ((innerSL ℝ u).prod (innerSL ℝ x))
    refine hG.indepFun_of_covariance_eq_zero ?_
    have hu2 := IsGaussian.memLp_two_fun_id (μ := stdGaussian E)
    rw [covariance_eq_sub (hu2.const_inner u) (hu2.const_inner x)]
    simp only [Pi.mul_apply, integral_inner_mul_inner_stdGaussian, real_inner_comm x u, hu,
      zero_sub, neg_eq_zero, mul_eq_zero]
    exact Or.inl (integral_strongDual_stdGaussian (innerSL ℝ u))
  have hU0 : ∫ g, ⟪u, g⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ u)
  have hU2 : ∫ g, ⟪u, g⟫ ^ 2 ∂stdGaussian E = ‖u‖ ^ 2 := by
    simp only [sq ⟪u, _⟫, integral_inner_mul_inner_stdGaussian, real_inner_self_eq_norm_sq]
  have hUi : Integrable (fun g => ⟪u, g⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).const_inner u
  have hU2i : Integrable (fun g => ⟪u, g⟫ ^ 2) (stdGaussian E) :=
    ((IsGaussian.memLp_two_fun_id (μ := stdGaussian E)).const_inner u).integrable_sq
  have hi1 : IndepFun (fun g => ⟪u, g⟫) (fun g => ⟪x, g⟫ * f ⟪x, g⟫) (stdGaussian E) :=
    hind.comp (φ := id) (ψ := fun z => z * f z) measurable_id (by fun_prop)
  have hi2 : IndepFun (fun g => ⟪u, g⟫ ^ 2) (fun g => f ⟪x, g⟫) (stdGaussian E) :=
    hind.comp (φ := fun z => z ^ 2) (by fun_prop) hf
  have hsplit (g : E) : ⟪β • x + u, g⟫ ^ 2 * f ⟪x, g⟫ =
      β ^ 2 * (⟪x, g⟫ ^ 2 * f ⟪x, g⟫) + 2 * β * (⟪u, g⟫ * (⟪x, g⟫ * f ⟪x, g⟫)) +
        ⟪u, g⟫ ^ 2 * f ⟪x, g⟫ := by
    rw [inner_add_left, real_inner_smul_left]
    ring
  have hA : Integrable (fun g => ⟪u, g⟫ * (⟪x, g⟫ * f ⟪x, g⟫)) (stdGaussian E) :=
    IndepFun.integrable_mul hi1 hUi h1
  have hB : Integrable (fun g => ⟪u, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E) :=
    IndepFun.integrable_mul hi2 hU2i h0
  simp only [hsplit]
  refine ⟨((h2.const_mul _).add (hA.const_mul _)).add hB, ?_⟩
  rw [integral_add ?_ hB, integral_add (h2.const_mul _) (hA.const_mul _), integral_const_mul,
    integral_const_mul,
    IndepFun.integral_fun_mul_eq_mul_integral hi1 hUi.aestronglyMeasurable h1.aestronglyMeasurable,
    IndepFun.integral_fun_mul_eq_mul_integral hi2 hU2i.aestronglyMeasurable h0.aestronglyMeasurable,
    hU0, hU2]
  · ring
  · exact (h2.const_mul _).add (hA.const_mul _)

private lemma integral_sq_inner_mul_comp_inner (a : E) (hx : x ≠ 0) (hf : Measurable f)
    (h0 : Integrable (fun g => f ⟪x, g⟫) (stdGaussian E))
    (h2 : Integrable (fun g => ⟪x, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E)) :
    Integrable (fun g => ⟪a, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E) ∧
    ∫ g, ⟪a, g⟫ ^ 2 * f ⟪x, g⟫ ∂stdGaussian E =
      ‖a‖ ^ 2 * ∫ g, f ⟪x, g⟫ ∂stdGaussian E +
        ⟪a, x⟫ ^ 2 / ‖x‖ ^ 4 * ∫ g, (⟪x, g⟫ ^ 2 - ‖x‖ ^ 2) * f ⟪x, g⟫ ∂stdGaussian E := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set β := ⟪a, x⟫ / ‖x‖ ^ 2 with hβ
  set u := a - β • x with hu
  have hxu : ⟪x, u⟫ = 0 := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hβ,
      real_inner_comm x a]
    field_simp
    ring
  have ha : β • x + u = a := by rw [hu]; abel
  have hnorm : ‖u‖ ^ 2 = ‖a‖ ^ 2 - β ^ 2 * ‖x‖ ^ 2 := by
    rw [hu, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hβ]
    field_simp
    ring
  have h := integral_sq_inner_smul_add (β := β) hxu hf h0 h2
  rw [ha] at h
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [sub_mul]
  rw [integral_sub h2 (h0.const_mul _), integral_const_mul, hnorm, hβ]
  field_simp
  ring

/-- **Second moments of a standard Gaussian vector weighted by a function of one linear form.**
The formula also holds for `x = 0`, where the second term vanishes. -/
theorem integral_inner_mul_inner_mul_comp_inner_stdGaussian (a c : E) (hf : Measurable f)
    (h0 : Integrable (fun g => f ⟪x, g⟫) (stdGaussian E))
    (h2 : Integrable (fun g => ⟪x, g⟫ ^ 2 * f ⟪x, g⟫) (stdGaussian E)) :
    ∫ g, ⟪a, g⟫ * ⟪c, g⟫ * f ⟪x, g⟫ ∂stdGaussian E =
      ⟪a, c⟫ * ∫ g, f ⟪x, g⟫ ∂stdGaussian E +
        ⟪a, x⟫ * ⟪c, x⟫ / ‖x‖ ^ 4 *
          ∫ g, (⟪x, g⟫ ^ 2 - ‖x‖ ^ 2) * f ⟪x, g⟫ ∂stdGaussian E := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [inner_zero_left, inner_zero_right, mul_zero, zero_div, zero_mul, add_zero]
    rw [integral_mul_const, integral_inner_mul_inner_stdGaussian, integral_const, probReal_univ,
      one_smul]
  have hp := integral_sq_inner_mul_comp_inner (a + c) hx hf h0 h2
  have hm := integral_sq_inner_mul_comp_inner (a - c) hx hf h0 h2
  have hpol (g : E) : ⟪a, g⟫ * ⟪c, g⟫ * f ⟪x, g⟫ =
      4⁻¹ * (⟪a + c, g⟫ ^ 2 * f ⟪x, g⟫ - ⟪a - c, g⟫ ^ 2 * f ⟪x, g⟫) := by
    rw [inner_add_left, inner_sub_left]
    ring
  simp only [hpol]
  rw [integral_const_mul, integral_sub hp.1 hm.1, hp.2, hm.2, norm_add_sq_real,
    norm_sub_sq_real, inner_add_left, inner_sub_left]
  ring

/-- **Stein's lemma to second order**: the form of
`integral_inner_mul_inner_mul_comp_inner_stdGaussian` for a twice differentiable `h`. -/
theorem integral_inner_mul_inner_mul_comp_inner_stdGaussian_of_hasDerivAt (u v a : E) {h h' h'' :
  ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : ∀ t, HasDerivAt h' (h'' t) t)
    {C c : ℝ} (h0 : ∀ t, |h t| ≤ C * Real.exp (c * |t|))
    (h1 : ∀ t, |h' t| ≤ C * Real.exp (c * |t|)) (h2 : ∀ t, |h'' t| ≤ C * Real.exp (c * |t|)) :
    ∫ g, ⟪u, g⟫ * (⟪v, g⟫ * h ⟪a, g⟫) ∂stdGaussian E
      = ⟪u, v⟫ * ∫ g, h ⟪a, g⟫ ∂stdGaussian E
        + ⟪u, a⟫ * ⟪v, a⟫ * ∫ g, h'' ⟪a, g⟫ ∂stdGaussian E := by
  have hL : ∀ w : E, MemLp (fun g => ⟪w, g⟫) 2 (stdGaussian E) := fun w =>
    IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ w) 2 (by simp)
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  have hh'c : Continuous h' := continuous_iff_continuousAt.2 fun t => (hh' t).continuousAt
  have hX : HasGaussianLaw (fun g : E => ⟪a, g⟫) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (innerSL ℝ a)
  have hb : ∀ f : ℝ → ℝ, Continuous f → (∀ t, |f t| ≤ C * Real.exp (c * |t|)) →
      MemLp (fun g : E => f ⟪a, g⟫) 2 (stdGaussian E) := fun f hf hC =>
    hX.memLp_comp_of_abs_le_exp hf.measurable hC (by simp)
  have hF : ∀ g : E, HasFDerivAt (fun g => ⟪v, g⟫ * h ⟪a, g⟫)
      (⟪v, g⟫ • h' ⟪a, g⟫ • innerSL ℝ a + h ⟪a, g⟫ • innerSL ℝ v) g := fun g =>
    (innerSL ℝ v).hasFDerivAt.mul ((hh _).comp_hasFDerivAt g (innerSL ℝ a).hasFDerivAt)
  have hfd : (fun g => fderiv ℝ (fun g => ⟪v, g⟫ * h ⟪a, g⟫) g u)
      = fun g => ⟪a, u⟫ * (⟪v, g⟫ * h' ⟪a, g⟫) + ⟪v, u⟫ * h ⟪a, g⟫ := funext fun g => by
    rw [(hF g).fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hi1 : Integrable (fun g : E => ⟪v, g⟫ * h' ⟪a, g⟫) (stdGaussian E) :=
    (hL v).integrable_mul (hb h' hh'c h1)
  have hi0 : Integrable (fun g : E => h ⟪a, g⟫) (stdGaussian E) :=
    (hb h hhc h0).integrable one_le_two
  have hi2 : Integrable (fun g : E => ⟪u, g⟫ * (⟪v, g⟫ * h ⟪a, g⟫)) (stdGaussian E) := by
    have hL4 : ∀ w : E, MemLp (fun g => ⟪w, g⟫) 4 (stdGaussian E) := fun w =>
      IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ w) 4 (by simp)
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp)
        (by simp)]
      norm_num⟩
    exact (((hL4 v).mul (hL4 u) (r := 2)).integrable_mul (hb h hhc h0)).congr
      (ae_of_all _ fun g => by simp only [Pi.mul_apply]; ring)
  have key := TauCeti.Probability.integral_inner_smul_stdGaussian u
    (F := fun g => ⟪v, g⟫ * h ⟪a, g⟫) (fun g => (hF g).differentiableAt)
    (by simpa only [smul_eq_mul] using hi2)
    (by rw [hfd]; exact (hi1.const_mul _).add (hi0.const_mul _))
  simp only [smul_eq_mul] at key
  rw [key, hfd, integral_add (hi1.const_mul _) (hi0.const_mul _), integral_const_mul,
    integral_const_mul, integral_inner_mul_comp_inner_stdGaussian v a hh' h1 h2,
    real_inner_comm u a, real_inner_comm u v]
  ring

/-- **The Gaussian process metric of a shallow network**, Eq. (J.96): for weights `w = σ g` and
`h = φ'²`, `h'' = 2 (φ''² + φ' φ''')`. -/
theorem integral_sq_deriv_mul_inner_mul_inner_stdGaussian (u v x : E) (σ b : ℝ)
    {φ₁ φ₂ φ₃ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt φ₁ (φ₂ t) t) (h2 : ∀ t, HasDerivAt φ₂ (φ₃ t) t)
    {C c : ℝ} (hc : 0 ≤ c) (b1 : ∀ t, |φ₁ t| ≤ C * Real.exp (c * |t|))
    (b2 : ∀ t, |φ₂ t| ≤ C * Real.exp (c * |t|)) (b3 : ∀ t, |φ₃ t| ≤ C * Real.exp (c * |t|)) :
    ∫ g, φ₁ (⟪σ • g, x⟫ + b) ^ 2 * (⟪σ • g, u⟫ * ⟪σ • g, v⟫) ∂stdGaussian E
      = σ ^ 2 * (∫ g, φ₁ (⟪σ • g, x⟫ + b) ^ 2 ∂stdGaussian E) * ⟪u, v⟫
        + 2 * σ ^ 4 * (∫ g, (φ₂ (⟪σ • g, x⟫ + b) ^ 2
          + φ₁ (⟪σ • g, x⟫ + b) * φ₃ (⟪σ • g, x⟫ + b)) ∂stdGaussian E)
          * (⟪x, u⟫ * ⟪x, v⟫) := by
  set K := C * Real.exp (c * |b|)
  have t1 := abs_comp_add_le_exp hc b1 b
  have t2 := abs_comp_add_le_exp hc b2 b
  have t3 := abs_comp_add_le_exp hc b3 b
  have hz : ∀ g : E, ⟪σ • g, x⟫ = ⟪σ • x, g⟫ := fun g => by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm]
  have hg : ∀ g w : E, ⟪σ • g, w⟫ = σ * ⟪w, g⟫ := fun g w => by
    rw [real_inner_smul_left, real_inner_comm]
  have key := integral_inner_mul_inner_mul_comp_inner_stdGaussian_of_hasDerivAt u v (σ • x)
    (h := fun t => φ₁ (t + b) ^ 2) (h' := fun t => 2 * (φ₁ (t + b) * φ₂ (t + b)))
    (h'' := fun t => 2 * (φ₂ (t + b) ^ 2 + φ₁ (t + b) * φ₃ (t + b)))
    (fun t => (((h1 _).comp_add_const t b).fun_pow 2).congr_deriv (by ring))
    (fun t => ((((h1 _).comp_add_const t b).mul ((h2 _).comp_add_const t b)).const_mul
      2).congr_deriv (by ring))
    (C := 4 * K ^ 2) (c := 2 * c)
    (fun t => by
      rw [sq]
      refine (abs_mul_le_exp (t1 t) (t1 t)).trans ?_
      gcongr
      linarith [sq_nonneg K])
    (fun t => by
      rw [abs_mul, abs_two, show 4 * K ^ 2 * Real.exp (2 * c * |t|)
        = 2 * (2 * (K ^ 2 * Real.exp (2 * c * |t|))) by ring]
      refine mul_le_mul_of_nonneg_left ((abs_mul_le_exp (t1 t) (t2 t)).trans ?_)
        zero_le_two
      linarith [show 0 ≤ K ^ 2 * Real.exp (2 * c * |t|) by positivity])
    fun t => by
      rw [abs_mul, abs_two, show 4 * K ^ 2 * Real.exp (2 * c * |t|)
        = 2 * (K ^ 2 * Real.exp (2 * c * |t|) + K ^ 2 * Real.exp (2 * c * |t|)) by ring]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) zero_le_two
      · rw [sq]; exact abs_mul_le_exp (t2 t) (t2 t)
      · exact abs_mul_le_exp (t1 t) (t3 t)
  have hl : (∫ g, φ₁ (⟪σ • g, x⟫ + b) ^ 2 * (⟪σ • g, u⟫ * ⟪σ • g, v⟫) ∂stdGaussian E)
      = σ ^ 2 * ∫ g, ⟪u, g⟫ * (⟪v, g⟫ * φ₁ (⟪σ • x, g⟫ + b) ^ 2) ∂stdGaussian E := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun g => by
      beta_reduce
      rw [hz, hg g u, hg g v]
      ring)
  rw [hl, key]
  simp only [hz, real_inner_smul_right, integral_const_mul, real_inner_comm x]
  ring

end ProbabilityTheory
