/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Differentiating a feature kernel under the integral

For the kernel `k(x, y) = ∫ Φ_ω(x) Φ_ω(y) dμ(ω)` of a family of random features the mixed
derivative is `∂ₓ∂ᵧ k(x, y) [u, v] = ∫ DΦ_ω(x) u * DΦ_ω(y) v dμ`, provided the features are
square integrable and have derivatives bounded by a square integrable function of `ω` on an open
convex set containing `x` and `y`. At `y = x`
this is the metric induced by the kernel on the input space.

For the features `φ(ℓ_ω x + b_ω)` of a shallow network with random weights and biases this is the
metric `E [φ'² (w ⋅ u)(w ⋅ v)]` of Eqs. (J.90)–(J.94) of J. Zavatone-Veth, *Statistical mechanics
of Bayesian inference and learning in neural networks* (2024), going back to C. J. C. Burges,
*Geometry and invariance in kernel based methods* (1999).

## Main results

* `MeasureTheory.fderiv_fderiv_integral_mul`: general features.
* `MeasureTheory.fderiv_fderiv_integral_comp_mul_comp`: shallow network features.
-/

public section

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {U : Set E}

/-- The derivative of `y ↦ ∫ g Φ_y` under the integral. -/
private lemma hasFDerivAt_integral_mul_feature {Φ : Ω → E → ℝ} {Φ' : Ω → E → StrongDual ℝ E}
    {L g : Ω → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U) (hΦ : ∀ x ∈ U, MemLp (fun ω => Φ ω x) 2 μ)
    (hΦ'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => Φ' ω x) μ)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ U, HasFDerivAt (Φ ω) (Φ' ω x) x)
    (hL : ∀ᵐ ω ∂μ, ∀ x ∈ U, ‖Φ' ω x‖ ≤ L ω)
    (hL2 : MemLp L 2 μ) (hg : MemLp g 2 μ) {y : E} (hy : y ∈ U) :
    HasFDerivAt (fun y => ∫ ω, g ω * Φ ω y ∂μ) (∫ ω, g ω • Φ' ω y ∂μ) y := by
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (bound := fun ω => ‖g ω‖ * L ω)
    (hU.mem_nhds hy) (Filter.mem_of_superset (hU.mem_nhds hy) fun x hx =>
      hg.aestronglyMeasurable.mul (hΦ x hx).aestronglyMeasurable)
    (hg.integrable_mul (hΦ y hy)) (hg.aestronglyMeasurable.smul (hΦ'm y hy)) ?_
    (hg.norm.integrable_mul hL2) (hd.mono fun ω h => (h y hy).const_mul (g ω))).2
  filter_upwards [hd, hL] with ω hd hL
  have h0 : 0 ≤ L ω := (norm_nonneg _).trans (hL y hy)
  refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hd x hx).hasFDerivWithinAt) hL hUc hz hx
  simp only [Pi.mul_apply]
  rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg (norm_nonneg _) h0), dist_eq_norm,
    dist_eq_norm, ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private lemma integrable_smul_feature {Φ' : Ω → E → StrongDual ℝ E} {L g : Ω → ℝ}
    (hΦ'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => Φ' ω x) μ)
    (hL : ∀ᵐ ω ∂μ, ∀ x ∈ U, ‖Φ' ω x‖ ≤ L ω)
    (hL2 : MemLp L 2 μ) (hg : MemLp g 2 μ) {z : E} (hz : z ∈ U) :
    Integrable (fun ω => g ω • Φ' ω z) μ := by
  refine Integrable.mono' (hg.norm.integrable_mul hL2)
    (hg.aestronglyMeasurable.smul (hΦ'm z hz)) (hL.mono fun ω h => ?_)
  rw [norm_smul, Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)

/-- **The mixed derivative of a feature kernel** passes under the integral. -/
theorem fderiv_fderiv_integral_mul {Φ : Ω → E → ℝ} {Φ' : Ω → E → StrongDual ℝ E} {L : Ω → ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hΦ : ∀ x ∈ U, MemLp (fun ω => Φ ω x) 2 μ)
    (hΦ'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => Φ' ω x) μ)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ U, HasFDerivAt (Φ ω) (Φ' ω x) x)
    (hL : ∀ᵐ ω ∂μ, ∀ x ∈ U, ‖Φ' ω x‖ ≤ L ω)
    (hL2 : MemLp L 2 μ) {x y : E} (hx : x ∈ U) (hy : y ∈ U) (u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => ∫ ω, Φ ω x * Φ ω y ∂μ) y v) x u
      = ∫ ω, Φ' ω x u * Φ' ω y v ∂μ := by
  have h1 : ∀ x ∈ U, fderiv ℝ (fun y => ∫ ω, Φ ω x * Φ ω y ∂μ) y v
      = ∫ ω, Φ' ω y v * Φ ω x ∂μ := fun x hx => by
    rw [(hasFDerivAt_integral_mul_feature hU hUc hΦ hΦ'm hd hL hL2 (hΦ x hx) hy).fderiv,
      ContinuousLinearMap.integral_apply (integrable_smul_feature hΦ'm hL hL2 (hΦ x hx) hy)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [smul_apply, smul_eq_mul]
    ring
  have hg : MemLp (fun ω => Φ' ω y v) 2 μ := by
    refine MemLp.of_le (hL2.mul_const ‖v‖)
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable (hΦ'm y hy))
      (hL.mono fun ω h => ?_)
    refine ((Φ' ω y).le_opNorm v).trans (le_trans ?_ (le_abs_self _))
    exact mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _)
  rw [Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hU.mem_nhds hx) h1),
    (hasFDerivAt_integral_mul_feature hU hUc hΦ hΦ'm hd hL hL2 hg hx).fderiv,
    ContinuousLinearMap.integral_apply (integrable_smul_feature hΦ'm hL hL2 hg hx)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [smul_apply, smul_eq_mul]
  ring

/-- **The metric of a shallow network kernel**: square integrable weights `ℓ` and biases `b`, and
an activation with bounded derivative. -/
theorem fderiv_fderiv_integral_comp_mul_comp [IsFiniteMeasure μ] {ℓ : Ω → StrongDual ℝ E}
    {b : Ω → ℝ} {φ : ℝ → ℝ} {C : NNReal} (hℓ : MemLp ℓ 2 μ) (hb : MemLp b 2 μ)
    (hφ : Differentiable ℝ φ) (hC : ∀ z, ‖deriv φ z‖₊ ≤ C) (x y u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => ∫ ω, φ (ℓ ω x + b ω) * φ (ℓ ω y + b ω) ∂μ) y v) x u
      = ∫ ω, deriv φ (ℓ ω x + b ω) * deriv φ (ℓ ω y + b ω) * (ℓ ω u * ℓ ω v) ∂μ := by
  have hz : ∀ x : E, AEStronglyMeasurable (fun ω => ℓ ω x + b ω) μ := fun x =>
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_aestronglyMeasurable
      hℓ.aestronglyMeasurable).add hb.aestronglyMeasurable
  have hΦ : ∀ x : E, MemLp (fun ω => φ (ℓ ω x + b ω)) 2 μ := fun x => by
    have h := (lipschitzWith_of_nnNorm_deriv_le hφ hC).sub (LipschitzWith.const (φ 0))
    rw [add_zero] at h
    have hm : MemLp (fun ω => ℓ ω x + b ω) 2 μ := by
      exact ((ContinuousLinearMap.apply ℝ ℝ x).comp_memLp' hℓ).add hb
    exact ((h.comp_memLp (sub_self _) hm).add (memLp_const (φ 0))).ae_eq
      (ae_of_all _ fun ω => by simp)
  rw [fderiv_fderiv_integral_mul (Φ := fun ω x => φ (ℓ ω x + b ω))
    (Φ' := fun ω x => deriv φ (ℓ ω x + b ω) • ℓ ω) (L := fun ω => (C : ℝ) * ‖ℓ ω‖)
    isOpen_univ convex_univ (fun x _ => hΦ x)
    (fun x _ => (((measurable_deriv φ).comp_aemeasurable
      (hz x).aemeasurable).aestronglyMeasurable).smul hℓ.aestronglyMeasurable)
    (ae_of_all _ fun ω x _ =>
      (hφ _).hasDerivAt.comp_hasFDerivAt x ((ℓ ω).hasFDerivAt.add_const (b ω)))
    (ae_of_all _ fun ω x _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    (hℓ.norm.const_mul (C : ℝ)) (Set.mem_univ x) (Set.mem_univ y)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [smul_apply, smul_eq_mul]
  ring

end MeasureTheory
