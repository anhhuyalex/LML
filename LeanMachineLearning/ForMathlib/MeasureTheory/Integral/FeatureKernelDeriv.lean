/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Differentiating a feature kernel under the integral

For the kernel `k(x, y) = ∫ ⟪Φ_ω(x), Φ_ω(y)⟫ dμ(ω)` of a family of random features with values in a
real inner product space the mixed derivative is
`∂ₓ∂ᵧ k(x, y) [u, v] = ∫ ⟪DΦ_ω(x) u, DΦ_ω(y) v⟫ dμ`, provided the features are
square integrable, Lipschitz on an open set containing `x` and `y` with a square integrable
constant, and almost surely differentiable at `x` and `y`. At `y = x`
this is the metric induced by the kernel on the input space.

For the features `φ(ℓ_ω x + b_ω)` of a shallow network with random weights and biases this is the
metric `E [φ'² (w ⋅ u)(w ⋅ v)]` of Eqs. (J.90)–(J.94) of J. Zavatone-Veth, *Statistical mechanics
of Bayesian inference and learning in neural networks* (2024), going back to C. J. C. Burges,
*Geometry and invariance in kernel based methods* (1999).

## Main results

* `MeasureTheory.fderiv_fderiv_integral_inner`: general features.
* `MeasureTheory.fderiv_fderiv_integral_comp_mul_comp`: shallow network features.
* `MeasureTheory.fderiv_fderiv_integral_comp_mul_comp_of_absolutelyContinuous`: Lipschitz
  activations, such as the ReLU.
-/

public section

namespace MeasureTheory

variable {Ω E H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω} {U : Set E}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

private lemma integrable_comp_innerSL_feature {Φ' : Ω → E → E →L[ℝ] H} {L : Ω → ℝ} {g : Ω → H}
    (hΦ'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => Φ' ω x) μ)
    (hL2 : MemLp L 2 μ) (hg : MemLp g 2 μ) {z : E} (hz : z ∈ U)
    (hL : ∀ᵐ ω ∂μ, ‖Φ' ω z‖ ≤ L ω) :
    Integrable (fun ω => (innerSL ℝ (g ω)).comp (Φ' ω z)) μ := by
  have hc : Continuous fun p : H × (E →L[ℝ] H) => (innerSL ℝ p.1).comp p.2 :=
    ((innerSL ℝ).continuous.comp continuous_fst).clm_comp continuous_snd
  refine Integrable.mono' (hg.norm.integrable_mul hL2)
    (hc.comp_aestronglyMeasurable (hg.aestronglyMeasurable.prodMk (hΦ'm z hz)))
    (hL.mono fun ω h => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm, Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- Derivatives of a Lipschitz family are bounded by the Lipschitz constant. -/
private lemma ae_norm_fderiv_le {Φ : Ω → E → H} {Φ' : Ω → E → E →L[ℝ] H} {L : Ω → ℝ}
    (hU : IsOpen U) (hlip : ∀ᵐ ω ∂μ, LipschitzOnWith (Real.nnabs (L ω)) (Φ ω) U) {y : E}
    (hy : y ∈ U) (hd : ∀ᵐ ω ∂μ, HasFDerivAt (Φ ω) (Φ' ω y) y) :
    ∀ᵐ ω ∂μ, ‖Φ' ω y‖ ≤ |L ω| := by
  filter_upwards [hlip, hd] with ω h hd
  simpa using hd.le_of_lipschitzOn (hU.mem_nhds hy) h

/-- The derivative of `y ↦ ∫ ⟪g, Φ_y⟫` under the integral. -/
private lemma hasFDerivAt_integral_inner_feature {Φ : Ω → E → H} {Φ' : Ω → E → E →L[ℝ] H}
    {L : Ω → ℝ} {g : Ω → H} (hU : IsOpen U)
    (hΦ : ∀ x ∈ U, MemLp (fun ω => Φ ω x) 2 μ)
    (hΦ'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => Φ' ω x) μ)
    (hlip : ∀ᵐ ω ∂μ, LipschitzOnWith (Real.nnabs (L ω)) (Φ ω) U)
    (hL2 : MemLp L 2 μ) (hg : MemLp g 2 μ) {y : E} (hy : y ∈ U)
    (hd : ∀ᵐ ω ∂μ, HasFDerivAt (Φ ω) (Φ' ω y) y) :
    HasFDerivAt (fun y => ∫ ω, ⟪g ω, Φ ω y⟫ ∂μ)
      (∫ ω, (innerSL ℝ (g ω)).comp (Φ' ω y) ∂μ) y := by
  have hm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => ⟪g ω, Φ ω x⟫) μ := fun x hx =>
    AEStronglyMeasurable.inner (𝕜 := ℝ) hg.aestronglyMeasurable (hΦ x hx).aestronglyMeasurable
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (bound := fun ω => ‖g ω‖ * |L ω|)
    (hU.mem_nhds hy) (Filter.mem_of_superset (hU.mem_nhds hy) hm)
    (Integrable.mono' (hg.norm.integrable_mul (hΦ y hy).norm) (hm y hy)
      (ae_of_all _ fun ω => norm_inner_le_norm _ _))
    (integrable_comp_innerSL_feature (L := fun ω => |L ω|) hΦ'm hL2.abs hg hy
      (ae_norm_fderiv_le hU hlip hy hd)).aestronglyMeasurable ?_
    (hg.norm.integrable_mul hL2.abs)
    (hd.mono fun ω h => (innerSL ℝ (g ω)).hasFDerivAt.comp y h)).2
  filter_upwards [hlip] with ω hlip
  refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
  have h := hlip.dist_le_mul x hx z hz
  rw [Real.coe_nnabs, dist_eq_norm] at h
  rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)), dist_eq_norm,
    ← inner_sub_right, mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- **The mixed derivative of a feature kernel** passes under the integral, for features which are
Lipschitz on an open set with a square integrable constant and almost surely differentiable at the
two points. -/
theorem fderiv_fderiv_integral_inner {Φ : Ω → E → H} {Φ' : Ω → E → E →L[ℝ] H} {L : Ω → ℝ}
    (hU : IsOpen U) (hΦ : ∀ x ∈ U, MemLp (fun ω => Φ ω x) 2 μ)
    (hΦ'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => Φ' ω x) μ)
    (hlip : ∀ᵐ ω ∂μ, LipschitzOnWith (Real.nnabs (L ω)) (Φ ω) U)
    (hL2 : MemLp L 2 μ) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hdx : ∀ᵐ ω ∂μ, HasFDerivAt (Φ ω) (Φ' ω x) x)
    (hdy : ∀ᵐ ω ∂μ, HasFDerivAt (Φ ω) (Φ' ω y) y) (u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => ∫ ω, ⟪Φ ω x, Φ ω y⟫ ∂μ) y v) x u
      = ∫ ω, ⟪Φ' ω x u, Φ' ω y v⟫ ∂μ := by
  have hby := ae_norm_fderiv_le hU hlip hy hdy
  have hg : MemLp (fun ω => Φ' ω y v) 2 μ := by
    refine MemLp.of_le (hL2.abs.mul_const ‖v‖)
      ((ContinuousLinearMap.apply ℝ H v).continuous.comp_aestronglyMeasurable (hΦ'm y hy))
      (hby.mono fun ω h => ?_)
    exact (((Φ' ω y).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans
      (le_abs_self _)
  have h1 : ∀ x ∈ U, fderiv ℝ (fun y => ∫ ω, ⟪Φ ω x, Φ ω y⟫ ∂μ) y v
      = ∫ ω, ⟪Φ' ω y v, Φ ω x⟫ ∂μ := fun x hx => by
    rw [(hasFDerivAt_integral_inner_feature hU hΦ hΦ'm hlip hL2 (hΦ x hx) hy hdy).fderiv,
      ContinuousLinearMap.integral_apply (integrable_comp_innerSL_feature
        (L := fun ω => |L ω|) hΦ'm hL2.abs (hΦ x hx) hy hby)]
    exact integral_congr_ae (ae_of_all _ fun ω => real_inner_comm _ _)
  rw [Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hU.mem_nhds hx) h1),
    (hasFDerivAt_integral_inner_feature hU hΦ hΦ'm hlip hL2 hg hx hdx).fderiv,
    ContinuousLinearMap.integral_apply (integrable_comp_innerSL_feature
      (L := fun ω => |L ω|) hΦ'm hL2.abs hg hx (ae_norm_fderiv_le hU hlip hx hdx))]
  exact integral_congr_ae (ae_of_all _ fun ω => real_inner_comm _ _)

/-- **The metric of a shallow network kernel**: square integrable weights `ℓ` and biases `b`, and
a Lipschitz activation, differentiable at the preactivations of the two inputs. -/
theorem fderiv_fderiv_integral_comp_mul_comp [IsFiniteMeasure μ] {ℓ : Ω → StrongDual ℝ E}
    {b : Ω → ℝ} {φ : ℝ → ℝ} {C : NNReal} (hℓ : MemLp ℓ 2 μ) (hb : MemLp b 2 μ)
    (hφ : LipschitzWith C φ) {x y : E} (hx : ∀ᵐ ω ∂μ, DifferentiableAt ℝ φ (ℓ ω x + b ω))
    (hy : ∀ᵐ ω ∂μ, DifferentiableAt ℝ φ (ℓ ω y + b ω)) (u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => ∫ ω, φ (ℓ ω x + b ω) * φ (ℓ ω y + b ω) ∂μ) y v) x u
      = ∫ ω, deriv φ (ℓ ω x + b ω) * deriv φ (ℓ ω y + b ω) * (ℓ ω u * ℓ ω v) ∂μ := by
  have hz : ∀ x : E, AEStronglyMeasurable (fun ω => ℓ ω x + b ω) μ := fun x =>
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_aestronglyMeasurable
      hℓ.aestronglyMeasurable).add hb.aestronglyMeasurable
  have hΦ : ∀ x : E, MemLp (fun ω => φ (ℓ ω x + b ω)) 2 μ := fun x => by
    have h := hφ.sub (LipschitzWith.const (φ 0))
    rw [add_zero] at h
    have hm : MemLp (fun ω => ℓ ω x + b ω) 2 μ := by
      exact ((ContinuousLinearMap.apply ℝ ℝ x).comp_memLp' hℓ).add hb
    exact ((h.comp_memLp (sub_self _) hm).add (memLp_const (φ 0))).ae_eq
      (ae_of_all _ fun ω => by simp)
  have hd : ∀ x : E, (∀ᵐ ω ∂μ, DifferentiableAt ℝ φ (ℓ ω x + b ω)) →
      ∀ᵐ ω ∂μ, HasFDerivAt (fun x => φ (ℓ ω x + b ω)) (deriv φ (ℓ ω x + b ω) • ℓ ω) x :=
    fun x h => h.mono fun ω h => h.hasDerivAt.comp_hasFDerivAt x ((ℓ ω).hasFDerivAt.add_const (b ω))
  have hk : (fun x => fderiv ℝ (fun y => ∫ ω, φ (ℓ ω x + b ω) * φ (ℓ ω y + b ω) ∂μ) y v)
      = fun x => fderiv ℝ (fun y => ∫ ω, ⟪φ (ℓ ω x + b ω), φ (ℓ ω y + b ω)⟫ ∂μ) y v := by
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hk, fderiv_fderiv_integral_inner (Φ := fun ω x => φ (ℓ ω x + b ω))
    (Φ' := fun ω x => deriv φ (ℓ ω x + b ω) • ℓ ω) (L := fun ω => (C : ℝ) * ‖ℓ ω‖)
    isOpen_univ (fun x _ => hΦ x)
    (fun x _ => (((measurable_deriv φ).comp_aemeasurable
      (hz x).aemeasurable).aestronglyMeasurable).smul hℓ.aestronglyMeasurable)
    (ae_of_all _ fun ω => (LipschitzWith.of_dist_le_mul fun x y => by
      refine (hφ.dist_le_mul _ _).trans ?_
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity), mul_assoc, Real.dist_eq,
        add_sub_add_right_eq_sub, ← map_sub, ← Real.norm_eq_abs, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left ((ℓ ω).le_opNorm _) C.val_nonneg).lipschitzOnWith)
    (hℓ.norm.const_mul (C : ℝ)) (Set.mem_univ x) (Set.mem_univ y) (hd x hx) (hd y hy)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

/-- **The kernel metric for activations such as the ReLU**: if the preactivations of the two inputs
have densities, any Lipschitz activation is admitted. -/
theorem fderiv_fderiv_integral_comp_mul_comp_of_absolutelyContinuous [IsFiniteMeasure μ]
    {ℓ : Ω → StrongDual ℝ E} {b : Ω → ℝ} {φ : ℝ → ℝ} {C : NNReal} (hℓ : MemLp ℓ 2 μ)
    (hb : MemLp b 2 μ) (hφ : LipschitzWith C φ) {x y : E}
    (hx : μ.map (fun ω => ℓ ω x + b ω) ≪ volume)
    (hy : μ.map (fun ω => ℓ ω y + b ω) ≪ volume) (u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => ∫ ω, φ (ℓ ω x + b ω) * φ (ℓ ω y + b ω) ∂μ) y v) x u
      = ∫ ω, deriv φ (ℓ ω x + b ω) * deriv φ (ℓ ω y + b ω) * (ℓ ω u * ℓ ω v) ∂μ := by
  have hd : ∀ x : E, μ.map (fun ω => ℓ ω x + b ω) ≪ volume →
      ∀ᵐ ω ∂μ, DifferentiableAt ℝ φ (ℓ ω x + b ω) := fun x h =>
    ae_of_ae_map (((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_aestronglyMeasurable
      hℓ.aestronglyMeasurable).add hb.aestronglyMeasurable).aemeasurable
      (h.ae_le (hφ.ae_differentiableAt_of_real))
  exact fderiv_fderiv_integral_comp_mul_comp hℓ hb hφ (hd x hx) (hd y hy) u v

end MeasureTheory
