/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.PoincareApproximation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Convex.Strong

/-!
# Gaussian Poincaré inequality

The standard Gaussian satisfies the Brascamp--Lieb bound with coefficient one.
A continuous affine map changes the coefficient by the squared operator norm.

Applied conditionally, the inequality controls the increment of a Lipschitz function between the
two correlated Gaussian vectors `a U ± b V`:
`𝔼 (f (a U + b V) - f (a U - b V))² ≤ 4 b² 𝔼 ‖∇f (a U + b V)‖²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian Poincaré inequality** with sharp coefficient one on a finite-dimensional real
inner product space. -/
theorem memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian {f : E → ℝ}
    (hf : LocallyLipschitz f) (hi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) (stdGaussian E)) :
    MemLp f 2 (stdGaussian E) ∧
      Var[f; stdGaussian E] ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  have hTilt : (volume : Measure E).tilted (fun x => -(‖x‖ ^ 2 / 2)) = stdGaussian E :=
    stdGaussian_eq_tilted_volume.symm
  have h := memLp_and_variance_le_integral_norm_fderiv_sq_of_locallyLipschitz_of_midpoint_gap
    (μ₀ := (volume : Measure E)) (C := univ) (κ := 1 / 2) (H := fun x => ‖x‖ ^ 2 / 2)
    convex_univ (fun x _ y _ => midpoint_gap_half_sq_norm x y) (by norm_num) hf
  have hh := h (by simpa only [Measure.restrict_univ, hTilt] using hi)
  simpa only [Measure.restrict_univ, hTilt, show (2 * (1 / 2) : ℝ) = 1 by norm_num,
    inv_one, one_mul] using hh

/-- **Gaussian Poincaré inequality on the real line:** if `f` is locally Lipschitz and
`𝔼 f'(X)² < ∞` for `X ∼ N(0, 1)`, then `f(X)` is square integrable and `Var f(X) ≤ 𝔼 f'(X)²`. -/
theorem memLp_and_variance_le_integral_sq_deriv_gaussianReal {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    (hi : Integrable (fun x => deriv f x ^ 2) (gaussianReal 0 1)) :
    MemLp f 2 (gaussianReal 0 1) ∧
      Var[f; gaussianReal 0 1] ≤ ∫ x, deriv f x ^ 2 ∂gaussianReal 0 1 := by
  have h := memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian (E := ℝ) hf
  simp only [TauCeti.Probability.stdGaussian_real, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs,
    sq_abs] at h
  exact h hi

/-- **Gaussian Poincaré inequality on the real line, for every mean and variance.** If `f` is
locally Lipschitz, then `Var f(X) ≤ v 𝔼 f'(X)²` for `X ∼ N(m, v)`. The right-hand side may be
infinite, and `v` may be zero. -/
theorem evariance_gaussianReal_le {f : ℝ → ℝ} (hf : LocallyLipschitz f) (m : ℝ) (v : ℝ≥0) :
    evariance f (gaussianReal m v) ≤
      v * ∫⁻ x, ENNReal.ofReal (deriv f x ^ 2) ∂gaussianReal m v := by
  have hd : Measurable fun x ↦ ENNReal.ofReal (deriv f x ^ 2) := by fun_prop
  let g (x : ℝ) : ℝ := f (m + √v * x)
  have hg : LocallyLipschitz g :=
    hf.comp (((LipschitzWith.const m).add (lipschitzWith_smul √(v : ℝ))).locallyLipschitz)
  have hg' (x : ℝ) : deriv g x = √v * deriv f (m + √v * x) := by
    simp only [g]
    rw [deriv_comp_mul_left (√(v : ℝ)) (fun y ↦ f (m + y)) x, deriv_comp_const_add, smul_eq_mul]
  have hlaw : gaussianReal m v = (gaussianReal 0 1).map fun x ↦ m + √v * x := by
    change _ = (gaussianReal 0 1).map ((m + ·) ∘ (√(v : ℝ) * ·))
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext
      simp
  rw [hlaw, evariance_map hf.continuous.aemeasurable (by fun_prop),
    lintegral_map hd (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have hpt (x : ℝ) : (v : ℝ≥0∞) * ENNReal.ofReal (deriv f (m + √v * x) ^ 2) =
      ENNReal.ofReal (deriv g x ^ 2) := by
    rw [hg', mul_pow, Real.sq_sqrt v.coe_nonneg]
    rw [ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  simp only [hpt]
  by_cases hi : Integrable (fun x ↦ deriv g x ^ 2) (gaussianReal 0 1)
  · obtain ⟨hL, hV⟩ := memLp_and_variance_le_integral_sq_deriv_gaussianReal hg hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ sq_nonneg _)]
    change evariance g _ ≤ _
    rw [← ofReal_variance hL]
    exact ENNReal.ofReal_le_ofReal hV
  · refine le_top.trans_eq (not_ne_iff.1 fun h ↦ hi ?_).symm
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x ↦ sq_nonneg _)).1 h

/-- **The Poincaré inequality for an affine image of a standard Gaussian**, with the gradient in the
metric of the covariance: `Var f ≤ E ‖f'(Y) ∘ T‖²` for `Y = m + T X`. The target may be an arbitrary
real normed space. Almost-everywhere differentiability is measured under the image law, which may be
singular. -/
theorem memLp_and_variance_le_integral_norm_fderiv_comp_sq_map_stdGaussian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (m : F) (T : E →L[ℝ] F) {f : F → ℝ} (hf : LocallyLipschitz f)
    (hd : ∀ᵐ y ∂(stdGaussian E).map (fun x => m + T x), DifferentiableAt ℝ f y)
    (hi : Integrable (fun y => ‖(fderiv ℝ f y).comp T‖ ^ 2)
      ((stdGaussian E).map (fun x => m + T x))) :
    MemLp f 2 ((stdGaussian E).map fun x => m + T x) ∧
      Var[f; (stdGaussian E).map fun x => m + T x] ≤
        ∫ y, ‖(fderiv ℝ f y).comp T‖ ^ 2 ∂(stdGaussian E).map fun x => m + T x := by
  have hY : LipschitzWith ‖T‖₊ fun x : E => m + T x := by
    simpa only [zero_add] using (LipschitzWith.const m).add T.lipschitzWith
  have hYm : Measurable fun x : E => m + T x := hY.continuous.measurable
  have hgrad : (fun x => ‖(fderiv ℝ f (m + T x)).comp T‖ ^ 2) =ᵐ[stdGaussian E]
      fun x => ‖fderiv ℝ (fun x => f (m + T x)) x‖ ^ 2 := by
    filter_upwards [ae_of_ae_map hYm.aemeasurable hd] with x hx
    rw [show fderiv ℝ (fun x => f (m + T x)) x = _ from
      (hx.hasFDerivAt.comp x (T.hasFDerivAt.const_add m)).fderiv]
  obtain ⟨hL, hv⟩ := memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian
    (hf.comp hY.locallyLipschitz) ((hi.comp_measurable hYm).congr hgrad)
  have hfM := hf.continuous.aestronglyMeasurable
    (μ := (stdGaussian E).map fun x => m + T x)
  refine ⟨(memLp_map_measure_iff hfM hYm.aemeasurable).2 hL, ?_⟩
  rw [variance_map hfM.aemeasurable hYm.aemeasurable,
    integral_map hYm.aemeasurable hi.aestronglyMeasurable, integral_congr_ae hgrad]
  exact hv

/-- The Poincaré bound for an affine image of a standard Gaussian, in terms of the operator norm of
the linear part. -/
theorem memLp_and_variance_le_integral_norm_fderiv_sq_map_stdGaussian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (m : F) (T : E →L[ℝ] F) {f : F → ℝ} (hf : LocallyLipschitz f)
    (hd : ∀ᵐ y ∂(stdGaussian E).map (fun x => m + T x), DifferentiableAt ℝ f y)
    (hi : Integrable (fun y => ‖fderiv ℝ f y‖ ^ 2) ((stdGaussian E).map (fun x => m + T x))) :
    MemLp f 2 ((stdGaussian E).map fun x => m + T x) ∧
      Var[f; (stdGaussian E).map fun x => m + T x] ≤
        ‖T‖ ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂(stdGaussian E).map fun x => m + T x := by
  have hle (y : F) : ‖(fderiv ℝ f y).comp T‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖fderiv ℝ f y‖ ^ 2 := by
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ f y).opNorm_comp_le T) 2
  have hm : Measurable fun y => ‖(fderiv ℝ f y).comp T‖ :=
    ((ContinuousLinearMap.compL ℝ E F ℝ).flip T).continuous.norm.measurable.comp
      (measurable_fderiv ℝ f)
  have hc : Integrable (fun y => ‖(fderiv ℝ f y).comp T‖ ^ 2)
      ((stdGaussian E).map fun x => m + T x) :=
    (hi.const_mul (‖T‖ ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle y)
  obtain ⟨hL, hv⟩ := memLp_and_variance_le_integral_norm_fderiv_comp_sq_map_stdGaussian m T hf hd hc
  refine ⟨hL, hv.trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hc (hi.const_mul _) hle

/-- The standard Gaussian is invariant under negation. -/
private theorem measurePreserving_neg_stdGaussian :
    MeasurePreserving (fun x : E => -x) (stdGaussian E) (stdGaussian E) :=
  ⟨measurable_neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))⟩

/-- A Lipschitz function is differentiable at `c + b • v` for almost every Gaussian `v`, if
`b ≠ 0`. -/
theorem ae_differentiableAt_comp_add_smul_stdGaussian {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : E) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ v ∂stdGaussian E, DifferentiableAt ℝ f (c + b • v) := by
  have hsmul : QuasiMeasurePreserving (fun v : E => b • v) volume volume := by
    refine ⟨(measurable_const_smul b).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume hb]
    exact Measure.smul_absolutelyContinuous
  have h := ((measurePreserving_add_left (volume : Measure E) c).quasiMeasurePreserving.comp hsmul)
  exact TauCeti.Probability.stdGaussian_absolutelyContinuous_volume.ae_le
    (h.ae (hf.ae_differentiableAt (μ := volume)))

/-- The squared derivative of `v ↦ f (c + b • v) - f (c - b • v)`, for a Lipschitz `f`. -/
private theorem ae_norm_fderiv_comp_add_smul_sub_sq_le {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : E) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ v ∂stdGaussian E, ‖fderiv ℝ (fun w => f (c + b • w) - f (c - b • w)) v‖ ^ 2 ≤
      2 * b ^ 2 * (‖fderiv ℝ f (c + b • v)‖ ^ 2 + ‖fderiv ℝ f (c + b • -v)‖ ^ 2) := by
  have hsub (v : E) : c - b • v = c + b • (-v) := by rw [smul_neg, sub_eq_add_neg]
  set g : E → ℝ := fun v => f (c + b • v) - f (c - b • v) with hg
  filter_upwards [ae_differentiableAt_comp_add_smul_stdGaussian hf c hb,
    ae_differentiableAt_comp_add_smul_stdGaussian hf c (neg_ne_zero.2 hb)] with v h1 h2
  have hchain (e : ℝ) (h : DifferentiableAt ℝ f (c + e • v)) :
      HasFDerivAt (fun w => f (c + e • w)) (e • fderiv ℝ f (c + e • v)) v := by
    refine (h.hasFDerivAt.comp v
      (((hasFDerivAt_id v).const_smul e).const_add c)).congr_fderiv ?_
    ext w
    simp
  have h3 : HasFDerivAt g
      (b • fderiv ℝ f (c + b • v) - (-b) • fderiv ℝ f (c + (-b) • v)) v := by
    refine ((hchain b h1).sub (hchain (-b) h2)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    simp only [hg, Pi.sub_apply, neg_smul, ← sub_eq_add_neg]
  have h4 : ‖fderiv ℝ g v‖ ≤
      |b| * (‖fderiv ℝ f (c + b • v)‖ + ‖fderiv ℝ f (c + b • -v)‖) := by
    rw [h3.fderiv, neg_smul, neg_smul, sub_neg_eq_add, smul_neg]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_add]
  refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
  rw [mul_pow, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (add_sq_le (a := ‖fderiv ℝ f (c + b • v)‖)
    (b := ‖fderiv ℝ f (c + b • -v)‖)) (sq_nonneg b)]

/-- The increment bound for a fixed common part `c`: the function
`v ↦ f (c + b • v) - f (c - b • v)` is odd, so the Poincaré inequality bounds its second moment. -/
private theorem integral_sq_comp_add_smul_sub_comp_sub_smul_le {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : E) {b : ℝ} (hb : b ≠ 0) :
    ∫ v, (f (c + b • v) - f (c - b • v)) ^ 2 ∂stdGaussian E ≤
      4 * b ^ 2 * ∫ v, ‖fderiv ℝ f (c + b • v)‖ ^ 2 ∂stdGaussian E := by
  set g : E → ℝ := fun v => f (c + b • v) - f (c - b • v) with hg
  set D : E → ℝ := fun v => ‖fderiv ℝ f (c + b • v)‖ ^ 2 with hD
  have hneg := measurePreserving_neg_stdGaussian (E := E)
  have hsub (v : E) : c - b • v = c + b • (-v) := by rw [smul_neg, sub_eq_add_neg]
  have hDm : Measurable D := by
    exact ((measurable_fderiv ℝ f).comp (by fun_prop)).norm.pow_const 2
  have hDi : Integrable D (stdGaussian E) := by
    refine Integrable.of_bound hDm.aestronglyMeasurable ((K : ℝ) ^ 2) (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2
  have hDn : Integrable (fun v => D (-v)) (stdGaussian E) := hneg.integrable_comp_of_integrable hDi
  have hgl : LocallyLipschitz g := by
    have h (e : ℝ) : LipschitzWith (K * ‖e‖₊) fun v : E => f (c + e • v) :=
      hf.comp (LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_add_left, dist_smul₀, coe_nnNorm])
    have h2 : LipschitzWith (K * ‖b‖₊ + K * ‖-b‖₊) g := by
      simpa only [hg, neg_smul, ← sub_eq_add_neg] using (h b).sub (h (-b))
    exact h2.locallyLipschitz
  have hderiv := ae_norm_fderiv_comp_add_smul_sub_sq_le hf c hb
  have hbound : Integrable (fun v => 2 * b ^ 2 * (D v + D (-v))) (stdGaussian E) :=
    (hDi.add hDn).const_mul _
  have hgi : Integrable (fun v => ‖fderiv ℝ g v‖ ^ 2) (stdGaussian E) := by
    refine hbound.mono' ((measurable_fderiv ℝ g).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hderiv] with v hv
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  obtain ⟨hgL, hvar⟩ := memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian hgl hgi
  have hmean : ∫ v, g v ∂stdGaussian E = 0 := by
    have h : ∫ v, g (-v) ∂stdGaussian E = ∫ v, g v ∂stdGaussian E :=
      hneg.integral_comp (MeasurableEquiv.neg E).measurableEmbedding g
    have hodd (v : E) : g (-v) = -g v := by simp [hg, sub_eq_add_neg]
    simp only [hodd, integral_neg] at h
    linarith
  rw [variance_of_integral_eq_zero hgL.aemeasurable hmean] at hvar
  refine (hvar.trans (integral_mono_ae hgi hbound hderiv)).trans_eq ?_
  have hsym : ∫ v, D (-v) ∂stdGaussian E = ∫ v, D v ∂stdGaussian E :=
    hneg.integral_comp (MeasurableEquiv.neg E).measurableEmbedding D
  rw [integral_const_mul, integral_add hDi hDn, hsym]
  ring

/-- **Increment of a Lipschitz function between correlated Gaussian vectors.** For independent
standard Gaussian vectors `U`, `V`,
`𝔼 (f (a U + b V) - f (a U - b V))² ≤ 4 b² 𝔼 ‖∇f (a U + b V)‖²`. -/
theorem integral_sq_comp_add_sub_comp_sub_le {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (a b : ℝ) :
    ∫ p, (f (a • p.1 + b • p.2) - f (a • p.1 - b • p.2)) ^ 2
        ∂(stdGaussian E).prod (stdGaussian E) ≤
      4 * b ^ 2 * ∫ p, ‖fderiv ℝ f (a • p.1 + b • p.2)‖ ^ 2
        ∂(stdGaussian E).prod (stdGaussian E) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hDi : Integrable (fun p : E × E => ‖fderiv ℝ f (a • p.1 + b • p.2)‖ ^ 2)
      ((stdGaussian E).prod (stdGaussian E)) := by
    refine Integrable.of_bound (((measurable_fderiv ℝ f).comp
      (by fun_prop)).norm.pow_const 2).aestronglyMeasurable ((K : ℝ) ^ 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2
  have hgi : Integrable (fun p : E × E => (f (a • p.1 + b • p.2) - f (a • p.1 - b • p.2)) ^ 2)
      ((stdGaussian E).prod (stdGaussian E)) := by
    have h2 : Integrable (fun p : E × E => ((K : ℝ) * (2 * |b|)) ^ 2 * ‖p.2‖ ^ 2)
        ((stdGaussian E).prod (stdGaussian E)) :=
      ((IsGaussian.memLp_id (stdGaussian E) 2 (by norm_num)).norm.integrable_sq.comp_snd
        _).const_mul _
    have hc := hf.continuous
    refine h2.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [← Real.dist_eq]
    refine (hf.dist_le_mul _ _).trans_eq ?_
    rw [dist_eq_norm, mul_assoc]
    congr 1
    rw [add_sub_sub_cancel, ← two_smul ℝ, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_two, mul_assoc]
  rw [integral_prod _ hgi, integral_prod _ hDi, ← integral_const_mul]
  exact integral_mono hgi.integral_prod_left (hDi.integral_prod_left.const_mul _) fun u =>
    integral_sq_comp_add_smul_sub_comp_sub_smul_le hf (a • u) hb

end ProbabilityTheory
