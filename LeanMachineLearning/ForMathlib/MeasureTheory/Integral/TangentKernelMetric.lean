/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FeatureKernelDeriv
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The metric induced by the neural tangent kernel of a shallow network

The infinite width neural tangent kernel of a shallow network with weights `ℓ_ω`, biases `b_ω` and
second layer variance `ξ²`,
`Θ(x, y) = ∫ φ(z_x) φ(z_y) + ξ² φ'(z_x) φ'(z_y) (1 + ⟪x, y⟫) dμ`, `z_x = ℓ_ω x + b_ω`,
is the Gram kernel of the features `(φ(z_x), ξ φ'(z_x), ξ φ'(z_x) x)`, a case of the features
`(f x, c x, c x • x)` with random functions `f` and `c`. Its mixed derivative is the
metric of Eqs. (J.151)–(J.152) of J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and
learning in neural networks* (2024).

## Main results

* `MeasureTheory.fderiv_fderiv_integral_mul_add_mul_one_add_inner`: random functions `f` and `c`.
* `MeasureTheory.fderiv_fderiv_integral_tangentKernel`: the shallow network.
-/

public section

namespace MeasureTheory

open WithLp

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

private lemma norm_toLp_two_le {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (a : F) (b : G) : ‖toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [prod_norm_sq_eq_of_L2]
  simp only [toLp_fst, toLp_snd]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- The features `(f, c, c • x)` are square integrable where `‖x‖` is finite. -/
private lemma memLp_toLp_tangentFeature {f c : Ω → ℝ} (hf : MemLp f 2 μ) (hc : MemLp c 2 μ)
    (x : E) : MemLp (fun ω => toLp 2 (f ω, toLp 2 (c ω, c ω • x))) 2 μ := by
  have hcont : Continuous fun p : ℝ × ℝ => toLp 2 (p.1, toLp 2 (p.2, p.2 • x)) := by fun_prop
  refine MemLp.of_le (hf.norm.add (hc.norm.mul_const (1 + ‖x‖)))
    (hcont.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hc.aestronglyMeasurable))
    (ae_of_all _ fun ω => ?_)
  refine (norm_toLp_two_le _ _).trans (le_trans ?_ (le_abs_self _))
  refine add_le_add le_rfl ((norm_toLp_two_le _ _).trans_eq ?_)
  rw [norm_smul]
  ring

/-- The derivative of the features `(f, c, c • x)`, as a continuous function of
`p = (Df, Dc, c)`. -/
private lemma exists_fderiv_tangentFeature :
    ∃ T : StrongDual ℝ E × StrongDual ℝ E × ℝ → E → E →L[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × E)),
      (∀ x, Continuous fun p => T p x) ∧
      (∀ p x u, T p x u = toLp 2 (p.1 u, toLp 2 (p.2.1 u, p.2.2 • u + p.2.1 u • x))) ∧
      ∀ p x, ‖T p x‖ ≤ ‖p.1‖ + ‖p.2.1‖ * (1 + ‖x‖) + ‖p.2.2‖ := by
  let e₁ := (prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (ℝ × E))).symm.toContinuousLinearMap
  let e₂ := (prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
  let A : ℝ →L[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × E)) := e₁.comp (.inl ℝ ℝ _)
  let B : E → ℝ →L[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × E)) := fun x =>
    e₁.comp ((ContinuousLinearMap.inr ℝ ℝ _).comp
      (e₂.comp ((ContinuousLinearMap.id ℝ ℝ).prod (.toSpanSingleton ℝ x))))
  let C : E →L[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × E)) :=
    e₁.comp ((ContinuousLinearMap.inr ℝ ℝ _).comp (e₂.comp (.inr ℝ ℝ E)))
  let T : StrongDual ℝ E × StrongDual ℝ E × ℝ → E → E →L[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × E)) :=
    fun p x => A.comp p.1 + (B x).comp p.2.1 + p.2.2 • C
  have hT : ∀ p x u, T p x u
      = toLp 2 (p.1 u, toLp 2 (p.2.1 u, p.2.2 • u + p.2.1 u • x)) := fun p x u => by
    refine ofLp_injective 2 (Prod.ext ?_ (ofLp_injective 2 (Prod.ext ?_ ?_)))
    · simp [T, A, B, C, e₁, e₂]
    · simp [T, A, B, C, e₁, e₂]
    · exact (show _ = p.2.1 u • x + p.2.2 • u by simp [T, A, B, C, e₁, e₂]).trans (add_comm _ _)
  refine ⟨T, fun x => ?_, hT, fun p x => ?_⟩
  · exact (((ContinuousLinearMap.compL ℝ E ℝ _ A).continuous.comp continuous_fst).add
      ((ContinuousLinearMap.compL ℝ E ℝ _ (B x)).continuous.comp
        (continuous_fst.comp continuous_snd))).add
      ((continuous_snd.comp continuous_snd).smul continuous_const)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h3 : ‖p.2.2 • u + p.2.1 u • x‖ ≤ ‖p.2.2‖ * ‖u‖ + ‖p.2.1‖ * ‖u‖ * ‖x‖ := by
    refine (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (p.2.1.le_opNorm u) (norm_nonneg _)
  rw [hT]
  refine (norm_toLp_two_le _ _).trans ?_
  refine (add_le_add (p.1.le_opNorm u) ((norm_toLp_two_le _ _).trans
    (add_le_add (p.2.1.le_opNorm u) h3))).trans_eq ?_
  ring

/-- **The mixed derivative of the kernel `f f + c c (1 + ⟪x, y⟫)`** of random functions `f` and `c`
with derivatives bounded on a bounded open convex set. -/
theorem fderiv_fderiv_integral_mul_add_mul_one_add_inner {f c : Ω → E → ℝ}
    {f' c' : Ω → E → StrongDual ℝ E} {L M : Ω → ℝ} {U : Set E} {R : ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hR : ∀ x ∈ U, ‖x‖ ≤ R)
    (hf : ∀ x ∈ U, MemLp (fun ω => f ω x) 2 μ) (hc : ∀ x ∈ U, MemLp (fun ω => c ω x) 2 μ)
    (hf'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => f' ω x) μ)
    (hc'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => c' ω x) μ)
    (hfd : ∀ᵐ ω ∂μ, ∀ x ∈ U, HasFDerivAt (f ω) (f' ω x) x)
    (hcd : ∀ᵐ ω ∂μ, ∀ x ∈ U, HasFDerivAt (c ω) (c' ω x) x)
    (hfL : ∀ᵐ ω ∂μ, ∀ x ∈ U, ‖f' ω x‖ ≤ L ω) (hcL : ∀ᵐ ω ∂μ, ∀ x ∈ U, ‖c' ω x‖ ≤ L ω)
    (hcM : ∀ᵐ ω ∂μ, ∀ x ∈ U, ‖c ω x‖ ≤ M ω) (hL : MemLp L 2 μ) (hM : MemLp M 2 μ)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => ∫ ω, f ω x * f ω y
        + c ω x * c ω y * (1 + ⟪x, y⟫) ∂μ) y v) x u
      = ∫ ω, f' ω x u * f' ω y v + (c' ω x u * c' ω y v * (1 + ⟪x, y⟫)
          + c' ω x u * c ω y * ⟪x, v⟫ + c ω x * c' ω y v * ⟪u, y⟫
          + c ω x * c ω y * ⟪u, v⟫) ∂μ := by
  obtain ⟨T, hTc, hT, hTn⟩ := exists_fderiv_tangentFeature (E := E)
  let Φ : Ω → E → WithLp 2 (ℝ × WithLp 2 (ℝ × E)) := fun ω x =>
    toLp 2 (f ω x, toLp 2 (c ω x, c ω x • x))
  let Φ' : Ω → E → E →L[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × E)) := fun ω x =>
    T (f' ω x, c' ω x, c ω x) x
  have hk : ∀ ω x y, ⟪Φ ω x, Φ ω y⟫
      = f ω x * f ω y + c ω x * c ω y * (1 + ⟪x, y⟫) := fun ω x y => by
    simp only [Φ, prod_inner_apply, RCLike.inner_apply, conj_trivial, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hd : ∀ᵐ ω ∂μ, ∀ x ∈ U, HasFDerivAt (Φ ω) (Φ' ω x) x := by
    filter_upwards [hfd, hcd] with ω hfd hcd x hx
    have h2 := (hcd x hx).smul (hasFDerivAt_id (𝕜 := ℝ) x)
    have h3 := (prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp x ((hcd x hx).prodMk h2)
    exact ((prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (ℝ × E))).symm.hasFDerivAt.comp x
      ((hfd x hx).prodMk h3)).congr_fderiv
      (ContinuousLinearMap.ext fun u => (hT (f' ω x, c' ω x, c ω x) x u).symm)
  have hΦ'm : ∀ x ∈ U, AEStronglyMeasurable (fun ω => Φ' ω x) μ := fun x hx =>
    (hTc x).comp_aestronglyMeasurable ((hf'm x hx).prodMk
      ((hc'm x hx).prodMk (hc x hx).aestronglyMeasurable))
  have hbound : ∀ᵐ ω ∂μ, ∀ x ∈ U, ‖Φ' ω x‖ ≤ (2 + R) * L ω + M ω := by
    filter_upwards [hfL, hcL, hcM] with ω hfL hcL hcM x hx
    have hL0 : 0 ≤ L ω := (norm_nonneg _).trans (hfL x hx)
    have h : ‖c' ω x‖ * (1 + ‖x‖) ≤ L ω * (1 + R) :=
      mul_le_mul (hcL x hx) (by linarith [hR x hx]) (by positivity) hL0
    refine (hTn (f' ω x, c' ω x, c ω x) x).trans ?_
    linarith [hfL x hx, hcM x hx]
  simp only [← hk]
  have hlip := hd.and hbound |>.mono fun ω h =>
    hUc.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (fun x hx => (h.1 x hx).hasFDerivWithinAt)
      (C := Real.nnabs _) fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
        exact (h.2 x hx).trans (le_abs_self _)
  rw [fderiv_fderiv_integral_inner (Φ := Φ) (Φ' := Φ') hU
    (fun x hx => memLp_toLp_tangentFeature (hf x hx) (hc x hx) x) hΦ'm hlip
    ((hL.const_mul _).add hM) hx hy (hd.mono fun ω h => h x hx) (hd.mono fun ω h => h y hy)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Φ', hT, prod_inner_apply, RCLike.inner_apply, conj_trivial, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **The metric of the shallow neural tangent kernel**, Eqs. (J.151)–(J.152), for square integrable
weights and biases and an activation with two bounded derivatives. -/
theorem fderiv_fderiv_integral_tangentKernel [IsFiniteMeasure μ] {ℓ : Ω → StrongDual ℝ E}
    {b : Ω → ℝ} {φ : ℝ → ℝ} {C D : NNReal} (hℓ : MemLp ℓ 2 μ) (hb : MemLp b 2 μ)
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ)) (hC : ∀ z, ‖deriv φ z‖ ≤ C)
    (hD : ∀ z, ‖deriv (deriv φ) z‖ ≤ D) (ξ : ℝ) (x y u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => ∫ ω, φ (ℓ ω x + b ω) * φ (ℓ ω y + b ω)
        + ξ ^ 2 * (deriv φ (ℓ ω x + b ω) * deriv φ (ℓ ω y + b ω)) * (1 + ⟪x, y⟫) ∂μ) y v) x u
      = ∫ ω, deriv φ (ℓ ω x + b ω) * deriv φ (ℓ ω y + b ω) * (ℓ ω u * ℓ ω v)
        + ξ ^ 2 * (deriv (deriv φ) (ℓ ω x + b ω) * deriv (deriv φ) (ℓ ω y + b ω)
              * (ℓ ω u * ℓ ω v) * (1 + ⟪x, y⟫)
            + deriv (deriv φ) (ℓ ω x + b ω) * deriv φ (ℓ ω y + b ω) * ℓ ω u * ⟪x, v⟫
            + deriv φ (ℓ ω x + b ω) * deriv (deriv φ) (ℓ ω y + b ω) * ℓ ω v * ⟪u, y⟫
            + deriv φ (ℓ ω x + b ω) * deriv φ (ℓ ω y + b ω) * ⟪u, v⟫) ∂μ := by
  have hzm : ∀ x : E, AEStronglyMeasurable (fun ω => ℓ ω x + b ω) μ := fun x =>
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_aestronglyMeasurable
      hℓ.aestronglyMeasurable).add hb.aestronglyMeasurable
  have hmeas : ∀ (g : ℝ → ℝ) (x : E),
      AEStronglyMeasurable (fun ω => deriv g (ℓ ω x + b ω)) μ := fun g x =>
    ((measurable_deriv g).comp_aemeasurable (hzm x).aemeasurable).aestronglyMeasurable
  have hφm : ∀ x : E, MemLp (fun ω => φ (ℓ ω x + b ω)) 2 μ := fun x => by
    have h := (lipschitzWith_of_nnNorm_deriv_le hφ (C := C) hC).sub (LipschitzWith.const (φ 0))
    rw [add_zero] at h
    have hm : MemLp (fun ω => ℓ ω x + b ω) 2 μ :=
      ((ContinuousLinearMap.apply ℝ ℝ x).comp_memLp' hℓ).add hb
    exact ((h.comp_memLp (sub_self _) hm).add (memLp_const (φ 0))).ae_eq
      (ae_of_all _ fun ω => by simp)
  have hcm : ∀ x : E, MemLp (fun ω => ξ * deriv φ (ℓ ω x + b ω)) 2 μ := fun x =>
    (MemLp.of_bound (hmeas φ x) C (ae_of_all _ fun ω => hC _)).const_mul ξ
  set R : ℝ := max ‖x‖ ‖y‖ + 1
  have hxy : x ∈ Metric.ball (0 : E) R ∧ y ∈ Metric.ball (0 : E) R := by
    simp only [mem_ball_zero_iff]
    exact ⟨(le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  have hfun : ∀ x y : E, (∫ ω, φ (ℓ ω x + b ω) * φ (ℓ ω y + b ω)
        + ξ ^ 2 * (deriv φ (ℓ ω x + b ω) * deriv φ (ℓ ω y + b ω)) * (1 + ⟪x, y⟫) ∂μ)
      = ∫ ω, φ (ℓ ω x + b ω) * φ (ℓ ω y + b ω)
        + ξ * deriv φ (ℓ ω x + b ω) * (ξ * deriv φ (ℓ ω y + b ω)) * (1 + ⟪x, y⟫) ∂μ :=
    fun x y => integral_congr_ae (ae_of_all _ fun ω => by ring)
  simp only [hfun]
  rw [fderiv_fderiv_integral_mul_add_mul_one_add_inner (f := fun ω x => φ (ℓ ω x + b ω))
    (c := fun ω x => ξ * deriv φ (ℓ ω x + b ω))
    (f' := fun ω x => deriv φ (ℓ ω x + b ω) • ℓ ω)
    (c' := fun ω x => ξ • deriv (deriv φ) (ℓ ω x + b ω) • ℓ ω)
    (L := fun ω => (C + ‖ξ‖ * D) * ‖ℓ ω‖) (M := fun _ => ‖ξ‖ * C) (R := R)
    Metric.isOpen_ball (convex_ball _ _) (fun x hx => (mem_ball_zero_iff.1 hx).le)
    (fun x _ => hφm x) (fun x _ => hcm x)
    (fun x _ => (hmeas φ x).smul hℓ.aestronglyMeasurable)
    (fun x _ => ((hmeas (deriv φ) x).smul hℓ.aestronglyMeasurable).const_smul ξ)
    (ae_of_all _ fun ω x _ => (hφ _).hasDerivAt.comp_hasFDerivAt x ((ℓ ω).hasFDerivAt.add_const
      (b ω)))
    (ae_of_all _ fun ω x _ => ((hφ' _).hasDerivAt.comp_hasFDerivAt x
      ((ℓ ω).hasFDerivAt.add_const (b ω))).const_mul ξ)
    (ae_of_all _ fun ω x _ => ?_) (ae_of_all _ fun ω x _ => ?_)
    (ae_of_all _ fun ω x _ => ?_) (hℓ.norm.const_mul _) (memLp_const _) hxy.1 hxy.2]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [smul_apply, smul_eq_mul]
    ring
  · rw [norm_smul, add_mul]
    exact (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [norm_smul, norm_smul, ← mul_assoc, add_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))
      (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  · exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))

end MeasureTheory
