/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.InnerProductSpace.Trace.Free
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# The "complete recipe" for diffusions with a given invariant measure

Let `eᶠ` be a density on an open subset `V` of a finite dimensional real space, with `f` locally
Lipschitz: kinks, as in a Laplace prior, are allowed, and so are densities which vanish or blow up
at the boundary of `V`. The basic identity is integration by parts,
`∫ eᶠ (∂_w h + ∂_w f h) = 0` for compactly supported `C¹` functions `h` on `V`, and its sum over
directions, the weighted divergence theorem `∫ eᶠ (div X + ∂_X f) = 0`.

Let now `D` and `S` be two `C¹` fields of operators with `S x` skew adjoint, and consider the
diffusion `dz = (Γ z + (D z + S z) ∇f z) dt + noise of covariance 2 D`, where `Γ = div (D + S)` is
`∑ i, ∂ᵢ (D + S) eᵢ`. Its generator is `L φ = tr (D ∇²φ) + ⟪∇φ, Γ + (D + S) ∇f⟫`, and
`∫ L φ eᶠ = 0` for every `C²` function `φ` with compact support in `V`: the measure with density
`eᶠ` is infinitesimally invariant.

This is the "complete recipe" of Y.-A. Ma, T. Chen and E. B. Fox, *A complete recipe for stochastic
gradient MCMC*, NeurIPS 2015, Theorem 1 (their `Q` is our `S`, and their `H` is `-f`). No positivity
or symmetry of `D`, and no integrability of `eᶠ`, is needed for this identity. Nothing is asserted
about the behaviour of the diffusion at the boundary of `V`, its existence, or invariance of the
measure under its semigroup.

## Main results

* `MeasureTheory.integral_exp_mul_fderiv_add_eq_zero`: integration by parts against `eᶠ`.
* `MeasureTheory.integral_exp_mul_trace_fderiv_add_eq_zero`: the weighted divergence theorem.
* `MeasureTheory.integral_completeRecipe_generator_mul_exp_eq_zero`
-/

public section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace MeasureTheory

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} {f h : E → ℝ}

/-- `eᶠ h` is Lipschitz with compact support if `h` is `C¹` with compact support in `V` and `f` is
locally Lipschitz on `V`. -/
private lemma exists_lipschitzWith_exp_mul (hV : IsOpen V) (hf : LocallyLipschitzOn V f)
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) (hhV : tsupport h ⊆ V) :
    (∃ C, LipschitzWith C fun x => Real.exp (f x) * h x) ∧
      HasCompactSupport fun x => Real.exp (f x) * h x := by
  have hcs : HasCompactSupport fun x => Real.exp (f x) * h x := hhc.mul_left
  refine ⟨LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport (fun x => ?_) hcs, hcs⟩
  by_cases hx : x ∈ V
  · have hG : ContDiff ℝ 1 fun p : ℝ × ℝ => Real.exp p.1 * p.2 := contDiff_fst.exp.mul contDiff_snd
    obtain ⟨C₁, t₁, ht₁, h₁⟩ := hf hx
    obtain ⟨C₂, t₂, ht₂, h₂⟩ := hh.locallyLipschitz x
    obtain ⟨C', t', ht', h'⟩ := hG.locallyLipschitz (f x, h x)
    rw [hV.nhdsWithin_eq hx] at ht₁
    have hcont : ContinuousAt (fun y => (f y, h y)) x :=
      (hf.continuousOn.continuousAt (hV.mem_nhds hx)).prodMk hh.continuous.continuousAt
    have hP := (h₁.mono (Set.inter_subset_left (t := t₂))).prodMk (h₂.mono Set.inter_subset_right)
    exact ⟨_, t₁ ∩ t₂ ∩ (fun y => (f y, h y)) ⁻¹' t',
      Filter.inter_mem (Filter.inter_mem ht₁ ht₂) (hcont.preimage_mem_nhds ht'),
      h'.comp (hP.mono Set.inter_subset_left) fun y hy => hy.2⟩
  have hx' : x ∉ tsupport h := fun h' => hx (hhV h')
  refine ⟨0, (tsupport h)ᶜ, (isClosed_tsupport h).isOpen_compl.mem_nhds hx', ?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
    simp [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hz]

/-- The derivative of `eᶠ h` wherever `f` is differentiable inside `V`. -/
private lemma fderiv_exp_mul_apply (hh : ContDiff ℝ 1 h) (hhV : tsupport h ⊆ V) (w : E) {x : E}
    (hfx : x ∈ V → DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => Real.exp (f y) * h y) x w
      = Real.exp (f x) * (fderiv ℝ h x w + fderiv ℝ f x w * h x) := by
  by_cases hx : x ∈ V
  · have hd := (hfx hx).hasFDerivAt.exp.mul (hh.differentiable one_ne_zero x).hasFDerivAt
    rw [show fderiv ℝ (fun y => Real.exp (f y) * h y) x = _ from hd.fderiv]
    simp
    ring
  have hx' : x ∉ tsupport h := fun h' => hx (hhV h')
  have h0 : h =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
  have h1 : (fun y => Real.exp (f y) * h y) =ᶠ[nhds x] 0 := by
    filter_upwards [h0] with y hy
    simp [hy]
  simp [h1.fderiv_eq, h0.fderiv_eq, h0.eq_of_nhds, Pi.zero_def]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The integrand of the integration by parts identity is integrable. -/
private lemma integrable_exp_mul_fderiv_add (hV : IsOpen V) (hf : LocallyLipschitzOn V f)
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) (hhV : tsupport h ⊆ V) (w : E) :
    Integrable (fun x => Real.exp (f x) * (fderiv ℝ h x w + fderiv ℝ f x w * h x)) μ := by
  obtain ⟨⟨C, hC⟩, hcs⟩ := exists_lipschitzWith_exp_mul hV hf hh hhc hhV
  have hi : Integrable (fun x => fderiv ℝ (fun y => Real.exp (f y) * h y) x w) μ := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport fun y =>
      Real.exp (f y) * h y) ?_).1 (Measure.integrableOn_of_bounded (M := C * ‖w‖)
      hcs.measure_lt_top.ne (measurable_fderiv_apply_const ℝ _ w).aestronglyMeasurable
      (.of_forall fun x => ?_))
    · exact fun x hx => by_contra fun h' => hx (by simp [fderiv_of_notMem_tsupport ℝ h'])
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg w))
  refine hi.congr ?_
  filter_upwards [hf.ae_differentiableAt_of_mem (μ := μ) hV] with x hx
  exact fderiv_exp_mul_apply hh hhV w hx

/-- **Integration by parts against `eᶠ`**: `∫ eᶠ (∂_w h + ∂_w f h) = 0`, the integral of the
derivative in the direction `w` of the compactly supported function `eᶠ h`. -/
theorem integral_exp_mul_fderiv_add_eq_zero (hV : IsOpen V) (hf : LocallyLipschitzOn V f)
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) (hhV : tsupport h ⊆ V) (w : E) :
    ∫ x, Real.exp (f x) * (fderiv ℝ h x w + fderiv ℝ f x w * h x) ∂μ = 0 := by
  obtain ⟨⟨C, hC⟩, hcs⟩ := exists_lipschitzWith_exp_mul hV hf hh hhc hhV
  have h0 := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := μ) isOpen_univ
    (f := fun _ => (1 : ℝ)) contDiffOn_const hC hcs (Set.subset_univ _) w
  simp only [mul_one, fderiv_fun_const, _root_.zero_apply, mul_zero,
    integral_zero, neg_zero] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hf.ae_differentiableAt_of_mem (μ := μ) hV,
    hC.ae_differentiableAt (μ := μ)] with x hx hgx
  rw [hgx.lineDeriv_eq_fderiv, fderiv_exp_mul_apply hh hhV w hx]

/-- **The weighted divergence theorem**: `∫ eᶠ (div X + ∂_X f) = 0` for a `C¹` vector field with
compact support in `V` and a locally Lipschitz `f`. -/
theorem integral_exp_mul_trace_fderiv_add_eq_zero (hV : IsOpen V) (hf : LocallyLipschitzOn V f)
    {X : E → E} (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) (hXV : tsupport X ⊆ V) :
    ∫ x, Real.exp (f x) * (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
      + fderiv ℝ f x (X x)) ∂μ = 0 := by
  set b := Module.finBasis ℝ E with hb
  set c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  have hc : ∀ i, ContDiff ℝ 1 (c i ∘ X) ∧ HasCompactSupport (c i ∘ X) ∧ tsupport (c i ∘ X) ⊆ V :=
    fun i => ⟨(c i).contDiff.comp hX, hXc.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero (c i)) X).trans hXV⟩
  have hsum : ∀ x, Real.exp (f x) * (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
      + fderiv ℝ f x (X x)) = ∑ i, Real.exp (f x) *
        (fderiv ℝ (c i ∘ X) x (b i) + fderiv ℝ f x (b i) * (c i ∘ X) x) := fun x => by
    have h1 : LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
        = ∑ i, fderiv ℝ (c i ∘ X) x (b i) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_comp x (c i).differentiableAt (hX.differentiable one_ne_zero x), (c i).fderiv]
      simp [c, LinearMap.toMatrix_apply]
    have h2 : fderiv ℝ f x (X x) = ∑ i, fderiv ℝ f x (b i) * (c i ∘ X) x := by
      conv_lhs => rw [← b.sum_repr (X x)]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => integrable_exp_mul_fderiv_add hV hf (hc i).1 (hc i).2.1
    (hc i).2.2 (b i)]
  exact Finset.sum_eq_zero fun i _ =>
    integral_exp_mul_fderiv_add_eq_zero hV hf (hc i).1 (hc i).2.1 (hc i).2.2 (b i)

end Parts

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

omit [FiniteDimensional ℝ E] in
/-- The contraction of a skew adjoint operator with a symmetric one vanishes, in a basis. -/
private lemma sum_inner_apply_skew_symm_eq_zero (b : OrthonormalBasis ι ℝ E) {S H : E →L[ℝ] E}
    (hS : ∀ v w, ⟪S v, w⟫ = -⟪v, S w⟫) (hH : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫) :
    ∑ i, ⟪H (b i), S (b i)⟫ = 0 := by
  have h := LinearMap.trace_comp_eq_zero_of_inner_left_eq_neg (A := (S : E →ₗ[ℝ] E))
    (H := (H : E →ₗ[ℝ] E)) hS hH
  rw [LinearMap.trace_eq_sum_inner _ b, ← neg_eq_zero, ← Finset.sum_neg_distrib] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = -⟪b i, S (H (b i))⟫
  rw [real_inner_comm (S (H (b i))), hS, neg_neg]

/-- The gradient in an orthonormal basis. -/
private lemma gradient_eq_sum_fderiv_smul (b : OrthonormalBasis ι ℝ E) (φ : E → ℝ) :
    gradient φ = fun x => ∑ i, fderiv ℝ φ x (b i) • b i := by
  ext1 x
  conv_lhs => rw [← b.sum_repr' (gradient φ x)]
  simp only [inner_gradient_right]
  simp

/-- The derivative of the gradient of a `C²` function, paired with a vector, is its second
derivative, hence symmetric. -/
private lemma inner_fderiv_gradient_symm (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x v w : E) :
    ⟪fderiv ℝ (gradient φ) x v, w⟫ = ⟪v, fderiv ℝ (gradient φ) x w⟫ := by
  have hd := ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have key : ∀ u z, ⟪fderiv ℝ (gradient φ) x u, z⟫ = fderiv ℝ (fderiv ℝ φ) x u z := by
    intro u z
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      (hd.clm_apply (hasFDerivAt_const (b i) x)).smul_const (b i)
    rw [gradient_eq_sum_fderiv_smul b, h.fderiv]
    conv_rhs => rw [← b.sum_repr' z]
    simp [sum_inner, real_inner_smul_left, mul_comm]
  rw [key, real_inner_comm, key]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by simp) v w

/-- The gradient of a `C²` function is `C¹`. -/
private lemma contDiff_gradient {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (gradient φ) := by
  rw [gradient_eq_sum_fderiv_smul (stdOrthonormalBasis ℝ E)]
  exact ContDiff.sum fun i _ =>
    ((hφ.fderiv_right le_rfl).clm_apply contDiff_const).smul contDiff_const

/-- The divergence of the vector field `(A x)† (∇φ x)`, written in an orthonormal basis. -/
private lemma trace_fderiv_sum_inner_smul (b : OrthonormalBasis ι ℝ E) {A : E → E →L[ℝ] E}
    (hA : ContDiff ℝ 1 A) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E) :
    LinearMap.trace ℝ E
        (fderiv ℝ (fun y => ∑ j, ⟪gradient φ y, A y (b j)⟫ • b j) x : E →ₗ[ℝ] E)
      = ∑ i, ⟪fderiv ℝ (gradient φ) x (b i), A x (b i)⟫
        + ⟪gradient φ x, ∑ i, fderiv ℝ A x (b i) (b i)⟫ := by
  have hg := ((contDiff_gradient hφ).differentiable one_ne_zero x).hasFDerivAt
  have hAx := (hA.differentiable one_ne_zero x).hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (hg.inner ℝ (hAx.clm_apply (hasFDerivAt_const (b j) x))).smul_const (b j)
  rw [h.fderiv, LinearMap.trace_eq_sum_inner _ b, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [b.orthonormal.inner_right_fintype]
  simp [add_comm]

/-- **The complete recipe** (Ma, Chen and Fox 2015, Theorem 1). The generator of the diffusion with
diffusion matrix `D`, skew part `S` and drift `div (D + S) + (D + S) ∇f` integrates to zero against
`eᶠ`. -/
theorem integral_completeRecipe_generator_mul_exp_eq_zero [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) {V : Set E} (hV : IsOpen V)
    {f φ : E → ℝ} {D S : E → E →L[ℝ] E} (hf : LocallyLipschitzOn V f) (hD : ContDiff ℝ 1 D)
    (hS : ContDiff ℝ 1 S) (hSskew : ∀ x v w, ⟪S x v, w⟫ = -⟪v, S x w⟫) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    ∫ x, (∑ i, ⟪fderiv ℝ (gradient φ) x (b i), D x (b i)⟫
        + ⟪gradient φ x, ∑ i, fderiv ℝ (fun y => D y + S y) x (b i) (b i)
            + (D x + S x) (gradient f x)⟫) * Real.exp (f x) ∂μ = 0 := by
  obtain ⟨X, hXdef⟩ : ∃ X : E → E,
      X = fun y => ∑ j, ⟪gradient φ y, (D y + S y) (b j)⟫ • b j := ⟨_, rfl⟩
  have hX : ContDiff ℝ 1 X := hXdef ▸ ContDiff.sum fun j _ =>
    ((contDiff_gradient hφ).inner ℝ ((hD.add hS).clm_apply contDiff_const)).smul contDiff_const
  have h0 : ∀ x ∉ tsupport φ, X x = 0 := fun x hx => by
    have h0 : gradient φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
    simp only [hXdef, h0, inner_zero_left, zero_smul, Finset.sum_const_zero]
  have hXc : HasCompactSupport X := HasCompactSupport.intro hφc h0
  have hXV : tsupport X ⊆ V := (closure_minimal (fun x hx => by_contra fun h =>
    Function.mem_support.1 hx (h0 x h))
    (isClosed_tsupport φ)).trans hφV
  rw [← integral_exp_mul_trace_fderiv_add_eq_zero (μ := μ) hV hf hX hXc hXV]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hUX : fderiv ℝ f x (X x) = ⟪gradient φ x, (D x + S x) (gradient f x)⟫ := by
    conv_rhs => rw [← b.sum_repr' (gradient f x)]
    simp only [hXdef, map_sum, map_smul, inner_sum, real_inner_smul_right, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_gradient_right, conj_trivial, mul_comm]
  have hskew := sum_inner_apply_skew_symm_eq_zero b (hSskew x) (inner_fderiv_gradient_symm b hφ x)
  have htr := trace_fderiv_sum_inner_smul b (hD.add hS) hφ x
  have hsum : ∑ i, ⟪fderiv ℝ (gradient φ) x (b i), (D x + S x) (b i)⟫
      = ∑ i, ⟪fderiv ℝ (gradient φ) x (b i), D x (b i)⟫ := by
    simp only [add_apply, inner_add_right, Finset.sum_add_distrib, hskew, add_zero]
  rw [hsum] at htr
  rw [← hXdef] at htr
  dsimp only
  rw [htr, hUX, inner_add_right]
  ring

end MeasureTheory
