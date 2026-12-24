/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Calculus.FDeriv.Smul

/-!
# Metrics induced by kernels

A kernel `k` induces the metric `g_x(u, v) = ∂ₓ∂ᵧ k(x, y)[u, v]` at `y = x` on its input space
(C. J. C. Burges, *Geometry and invariance in kernel based methods*, 1999). We compute it for two
transformations of kernels used by kernel learning algorithms, following Appendix J.6 of
J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024).

## Main results

* `half_fderiv_fderiv_diag_sub_eq_mixed`: Burges' formula (J.93) for the metric equals the mixed
  derivative, for symmetric `C²` kernels.
* `fderiv_fderiv_bilin_features`: kernels bilinear in feature maps, Eq. (J.233).
* `fderiv_fderiv_conformal_kernel`: the kernel `h x * h y * K x y` of S. Amari and S. Wu (1999),
  Eq. (J.204).
* `fderiv_fderiv_bilin_radial_kernel`: for `f (B (x - y) (x - y))` the metric is
  `-2 f'(0) B`, Eq. (J.217).
-/

public section

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The metric of a conformally rescaled kernel**, Eq. (J.204). -/
theorem fderiv_fderiv_conformal_kernel {h : E → ℝ} {K : E → E → ℝ} (hh : Differentiable ℝ h)
    (hK : ContDiff ℝ 2 (Function.uncurry K)) (x y u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => h x * h y * K x y) y v) x u
      = h x * h y * fderiv ℝ (fun x => fderiv ℝ (fun y => K x y) y v) x u
        + fderiv ℝ h x u * fderiv ℝ h y v * K x y
        + h x * fderiv ℝ h y v * fderiv ℝ (fun x => K x y) x u
        + h y * fderiv ℝ h x u * fderiv ℝ (fun y => K x y) y v := by
  have hd : Differentiable ℝ (Function.uncurry K) := hK.differentiable two_ne_zero
  have hy : ∀ x, DifferentiableAt ℝ (fun y => K x y) y := fun x =>
    (hd (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)
  have hx : DifferentiableAt ℝ (fun x => K x y) x :=
    (hd (x, y)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))
  have hxy : DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => K x y) y v) x := by
    have hf : ContDiff ℝ 1 (fun x => fderiv ℝ (K x) y) :=
      ContDiff.fderiv (f := K) (g := fun _ => y) hK contDiff_const (by norm_num)
    exact ((hf.differentiable one_ne_zero) x).clm_apply (differentiableAt_const v)
  have inner : ∀ x, fderiv ℝ (fun y => h x * h y * K x y) y v
      = h x * (fderiv ℝ h y v * K x y + h y * fderiv ℝ (fun y => K x y) y v) := fun x => by
    have := ((hh y).hasFDerivAt.const_mul (h x)).mul (hy x).hasFDerivAt
    rw [show (fun y => h x * h y * K x y) = (fun y => h x * h y) * fun y => K x y from rfl,
      this.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have outer := (hh x).hasFDerivAt.mul
    ((hx.hasFDerivAt.const_mul (fderiv ℝ h y v)).add (hxy.hasFDerivAt.const_mul (h y)))
  rw [funext inner]
  refine (DFunLike.congr_fun outer.fderiv u).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply]
  ring

/-- **The metric of a kernel radial in a bilinear form** is constant and equal to `-2 f'(0) B`,
Eq. (J.217). Only `f'` continuous at `0` is needed. -/
theorem fderiv_fderiv_bilin_radial_kernel {f f' : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t)
    (hf' : ContinuousAt f' 0) (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (x u v : E) :
    fderiv ℝ (fun x' => fderiv ℝ (fun y => f (B (x' - y) (x' - y))) x v) x u
      = -2 * f' 0 * B u v := by
  have hq : ∀ x' : E, HasFDerivAt (fun y => B (x' - y) (x' - y))
      ((-2 : ℝ) • B (x' - x)) x := fun x' => by
    have hs : HasFDerivAt (fun y => x' - y) (-ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_sub x'
    refine ((B.hasFDerivAt.comp x hs).clm_apply hs).congr_fderiv ?_
    ext w
    simp [hB w]
    ring
  have hc : ContinuousAt (fun x' : E => B (x' - x) (x' - x)) x := by fun_prop
  have h0 : B (x - x) (x - x) = 0 := by simp
  have inner : ∀ᶠ x' in 𝓝 x, fderiv ℝ (fun y => f (B (x' - y) (x' - y))) x v
      = f' (B (x' - x) (x' - x)) * (-2 * B (x' - x) v) := by
    have ht : Filter.Tendsto (fun x' : E => B (x' - x) (x' - x)) (𝓝 x) (𝓝 0) := h0 ▸ hc
    filter_upwards [ht.eventually hf] with x' hx'
    rw [(show HasFDerivAt (fun y => f (B (x' - y) (x' - y))) _ x from
      hx'.comp_hasFDerivAt x (hq x')).fderiv]
    simp
  rw [Filter.EventuallyEq.fderiv_eq inner]
  have hg : HasFDerivAt (fun x' => -2 * B (x' - x) v) ((-2 : ℝ) • B.flip v) x := by
    have hs : HasFDerivAt (fun x' : E => x' - x) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const x
    exact (((B.flip v).hasFDerivAt.comp x hs).const_mul (-2)).congr_fderiv (by ext; simp)
  have hcf : ContinuousAt (fun x' => f' (B (x' - x) (x' - x))) x :=
    ContinuousAt.comp (g := f') (by rw [h0]; exact hf') hc
  have h : HasFDerivAt (fun x' => f' (B (x' - x) (x' - x)) * (-2 * B (x' - x) v))
      _ x := HasFDerivAt.smul_of_eq_zero_right hcf hg (by simp)
  rw [h.fderiv]
  simp
  ring

/-- The second derivative of a `C²` function precomposed with an affine map. -/
private lemma fderiv_fderiv_comp_const_add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : G → W} (hF : ContDiff ℝ 2 F) (a : G)
    (L : E →L[ℝ] G) (x u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => F (a + L y)) x v) x u
      = fderiv ℝ (fderiv ℝ F) (a + L x) (L u) (L v) := by
  have h1 : ∀ x : E, fderiv ℝ (fun y => F (a + L y)) x v = fderiv ℝ F (a + L x) (L v) :=
    fun x => by
      have h : HasFDerivAt (fun y => F (a + L y)) ((fderiv ℝ F (a + L x)).comp L) x :=
        (hF.differentiable two_ne_zero _).hasFDerivAt.comp x (L.hasFDerivAt.const_add a)
      rw [h.fderiv]
      rfl
  have h2 : HasFDerivAt (fun x => fderiv ℝ F (a + L x))
      ((fderiv ℝ (fderiv ℝ F) (a + L x)).comp L) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt.comp x
      (L.hasFDerivAt.const_add a)
  have h3 : HasFDerivAt (fun x => fderiv ℝ F (a + L x) (L v))
      (((fderiv ℝ (fderiv ℝ F) (a + L x)).comp L).flip (L v)) x := by
    simpa using h2.clm_apply (hasFDerivAt_const (L v) x)
  rw [funext h1, h3.fderiv]
  rfl

/-- **Burges' formula** (J.93): for a symmetric `C²` kernel the metric
`½ ∂²[k(x, x)] - ∂²ᵧ k(x, y)` at `y = x` is the mixed derivative `∂ₓ∂ᵧ k`. -/
theorem half_fderiv_fderiv_diag_sub_eq_mixed {K : E → E → ℝ}
    (hK : ContDiff ℝ 2 (Function.uncurry K)) (hs : ∀ x y, K x y = K y x) (x u v : E) :
    1 / 2 * fderiv ℝ (fun x => fderiv ℝ (fun z => K z z) x v) x u
        - fderiv ℝ (fun y => fderiv ℝ (fun y => K x y) y v) x u
      = fderiv ℝ (fun x' => fderiv ℝ (fun y => K x' y) x v) x u := by
  set F := Function.uncurry K with hF
  set H := fderiv ℝ (fderiv ℝ F) (x, x) with hH
  have hdiag : fderiv ℝ (fun x => fderiv ℝ (fun z => K z z) x v) x u = H (u, u) (v, v) := by
    have h := fderiv_fderiv_comp_const_add hK 0
      ((ContinuousLinearMap.id ℝ E).prod (.id ℝ E)) x u v
    simpa [F, H] using h
  have hsnd : fderiv ℝ (fun y => fderiv ℝ (fun y => K x y) y v) x u = H (0, u) (0, v) := by
    have h := fderiv_fderiv_comp_const_add hK (x, 0) (.inr ℝ E E) x u v
    simpa [F, H] using h
  have hswap : ∀ a b : E × E, H a b = H a.swap b.swap := fun a b => by
    have h := fderiv_fderiv_comp_const_add hK 0
      (ContinuousLinearEquiv.prodComm ℝ E E).toContinuousLinearMap (x, x) a b
    have hFs : (fun y : E × E => F (0 + (ContinuousLinearEquiv.prodComm ℝ E E :
        E × E →L[ℝ] E × E) y)) = F := funext fun p => by
      simp [F, Function.uncurry, hs p.2 p.1]
    rw [hFs] at h
    have h' := fderiv_fderiv_comp_const_add hK 0 (.id ℝ (E × E)) (x, x) a b
    simp only [ContinuousLinearMap.id_apply, zero_add] at h'
    simpa [F, H] using h'.symm.trans h
  have hmixed : fderiv ℝ (fun x' => fderiv ℝ (fun y => K x' y) x v) x u = H (u, 0) (0, v) := by
    have h1 : ∀ x', fderiv ℝ (fun y => K x' y) x v = fderiv ℝ F (x', x) (0, v) := fun x' => by
      have h : HasFDerivAt (fun y => K x' y) ((fderiv ℝ F (x', x)).comp (.inr ℝ E E)) x :=
        (hK.differentiable two_ne_zero (x', x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right x' x)
      rw [h.fderiv]
      rfl
    have h2 : HasFDerivAt (fun x' => fderiv ℝ F (x', x)) (H.comp (.inl ℝ E E)) x :=
      HasFDerivAt.comp (f := fun x' => (x', x)) x
        ((hK.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, x)).hasFDerivAt
        (hasFDerivAt_prodMk_left x x)
    have h3 : HasFDerivAt (fun x' => fderiv ℝ F (x', x) (0, v))
        ((H.comp (.inl ℝ E E)).flip (0, v)) x := by
      simpa using h2.clm_apply (hasFDerivAt_const ((0 : E), v) x)
    rw [funext h1, h3.fderiv]
    rfl
  have hu : ((u, u) : E × E) = (u, 0) + (0, u) := by simp
  have hv : ((v, v) : E × E) = (v, 0) + (0, v) := by simp
  have s1 := hswap (u, 0) (v, 0)
  have s2 := hswap (0, u) (v, 0)
  simp only [Prod.swap_prod_mk] at s1 s2
  rw [hdiag, hsnd, hmixed, hu, hv]
  simp only [map_add, add_apply]
  rw [s1, s2]
  ring

/-- **The metric of a kernel bilinear in features**, Eq. (J.233). -/
theorem fderiv_fderiv_bilin_features {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (B : G →L[ℝ] H →L[ℝ] ℝ) {f : E → G} {g : E → H}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x y u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => B (f x) (g y)) y v) x u
      = B (fderiv ℝ f x u) (fderiv ℝ g y v) := by
  have h1 : ∀ x, fderiv ℝ (fun y => B (f x) (g y)) y v = B (f x) (fderiv ℝ g y v) := fun x => by
    rw [(show HasFDerivAt (fun y => B (f x) (g y)) _ y from
      (B (f x)).hasFDerivAt.comp y (hg y).hasFDerivAt).fderiv]
    rfl
  rw [funext h1, (show HasFDerivAt (fun x => B (f x) (fderiv ℝ g y v)) _ x from
    (B.flip (fderiv ℝ g y v)).hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv]
  rfl
