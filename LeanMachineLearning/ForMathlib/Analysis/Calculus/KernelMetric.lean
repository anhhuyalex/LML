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
public import TauCeti.Analysis.Calculus.FDeriv.Smul

/-!
# Metrics induced by kernels

A kernel `k` induces the metric `g_x(u, v) = ∂ₓ∂ᵧ k(x, y)[u, v]` at `y = x` on its input space
(C. J. C. Burges, *Geometry and invariance in kernel based methods*, 1999). We compute it for two
transformations of kernels used by kernel learning algorithms, following Appendix J.6 of
J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024).

## Main results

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
