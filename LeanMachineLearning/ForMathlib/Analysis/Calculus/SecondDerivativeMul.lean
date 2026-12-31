/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The second derivative of a product and of a composition with a linear map

The first derivative of a product in a normed algebra is `fderiv_mul`. This file gives the second
derivative of a product of two scalar functions, evaluated at two directions, and the second
derivative of a function composed with a continuous linear map.

## Main results

* `iteratedFDeriv_two_mul_apply`:
  `D²(fg)(a, b) = f D²g(a, b) + Df(a) Dg(b) + Dg(a) Df(b) + g D²f(a, b)`.
* `iteratedFDeriv_two_comp_continuousLinearMap_apply`: `D²(f ∘ L)(a, b) = D²f(L a, L b)`.
-/

public section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The second derivative of a product of two scalar functions of class `C²`. -/
theorem iteratedFDeriv_two_mul_apply {f g : E → 𝕜} (hf : ContDiff 𝕜 2 f) (hg : ContDiff 𝕜 2 g)
    (z a b : E) :
    iteratedFDeriv 𝕜 2 (fun z ↦ f z * g z) z ![a, b] =
      f z * iteratedFDeriv 𝕜 2 g z ![a, b] + fderiv 𝕜 f z a * fderiv 𝕜 g z b +
        fderiv 𝕜 g z a * fderiv 𝕜 f z b + g z * iteratedFDeriv 𝕜 2 f z ![a, b] := by
  have hf1 : Differentiable 𝕜 f := hf.differentiable two_ne_zero
  have hg1 : Differentiable 𝕜 g := hg.differentiable two_ne_zero
  have hf2 : Differentiable 𝕜 (fderiv 𝕜 f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hg2 : Differentiable 𝕜 (fderiv 𝕜 g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hd : fderiv 𝕜 (fun z ↦ f z * g z) = fun z ↦ f z • fderiv 𝕜 g z + g z • fderiv 𝕜 f z :=
    funext fun z ↦ fderiv_fun_mul (hf1 z) (hg1 z)
  simp only [iteratedFDeriv_two_apply, hd, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(((hf1 z).hasFDerivAt.fun_smul (hg2 z).hasFDerivAt).fun_add
    ((hg1 z).hasFDerivAt.fun_smul (hf2 z).hasFDerivAt)).fderiv]
  simp
  ring

/-- The second derivative of a composition with a continuous linear map. -/
theorem iteratedFDeriv_two_comp_continuousLinearMap_apply {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : F → G} (hf : ContDiff 𝕜 2 f)
    (L : E →L[𝕜] F) (z a b : E) :
    iteratedFDeriv 𝕜 2 (fun z ↦ f (L z)) z ![a, b] =
      iteratedFDeriv 𝕜 2 f (L z) ![L a, L b] := by
  have h := L.iteratedFDeriv_comp_right hf z (i := 2) le_rfl
  rw [Function.comp_def] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl
