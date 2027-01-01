/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Positive functions whose first two derivatives are bounded by the function

`HasLogBoundedDerivs h C` says that `h` is positive and twice continuously differentiable and that
the norms of its first two derivatives at `u` are at most `C * h u`. Up to the value of the constant
this means that `log h` has bounded first and second derivatives. The property is stable under
products and under composition with continuous linear maps, and the exponential of a linear form has
it. So it holds for the likelihood of independent observations of linear statistics.

## Main declarations

* `HasLogBoundedDerivs`
* `HasLogBoundedDerivs.mul`, `HasLogBoundedDerivs.prod`
* `HasLogBoundedDerivs.comp_clm`
* `HasLogBoundedDerivs.abs_fderiv_apply_le`, `HasLogBoundedDerivs.abs_fderiv_fderiv_apply_le`: the
  bounds for the derivatives in given directions.
* `hasLogBoundedDerivs_exp_clm`
* `hasLogBoundedDerivs_of_deriv`: the case of a function on `ℝ`.

## References

No source found; the property is the hypothesis under which a mixture of such functions can be
differentiated under the integral, see `MeasureTheory.contDiff_two_integral_comp_clm`.
-/

@[expose] public section

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g h : F → ℝ} {C D : ℝ}

/-- The function `h` is positive and twice continuously differentiable, and the norms of its first
two derivatives at `u` are at most `C * h u`. -/
structure HasLogBoundedDerivs (h : F → ℝ) (C : ℝ) : Prop where
  /-- The function is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 h
  /-- The function is positive. -/
  pos (u : F) : 0 < h u
  /-- The first derivative is at most `C * h`. -/
  norm_fderiv_le (u : F) : ‖fderiv ℝ h u‖ ≤ C * h u
  /-- The second derivative is at most `C * h`. -/
  norm_fderiv_fderiv_le (u : F) : ‖fderiv ℝ (fderiv ℝ h) u‖ ≤ C * h u

namespace HasLogBoundedDerivs

theorem differentiable (hh : HasLogBoundedDerivs h C) : Differentiable ℝ h :=
  hh.contDiff.differentiable two_ne_zero

theorem differentiable_fderiv (hh : HasLogBoundedDerivs h C) : Differentiable ℝ (fderiv ℝ h) :=
  (hh.contDiff.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero

theorem nonneg (hh : HasLogBoundedDerivs h C) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hh.norm_fderiv_le 0)) (hh.pos 0)

theorem mono (hh : HasLogBoundedDerivs h C) (hCD : C ≤ D) : HasLogBoundedDerivs h D where
  contDiff := hh.contDiff
  pos := hh.pos
  norm_fderiv_le u := (hh.norm_fderiv_le u).trans (mul_le_mul_of_nonneg_right hCD (hh.pos u).le)
  norm_fderiv_fderiv_le u :=
    (hh.norm_fderiv_fderiv_le u).trans (mul_le_mul_of_nonneg_right hCD (hh.pos u).le)

/-- The derivative of `f • A + g • B` for vector-valued `A` and `B`, and a bound of its norm. -/
private theorem norm_fderiv_smul_add_smul_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A B : F → G} {u : F} (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u)
    (hA : DifferentiableAt ℝ A u) (hB : DifferentiableAt ℝ B u) :
    ‖fderiv ℝ (fun u => f u • A u + g u • B u) u‖ ≤
      |f u| * ‖fderiv ℝ A u‖ + ‖fderiv ℝ f u‖ * ‖A u‖ +
        (|g u| * ‖fderiv ℝ B u‖ + ‖fderiv ℝ g u‖ * ‖B u‖) := by
  rw [((hf.hasFDerivAt.fun_smul hA.hasFDerivAt).fun_add
    (hg.hasFDerivAt.fun_smul hB.hasFDerivAt)).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
  · refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]

/-- The product of two functions with logarithmically bounded derivatives. -/
theorem mul (hf : HasLogBoundedDerivs f C) (hg : HasLogBoundedDerivs g D) :
    HasLogBoundedDerivs (fun u => f u * g u) (C + D + 2 * (C * D)) := by
  have hC := hf.nonneg
  have hD := hg.nonneg
  have h1 : fderiv ℝ (fun u => f u * g u) = fun u => f u • fderiv ℝ g u + g u • fderiv ℝ f u :=
    funext fun u => fderiv_fun_mul (hf.differentiable u) (hg.differentiable u)
  refine ⟨hf.contDiff.mul hg.contDiff, fun u => mul_pos (hf.pos u) (hg.pos u), fun u => ?_,
    fun u => ?_⟩
  all_goals
    have hfu := hf.pos u
    have hgu := hg.pos u
    have hf1 := hf.norm_fderiv_le u
    have hg1 := hg.norm_fderiv_le u
  · rw [h1]
    calc ‖f u • fderiv ℝ g u + g u • fderiv ℝ f u‖
        ≤ f u * ‖fderiv ℝ g u‖ + g u * ‖fderiv ℝ f u‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hfu.le, Real.norm_of_nonneg hgu.le]
      _ ≤ f u * (D * g u) + g u * (C * f u) := by gcongr
      _ = (C + D) * (f u * g u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (mul_pos hfu hgu).le
  · rw [h1]
    calc _ ≤ f u * ‖fderiv ℝ (fderiv ℝ g) u‖ + ‖fderiv ℝ f u‖ * ‖fderiv ℝ g u‖ +
          (g u * ‖fderiv ℝ (fderiv ℝ f) u‖ + ‖fderiv ℝ g u‖ * ‖fderiv ℝ f u‖) := by
          simpa only [abs_of_pos hfu, abs_of_pos hgu] using norm_fderiv_smul_add_smul_le
            (hf.differentiable u) (hg.differentiable u) (hg.differentiable_fderiv u)
            (hf.differentiable_fderiv u)
      _ ≤ f u * (D * g u) + C * f u * (D * g u) + (g u * (C * f u) + D * g u * (C * f u)) := by
          gcongr
          exacts [hg.norm_fderiv_fderiv_le u, hf.norm_fderiv_fderiv_le u]
      _ = _ := by ring

/-- A positive constant has logarithmically bounded derivatives. -/
theorem const {c : ℝ} (hc : 0 < c) : HasLogBoundedDerivs (fun _ : F => c) 0 :=
  by
  have h : fderiv ℝ (fun _ : F => c) = fun _ => 0 := funext fun u => fderiv_const_apply c
  refine ⟨contDiff_const, fun _ => hc, fun u => by simp, fun u => ?_⟩
  rw [h, zero_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => by simp [fderiv_const_apply]

/-- A finite product of functions with logarithmically bounded derivatives. With the constant `C`
replaced by `1 + 2 * C`, the constants are multiplied. -/
theorem prod {f : ι → F → ℝ} {C : ι → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, HasLogBoundedDerivs (f i) (C i)) :
    HasLogBoundedDerivs (fun u => ∏ i ∈ s, f i u) ((∏ i ∈ s, (1 + 2 * C i) - 1) / 2) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const one_pos
  | cons i s hi ih =>
    simp only [Finset.prod_cons]
    convert (hf i (Finset.mem_cons_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj)) using 1
    ring

/-- Composition with a continuous linear map. -/
theorem comp_clm (hh : HasLogBoundedDerivs h C) (L : E →L[ℝ] F) :
    HasLogBoundedDerivs (fun x => h (L x)) (C * (‖L‖ + ‖L‖ ^ 2)) := by
  have hC := hh.nonneg
  have h1 : fderiv ℝ (fun x => h (L x)) =
      fun x => (ContinuousLinearMap.compL ℝ E F ℝ).flip L (fderiv ℝ h (L x)) := by
    ext1 x
    exact ((hh.differentiable (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  refine ⟨hh.contDiff.comp L.contDiff, fun x => hh.pos _, fun x => ?_, fun x => ?_⟩
  all_goals have hx := (hh.pos (L x)).le
  · rw [h1]
    calc ‖(fderiv ℝ h (L x)).comp L‖ ≤ C * h (L x) * ‖L‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hh.norm_fderiv_le _) (norm_nonneg L))
      _ = C * ‖L‖ * h (L x) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h2 : fderiv ℝ (fun x => (ContinuousLinearMap.compL ℝ E F ℝ).flip L (fderiv ℝ h (L x))) x =
        ((ContinuousLinearMap.compL ℝ E F ℝ).flip L).comp
          ((fderiv ℝ (fderiv ℝ h) (L x)).comp L) :=
      (((ContinuousLinearMap.compL ℝ E F ℝ).flip L).hasFDerivAt.comp x
        ((hh.differentiable_fderiv (L x)).hasFDerivAt.comp x L.hasFDerivAt)).fderiv
    rw [h1, h2]
    have h3 : ‖(ContinuousLinearMap.compL ℝ E F ℝ).flip L‖ ≤ ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun A => by
        simpa [mul_comm] using ContinuousLinearMap.opNorm_comp_le A L
    calc _ ≤ ‖L‖ * (C * h (L x) * ‖L‖) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact hh.norm_fderiv_fderiv_le _
      _ = C * ‖L‖ ^ 2 * h (L x) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (norm_nonneg L)

/-- The first derivative in a direction of norm at most one is at most `C * h`. -/
theorem abs_fderiv_apply_le (hh : HasLogBoundedDerivs h C) (u : F) {e : F} (he : ‖e‖ ≤ 1) :
    |fderiv ℝ h u e| ≤ C * h u :=
  ((fderiv ℝ h u).le_of_opNorm_le_of_le (hh.norm_fderiv_le u) he).trans_eq (mul_one _)

/-- The second derivative in directions of norm at most one is at most `C * h`. -/
theorem abs_fderiv_fderiv_apply_le (hh : HasLogBoundedDerivs h C) (u : F) {e e' : F}
    (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) : |fderiv ℝ (fderiv ℝ h) u e e'| ≤ C * h u :=
  ((fderiv ℝ (fderiv ℝ h) u e).le_of_opNorm_le_of_le
    (((fderiv ℝ (fderiv ℝ h) u).le_of_opNorm_le_of_le (hh.norm_fderiv_fderiv_le u) he).trans_eq
      (mul_one _)) he').trans_eq (mul_one _)

end HasLogBoundedDerivs

/-- A positive function on `ℝ` whose first two derivatives are at most `C` times the function. -/
theorem hasLogBoundedDerivs_of_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hpos : ∀ x, 0 < f x)
    (h1 : ∀ x, |deriv f x| ≤ C * f x) (h2 : ∀ x, |deriv (deriv f) x| ≤ C * f x) :
    HasLogBoundedDerivs f C := by
  refine ⟨hf, hpos, fun x => by simpa [← norm_deriv_eq_norm_fderiv] using h1 x, fun x => ?_⟩
  have hd : HasDerivAt (fderiv ℝ f) (deriv (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasDerivAt
  have h3 : deriv (deriv f) x = deriv (fderiv ℝ f) x 1 := by
    simpa using (hd.clm_apply (hasDerivAt_const x (1 : ℝ))).deriv
  rw [← norm_deriv_eq_norm_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (h2 x)) fun v => ?_
  have h4 : deriv (fderiv ℝ f) x v = v * deriv (deriv f) x := by
    simpa [h3] using (deriv (fderiv ℝ f) x).map_smul v (1 : ℝ)
  rw [h4, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h2 x) (norm_nonneg v)

/-- The exponential of a continuous linear form has logarithmically bounded derivatives. -/
theorem hasLogBoundedDerivs_exp_clm (L : F →L[ℝ] ℝ) :
    HasLogBoundedDerivs (fun u => Real.exp (L u)) (‖L‖ + ‖L‖ ^ 2) := by
  have h : HasLogBoundedDerivs Real.exp 1 :=
    hasLogBoundedDerivs_of_deriv Real.contDiff_exp Real.exp_pos (by simp) (by simp)
  simpa using h.comp_clm L
