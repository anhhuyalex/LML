/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ContDiffParametric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixtures of a function with bounded logarithmic derivatives

Let `h > 0` be a `C²` function on a normed space `F` whose first and second derivatives are at most
`C * h`, for example a product of densities or the exponential of a linear function. Let `ℓ ξ` be
random continuous linear maps from `E` to `F`, whose norms have all exponential moments. Then the
mixture `Z p = ∫ h (ℓ ξ p) dP(ξ)` is `C²`, and it may be differentiated twice under the integral
sign.

The partition function of a model of statistical inference has this form if the parameters `p`
contain the noise, the design and the strengths of all observations, and if `ξ` is the hidden
variable.

## Main results

* `apply_le_mul_exp_of_norm_fderiv_le`: `h v ≤ h u * exp (C * ‖v - u‖)`.
* `MeasureTheory.integrable_comp_clm_mul_exp`: the integrability of `h (ℓ ξ p)` against exponentials
  of the norm of `ℓ ξ`.
* `MeasureTheory.contDiff_two_integral_comp_clm`: the regularity and the derivatives of `Z`.
-/

public section

open Filter MeasureTheory Real
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {h : F → ℝ} {C : ℝ}

/-- **A positive function with a bounded logarithmic derivative grows at most exponentially.** -/
theorem apply_le_mul_exp_of_norm_fderiv_le (hd : Differentiable ℝ h) (hpos : ∀ u, 0 < h u)
    (hC : ∀ u, ‖fderiv ℝ h u‖ ≤ C * h u) (u v : F) : h v ≤ h u * exp (C * ‖v - u‖) := by
  have hb (x : F) : ‖fderiv ℝ (fun u => log (h u)) x‖ ≤ C := by
    rw [((hd x).hasFDerivAt.log (hpos x).ne').fderiv, norm_smul, norm_inv,
      Real.norm_of_nonneg (hpos x).le]
    exact (inv_mul_le_iff₀ (hpos x)).2 ((hC x).trans_eq (mul_comm _ _))
  have hl := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => (hd x).log (hpos x).ne') (fun x _ => hb x) (Set.mem_univ u) (Set.mem_univ v)
  have h1 := (le_abs_self _).trans hl
  calc h v = exp (log (h v)) := (exp_log (hpos v)).symm
    _ ≤ exp (log (h u) + C * ‖v - u‖) := exp_le_exp.2 (by linarith)
    _ = h u * exp (C * ‖v - u‖) := by rw [exp_add, exp_log (hpos u)]

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {P : Measure X} {ℓ : X → E →L[ℝ] F}

/-- The bound of the integrand of a mixture for parameters of norm at most `R`. -/
private theorem comp_clm_le (hd : Differentiable ℝ h) (hpos : ∀ u, 0 < h u)
    (hC : ∀ u, ‖fderiv ℝ h u‖ ≤ C * h u) (L : E →L[ℝ] F) {p : E} {R : ℝ} (hp : ‖p‖ ≤ R) :
    h (L p) ≤ h 0 * exp (C * R * ‖L‖) := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0)) (hpos 0)
  refine (apply_le_mul_exp_of_norm_fderiv_le hd hpos hC 0 (L p)).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hpos 0).le
  rw [sub_zero, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((L.le_opNorm p).trans
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))) hC0

/-- The integrand of a mixture is integrable, also against exponentials of the norm of `ℓ ξ`. -/
theorem integrable_comp_clm_mul_exp (hd : Differentiable ℝ h) (hpos : ∀ u, 0 < h u)
    (hC : ∀ u, ‖fderiv ℝ h u‖ ≤ C * h u) (hℓ : AEStronglyMeasurable ℓ P)
    (he : ∀ c : ℝ, Integrable (fun ξ => exp (c * ‖ℓ ξ‖)) P) (p : E) (c : ℝ) :
    Integrable (fun ξ => h (ℓ ξ p) * exp (c * ‖ℓ ξ‖)) P := by
  have hc : Continuous fun L : E →L[ℝ] F => h (L p) * exp (c * ‖L‖) := by
    have := hd.continuous
    fun_prop
  refine ((he (C * ‖p‖ + c)).const_mul (h 0)).mono' (hc.comp_aestronglyMeasurable hℓ)
    (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (mul_pos (hpos _) (exp_pos _)).le, add_mul, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (comp_clm_le hd hpos hC (ℓ ξ) le_rfl) (exp_pos _).le

/-- The first and second derivatives of `h ∘ L`, and their continuity in `L`. -/
private theorem fderiv_comp_clm (hh : ContDiff ℝ 2 h) (L : E →L[ℝ] F) (p : E) :
    fderiv ℝ (fun p => h (L p)) p = (fderiv ℝ h (L p)).comp L ∧
      fderiv ℝ (fderiv ℝ fun p => h (L p)) p =
        ((ContinuousLinearMap.compL ℝ E F ℝ).flip L).comp
          ((fderiv ℝ (fderiv ℝ h) (L p)).comp L) := by
  have h1 (p : E) : fderiv ℝ (fun p => h (L p)) p = (fderiv ℝ h (L p)).comp L :=
    ((hh.differentiable two_ne_zero _).hasFDerivAt.comp p L.hasFDerivAt).fderiv
  refine ⟨h1 p, ?_⟩
  rw [funext h1]
  have h2 := ((hh.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (L p)).hasFDerivAt.comp
    p L.hasFDerivAt
  exact (((ContinuousLinearMap.compL ℝ E F ℝ).flip L).hasFDerivAt.comp p h2).fderiv

/-- The bounds of the first and second derivatives of `h ∘ L`. -/
private theorem norm_fderiv_comp_clm_le (hh : ContDiff ℝ 2 h) (hpos : ∀ u, 0 < h u)
    (hC : ∀ u, ‖fderiv ℝ h u‖ ≤ C * h u) (hC2 : ∀ u, ‖fderiv ℝ (fderiv ℝ h) u‖ ≤ C * h u)
    (L : E →L[ℝ] F) (p : E) :
    ‖fderiv ℝ (fun p => h (L p)) p‖ ≤ C * (h (L p) * exp (2 * ‖L‖)) ∧
      ‖fderiv ℝ (fderiv ℝ fun p => h (L p)) p‖ ≤ C * (h (L p) * exp (2 * ‖L‖)) := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0)) (hpos 0)
  constructor
  · rw [(fderiv_comp_clm hh L p).1, ← mul_assoc]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC _)
      (by linarith [add_one_le_exp (2 * ‖L‖), norm_nonneg L]) (norm_nonneg _)
      (mul_nonneg hC0 (hpos _).le))
  · have h0 : 0 ≤ C * (h (L p) * exp (2 * ‖L‖)) :=
      mul_nonneg hC0 (mul_nonneg (hpos _).le (exp_pos _).le)
    rw [(fderiv_comp_clm hh L p).2]
    refine ContinuousLinearMap.opNorm_le_bound _ h0 fun w => ?_
    calc ‖(fderiv ℝ (fderiv ℝ h) (L p) (L w)).comp L‖
        ≤ (C * h (L p) * (‖L‖ * ‖w‖)) * ‖L‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hC2 _) (L.le_opNorm w)
              (norm_nonneg _) (mul_nonneg hC0 (hpos _).le))) (norm_nonneg _))
      _ = C * h (L p) * ‖L‖ ^ 2 * ‖w‖ := by ring
      _ ≤ C * h (L p) * exp (2 * ‖L‖) * ‖w‖ := by
          have h2 : ‖L‖ ^ 2 ≤ exp (2 * ‖L‖) := by
            rw [two_mul, exp_add, ← sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [add_one_le_exp ‖L‖]) 2
          gcongr
          exact mul_nonneg hC0 (hpos _).le
      _ = C * (h (L p) * exp (2 * ‖L‖)) * ‖w‖ := by ring

/-- The first and second derivatives of the integrand of a mixture are measurable. -/
private theorem aestronglyMeasurable_fderiv_comp_clm (hh : ContDiff ℝ 2 h)
    (hℓ : AEStronglyMeasurable ℓ P) (p : E) :
    AEStronglyMeasurable (fun ξ => fderiv ℝ (fun p => h (ℓ ξ p)) p) P ∧
      AEStronglyMeasurable (fun ξ => fderiv ℝ (fderiv ℝ fun p => h (ℓ ξ p)) p) P := by
  have hh1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right le_rfl
  have hc1 := hh1.continuous
  have hc2 := hh1.continuous_fderiv one_ne_zero
  constructor
  · simp only [(fderiv_comp_clm hh _ p).1]
    exact (by fun_prop : Continuous fun L : E →L[ℝ] F =>
      (fderiv ℝ h (L p)).comp L).comp_aestronglyMeasurable hℓ
  · simp only [(fderiv_comp_clm hh _ p).2]
    exact (by fun_prop : Continuous fun L : E →L[ℝ] F =>
      ((ContinuousLinearMap.compL ℝ E F ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ h) (L p)).comp L)).comp_aestronglyMeasurable hℓ

/-- The integral of dominated continuous linear maps can be evaluated under the integral sign. -/
private theorem integral_apply_of_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : X → E →L[ℝ] G} {b : X → ℝ} (hb : Integrable b P) (hu : AEStronglyMeasurable u P)
    (h : ∀ ξ, ‖u ξ‖ ≤ b ξ) (v : E) :
    Integrable (fun ξ => u ξ v) P ∧ (∫ ξ, u ξ ∂P) v = ∫ ξ, u ξ v ∂P :=
  have hi := hb.mono' hu (.of_forall h)
  ⟨hi.apply_continuousLinearMap v, ContinuousLinearMap.integral_apply hi v⟩

/-- **Regularity of a mixture.** Let `h > 0` be `C²` with first and second derivatives of norm at
most `C * h`, and let the norm of the random linear map `ℓ ξ` have all exponential moments. Then
`p ↦ ∫ h (ℓ ξ p) dP(ξ)` is `C²`, with derivatives under the integral sign. -/
theorem contDiff_two_integral_comp_clm (hh : ContDiff ℝ 2 h) (hpos : ∀ u, 0 < h u)
    (hC : ∀ u, ‖fderiv ℝ h u‖ ≤ C * h u) (hC2 : ∀ u, ‖fderiv ℝ (fderiv ℝ h) u‖ ≤ C * h u)
    (hℓ : AEStronglyMeasurable ℓ P) (he : ∀ c : ℝ, Integrable (fun ξ => exp (c * ‖ℓ ξ‖)) P) :
    ContDiff ℝ 2 (fun p => ∫ ξ, h (ℓ ξ p) ∂P) ∧
      (∀ p v, fderiv ℝ (fun p => ∫ ξ, h (ℓ ξ p) ∂P) p v =
        ∫ ξ, fderiv ℝ h (ℓ ξ p) (ℓ ξ v) ∂P) ∧
      ∀ p v w, fderiv ℝ (fun p => fderiv ℝ (fun p => ∫ ξ, h (ℓ ξ p) ∂P) p v) p w =
        ∫ ξ, fderiv ℝ (fderiv ℝ h) (ℓ ξ p) (ℓ ξ w) (ℓ ξ v) ∂P := by
  have hd := hh.differentiable two_ne_zero
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0)) (hpos 0)
  have hb (L : E →L[ℝ] F) (p : E) := norm_fderiv_comp_clm_le hh hpos hC hC2 L p
  have hdom (p₀ : E) : ∃ s ∈ 𝓝 p₀, ∃ b : X → ℝ, Integrable b P ∧ ∀ ξ, ∀ p ∈ s,
      C * (h (ℓ ξ p) * exp (2 * ‖ℓ ξ‖)) ≤ b ξ := by
    refine ⟨Metric.ball p₀ 1, Metric.ball_mem_nhds _ one_pos, _,
      ((he (C * (‖p₀‖ + 1) + 2)).const_mul (C * h 0)), fun ξ p hp => ?_⟩
    have hpn : ‖p‖ ≤ ‖p₀‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' p p₀, mem_ball_iff_norm.1 hp]
    rw [add_mul, exp_add, mul_assoc C, ← mul_assoc (h 0)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (comp_clm_le hd hpos hC (ℓ ξ) hpn) (exp_pos _).le) hC0
  have hint (p : E) : Integrable (fun ξ => h (ℓ ξ p)) P := by
    simpa using integrable_comp_clm_mul_exp hd hpos hC hℓ he p 0
  have hm (p : E) := aestronglyMeasurable_fderiv_comp_clm hh hℓ p
  obtain ⟨h1, h2, h3⟩ := contDiff_two_integral_of_dominated (𝕜 := ℝ)
    (G := fun p ξ => h (ℓ ξ p)) hint (.of_forall fun ξ => hh.comp (ℓ ξ).contDiff)
    (fun p => (hm p).1) (fun p => (hm p).2)
    (fun p₀ => (hdom p₀).imp fun s hs => ⟨hs.1, hs.2.imp fun b h => ⟨h.1,
      .of_forall fun ξ p hp => (hb _ _).1.trans (h.2 ξ p hp)⟩⟩)
    fun p₀ => (hdom p₀).imp fun s hs => ⟨hs.1, hs.2.imp fun b h => ⟨h.1,
      .of_forall fun ξ p hp => (hb _ _).2.trans (h.2 ξ p hp)⟩⟩
  have hbi (p : E) : Integrable (fun ξ => C * (h (ℓ ξ p) * exp (2 * ‖ℓ ξ‖))) P :=
    (integrable_comp_clm_mul_exp hd hpos hC hℓ he p 2).const_mul C
  refine ⟨h1, fun p v => ?_, fun p v w => ?_⟩
  · rw [h2, (integral_apply_of_norm_le (hbi p) (hm p).1 (fun ξ => (hb (ℓ ξ) p).1) v).2]
    simp only [(fderiv_comp_clm hh _ p).1, ContinuousLinearMap.comp_apply]
  · obtain ⟨hi, he2⟩ := integral_apply_of_norm_le (hbi p) (hm p).2 (fun ξ => (hb (ℓ ξ) p).2) w
    rw [(((h1.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p).hasFDerivAt.clm_apply
      (hasFDerivAt_const v p)).fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [h3, he2, ContinuousLinearMap.integral_apply hi]
    simp only [(fderiv_comp_clm hh _ p).2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]

end MeasureTheory
