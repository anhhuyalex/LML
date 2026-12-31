/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# Log-mean-exponentials of functions with a bounded derivative in a parameter

Let `W x ω` be random variables that depend on a point `x` of a normed space, with a derivative
`W' x ω` in `x` of norm at most `D`. This file differentiates the log-mean-exponential
`x ↦ t⁻¹ log 𝔼 exp (t W x)` and the means `⟨·⟩_x` under its tilted law, the law with the density
`exp (t W x)` up to normalization. Two cases have the same proofs. In the first,
`W x ω = U (x + Z ω)` for a random vector `Z`: this is one step of a recursion of Parisi type. In
the second, `W x σ = H σ + ⟪x, σ⟫`: this is the free energy of a spin system in the external
field `x`.

## Main results

* `ProbabilityTheory.hasFDerivAt_logMeanExp_of_norm_le`: the derivative of the log-mean-exponential
  is `⟨W' x⟩_x`.
* `ProbabilityTheory.hasFDerivAt_integral_tilted_of_norm_le`: the derivative of `x ↦ ⟨F x⟩_x` is
  `⟨F' x⟩_x + t (⟨W' x ⊗ F x⟩_x - ⟨W' x⟩_x ⊗ ⟨F x⟩_x)`, for bounded `F` with a bounded derivative.
* `ProbabilityTheory.lipschitzWith_integral_tilted_of_norm_le`: if `F` is bounded by `C` and
  Lipschitz in `x` with the constant `K`, then `x ↦ ⟨F x⟩_x` has the Lipschitz constant
  `K + 2 |t| D C`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace ProbabilityTheory

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {t : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : E → Ω → ℝ} {W' : E → Ω → E →L[ℝ] ℝ} {D : ℝ}

private theorem norm_smul_le_abs_mul (t : ℝ) {v : F} {c : ℝ} (hv : ‖v‖ ≤ c) :
    ‖t • v‖ ≤ |t| * c := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg t)

omit [IsProbabilityMeasure μ] in
/-- Moving the parameter by at most `1` multiplies the density by at most `exp (|t| D)`. -/
private theorem norm_exp_mul_smul_le (hW : ∀ᵐ ω ∂μ, ∀ x, HasFDerivAt (W · ω) (W' x ω) x)
    (hD : ∀ᵐ ω ∂μ, ∀ x, ‖W' x ω‖ ≤ D) (t : ℝ) (x : E) :
    ∀ᵐ ω ∂μ, ∀ y ∈ Metric.ball x 1, ∀ (v : F) (c : ℝ), ‖v‖ ≤ c →
      ‖Real.exp (t * W y ω) • v‖ ≤ Real.exp (|t| * D) * Real.exp (t * W x ω) * c := by
  filter_upwards [hW, hD] with ω hW hD y hy v c hv
  have h1 : |W y ω - W x ω| ≤ D := by
    refine (convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hW z).hasFDerivWithinAt) (fun z _ => hD z) (mem_univ _) (mem_univ _)).trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans (hD 0)) ?_)
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 hy).le
  have h2 : t * (W y ω - W x ω) ≤ |t| * D := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) hv (norm_nonneg _) (Real.exp_pos _).le

/-- **The derivative of a log-mean-exponential in a parameter:** if the variables `W x` have the
derivatives `W' x` of norm at most `D`, then the derivative of `x ↦ logMeanExp (W x) μ t` is the
mean of `W' x` under the measure tilted by `t W x`. -/
theorem hasFDerivAt_logMeanExp_of_norm_le (hW : ∀ᵐ ω ∂μ, ∀ x, HasFDerivAt (W · ω) (W' x ω) x)
    (hD : ∀ᵐ ω ∂μ, ∀ x, ‖W' x ω‖ ≤ D) (hm : ∀ x, AEStronglyMeasurable (W x) μ) {x : E}
    (hm' : AEStronglyMeasurable (W' x) μ) (h0 : t = 0 → Integrable (W x) μ)
    (hi : Integrable (fun ω => Real.exp (t * W x ω)) μ) :
    HasFDerivAt (fun x => logMeanExp (W x) μ t) (∫ ω, W' x ω ∂μ.tilted fun ω => t * W x ω) x := by
  refine hasFDerivAt_logMeanExp_of_dominated (X' := W')
    (b := fun ω => Real.exp (|t| * D) * Real.exp (t * W x ω) * D)
    (Metric.ball_mem_nhds x one_pos) (.of_forall hm) h0 hi hm' ((hi.const_mul _).mul_const D) ?_
    (hW.mono fun ω h y _ => h y)
  filter_upwards [norm_exp_mul_smul_le (F := E →L[ℝ] ℝ) hW hD t x, hD] with ω h hD y hy
  exact h y hy _ _ (hD y)

/-- **The derivative of a tilted mean in a parameter:** let the variables `W x` have the derivatives
`W' x` of norm at most `D`, and let the vectors `G x` with `‖G x‖ ≤ C` have the derivatives `G' x`
of norm at most `C'`. Then the mean `⟨G x⟩_x` under the measure tilted by `t W x` has the derivative
`⟨G' x⟩_x + t (⟨W' x ⊗ G x⟩_x - ⟨W' x⟩_x ⊗ ⟨G x⟩_x)`. For `G = W'` this is the second derivative of
the log-mean-exponential. -/
theorem hasFDerivAt_integral_tilted_of_norm_le
    (hW : ∀ᵐ ω ∂μ, ∀ x, HasFDerivAt (W · ω) (W' x ω) x) (hD : ∀ᵐ ω ∂μ, ∀ x, ‖W' x ω‖ ≤ D)
    (hm : ∀ x, AEStronglyMeasurable (W x) μ) {x : E} (hm' : AEStronglyMeasurable (W' x) μ)
    (hi : Integrable (fun ω => Real.exp (t * W x ω)) μ) {G : E → Ω → F} {G' : E → Ω → E →L[ℝ] F}
    {C C' : ℝ} (hG : ∀ᵐ ω ∂μ, ∀ x, HasFDerivAt (G · ω) (G' x ω) x)
    (hC : ∀ᵐ ω ∂μ, ∀ x, ‖G x ω‖ ≤ C) (hC' : ∀ᵐ ω ∂μ, ∀ x, ‖G' x ω‖ ≤ C')
    (hGm : ∀ x, AEStronglyMeasurable (G x) μ) (hGm' : AEStronglyMeasurable (G' x) μ) :
    HasFDerivAt (fun x => ∫ ω, G x ω ∂μ.tilted fun ω => t * W x ω)
      ((∫ ω, G' x ω ∂μ.tilted fun ω => t * W x ω) +
        t • ((∫ ω, (W' x ω).smulRight (G x ω) ∂μ.tilted fun ω => t * W x ω) -
          (∫ ω, W' x ω ∂μ.tilted fun ω => t * W x ω).smulRight
            (∫ ω, G x ω ∂μ.tilted fun ω => t * W x ω))) x := by
  have he (y : E) : AEStronglyMeasurable (fun ω => Real.exp (t * W y ω)) μ :=
    ((hm y).aemeasurable.const_mul t).exp.aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun ω => (W' x ω).smulRight (G x ω)) μ :=
    (by fun_prop : Continuous fun p : (E →L[ℝ] ℝ) × F =>
      p.1.smulRight p.2).comp_aestronglyMeasurable (hm'.prodMk (hGm x))
  have hts (y : E) (ω : Ω) : (t • W' y ω).smulRight (G y ω) = t • (W' y ω).smulRight (G y ω) := by
    ext v; simp [mul_smul]
  have hsn : ∀ᵐ ω ∂μ, ∀ y, ‖(W' y ω).smulRight (G y ω)‖ ≤ D * C := by
    filter_upwards [hD, hC] with ω hD hC y
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hD y) (hC y) (norm_nonneg _) ((norm_nonneg _).trans (hD y))
  have h := hasFDerivAt_integral_tilted_of_dominated (E := fun y ω => t * W y ω)
    (E' := fun y ω => t • W' y ω) (F := G) (F' := G') (Metric.ball_mem_nhds x one_pos)
    (.of_forall he) hi ((he x).smul (hm'.const_smul t)) ((hi.const_mul _).mul_const (|t| * D))
    (by filter_upwards [norm_exp_mul_smul_le (F := E →L[ℝ] ℝ) hW hD t x, hD] with ω h hD y hy
        exact h y hy _ _ (norm_smul_le_abs_mul t (hD y)))
    (hW.mono fun ω h y _ => (h y).const_mul t)
    (.of_forall fun y => (he y).smul (hGm y))
    (hi.smul_bdd C (hGm x) (hC.mono fun ω h => h x))
    ((he x).smul (by simp only [hts]; exact hGm'.add (hsm.const_smul t)))
    ((hi.const_mul _).mul_const (C' + |t| * (D * C)))
    (by filter_upwards [norm_exp_mul_smul_le (F := E →L[ℝ] F) hW hD t x, hC', hsn]
          with ω h hC' hsn y hy
        rw [hts]
        exact h y hy _ _ ((norm_add_le _ _).trans
          (add_le_add (hC' y) (norm_smul_le_abs_mul t (hsn y)))))
    (hG.mono fun ω h y _ => h y)
  refine h.congr_fderiv ?_
  have := isProbabilityMeasure_tilted hi
  have hac : (μ.tilted fun ω => t * W x ω) ≪ μ := tilted_absolutelyContinuous _ _
  have i1 : Integrable (G' x) (μ.tilted fun ω => t * W x ω) :=
    .of_bound (hGm'.mono_ac hac) C' (hac.ae_le (hC'.mono fun ω h => h x))
  have i2 : Integrable (fun ω => t • (W' x ω).smulRight (G x ω)) (μ.tilted fun ω => t * W x ω) :=
    (Integrable.of_bound (hsm.mono_ac hac) (D * C) (hac.ae_le (hsn.mono fun ω h => h x))).smul t
  simp only [hts]
  rw [integral_add i1 i2, integral_smul, integral_smul]
  ext v
  simp [mul_smul, smul_sub, add_sub_assoc]

/-- **A tilted mean is Lipschitz in the parameter:** let the variables `W x` have derivatives of
norm at most `D`, and let the vectors `G x` be bounded by `C` and Lipschitz in `x` with the constant
`K`. Then `x ↦ ⟨G x⟩_x`, the mean under the measure tilted by `t W x`, has the Lipschitz constant
`K + 2 |t| D C`. -/
theorem lipschitzWith_integral_tilted_of_norm_le {D C K : ℝ≥0}
    (hW : ∀ᵐ ω ∂μ, ∀ x, HasFDerivAt (W · ω) (W' x ω) x) (hD : ∀ᵐ ω ∂μ, ∀ x, ‖W' x ω‖ ≤ D)
    (hm : ∀ x, AEStronglyMeasurable (W x) μ) (hm' : ∀ x, AEStronglyMeasurable (W' x) μ)
    (hi : ∀ x, Integrable (fun ω => Real.exp (t * W x ω)) μ) {G : E → Ω → F}
    (hC : ∀ᵐ ω ∂μ, ∀ x, ‖G x ω‖ ≤ C) (hK : ∀ᵐ ω ∂μ, LipschitzWith K (G · ω))
    (hGm : ∀ x, AEStronglyMeasurable (G x) μ) :
    LipschitzWith (K + 2 * Real.nnabs t * D * C)
      fun x => ∫ ω, G x ω ∂μ.tilted fun ω => t * W x ω := by
  refine .of_dist_le_mul fun x y => ?_
  have hac (z : E) : (μ.tilted fun ω => t * W z ω) ≪ μ := tilted_absolutelyContinuous _ _
  have hP (z : E) := isProbabilityMeasure_tilted (hi z)
  have hGi (z z' : E) : Integrable (G z) (μ.tilted fun ω => t * W z' ω) :=
    .of_bound ((hGm z).mono_ac (hac z')) C ((hac z').ae_le (hC.mono fun ω h => h z))
  have h1 : ‖(∫ ω, G x ω ∂μ.tilted fun ω => t * W x ω) -
      ∫ ω, G y ω ∂μ.tilted fun ω => t * W x ω‖ ≤ K * ‖x - y‖ := by
    rw [← integral_sub (hGi x x) (hGi y x)]
    exact norm_integral_tilted_le_of_ae_norm_le (hi x) (hK.mono fun ω h => by
      simpa only [dist_eq_norm] using h.dist_le_mul x y)
  have h2 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 2 * |t| * D * C)
    (fun z _ => (hasFDerivAt_integral_tilted_of_norm_le hW hD hm (hm' z) (hi z)
      (G := fun _ => G y) (G' := fun _ _ => 0) (C' := 0)
      (ae_of_all _ fun ω z => hasFDerivAt_const _ _) (hC.mono fun ω h _ => h y) (by simp)
      (fun _ => hGm y) aestronglyMeasurable_const).hasFDerivWithinAt) (fun z _ => ?_)
    (mem_univ y) (mem_univ x)
  · rw [dist_eq_norm, dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast [Real.coe_nnabs]
    ring
  · have e : 2 * |t| * (D : ℝ) * C = |t| * (2 * (D * C)) := by ring
    simp only [integral_zero, zero_add, norm_smul, Real.norm_eq_abs, e]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg t)
    rw [two_mul]
    refine add_le_add (norm_integral_tilted_le_of_ae_norm_le (hi z) ?_) ?_
    · filter_upwards [hD, hC] with ω hD hC
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hD z) (hC y) (norm_nonneg _) D.val_nonneg
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (norm_integral_tilted_le_of_ae_norm_le (hi z) (hD.mono fun ω h => h z))
        (norm_integral_tilted_le_of_ae_norm_le (hi z) (hC.mono fun ω h => h y)) (norm_nonneg _)
        D.val_nonneg

end ProbabilityTheory
