/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The derivative of a Gaussian average in its location

Let `Z` be a standard Gaussian vector of a finite-dimensional inner product space `E`, and let
`b ≠ 0`. The average `x ↦ 𝔼 g(x + b Z)` is differentiable for every measurable `g` of at most
exponential growth, with derivative `v ↦ b⁻¹ 𝔼 [⟪Z, v⟫ g(x + b Z)]`: the derivative falls on the
Gaussian density and not on `g`. Since `𝔼 |⟪Z, v⟫| = √(2/π) ‖v‖`, a bound `M` for `g` gives the
bound `√(2/π) M / |b|` for the derivative, in any dimension.

## Main results

* `ProbabilityTheory.hasFDerivAt_integral_comp_add_smul_stdGaussian`: the derivative.
* `ProbabilityTheory.norm_fderiv_integral_comp_add_smul_stdGaussian_le`: its bound.

## References

* R. van Handel, *Probability in High Dimension*, proof of Lemma 9.11.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Cameron–Martin weight `exp (⟪z, b⁻¹ (y - x)⟫ - ‖b⁻¹ (y - x)‖² / 2)` as a function of `y`,
and its derivative. -/
private theorem hasFDerivAt_exp_inner_sub (x y z : E) (b : ℝ) :
    HasFDerivAt (fun y ↦ exp (⟪z, b⁻¹ • (y - x)⟫ - ‖b⁻¹ • (y - x)‖ ^ 2 / 2))
      (exp (⟪z, b⁻¹ • (y - x)⟫ - ‖b⁻¹ • (y - x)‖ ^ 2 / 2) •
        (b⁻¹ • innerSL ℝ z - b⁻¹ ^ 2 • innerSL ℝ (y - x))) y := by
  have h : HasFDerivAt (fun y : E ↦ b⁻¹ • (y - x)) (b⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id y).sub_const x).const_smul b⁻¹
  simp only [div_eq_mul_inv]
  refine (((innerSL ℝ z).hasFDerivAt.comp y h).fun_sub
    (h.norm_sq.mul_const (2 : ℝ)⁻¹)).exp.congr_fderiv ?_
  ext v
  simp [real_inner_smul_right]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On the unit ball around `x`, the derivative of the Cameron–Martin weight is at most an
exponential of `‖z‖`. -/
private theorem norm_exp_inner_sub_smul_le {x y : E} (hy : ‖y - x‖ ≤ 1) (z : E) (b : ℝ) :
    ‖exp (⟪z, b⁻¹ • (y - x)⟫ - ‖b⁻¹ • (y - x)‖ ^ 2 / 2) •
      (b⁻¹ • innerSL ℝ z - b⁻¹ ^ 2 • innerSL ℝ (y - x))‖ ≤
        exp (2 * |b⁻¹| * ‖z‖ + |b⁻¹| ^ 2) := by
  have h1 : ⟪z, b⁻¹ • (y - x)⟫ - ‖b⁻¹ • (y - x)‖ ^ 2 / 2 ≤ |b⁻¹| * ‖z‖ :=
    calc _ ≤ ⟪z, b⁻¹ • (y - x)⟫ := sub_le_self _ (by positivity)
      _ ≤ ‖z‖ * (|b⁻¹| * ‖y - x‖) :=
        (real_inner_le_norm _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ‖z‖ * (|b⁻¹| * 1) := by gcongr
      _ = _ := by ring
  have h2 : ‖b⁻¹ • innerSL ℝ z - b⁻¹ ^ 2 • innerSL ℝ (y - x)‖ ≤
      exp (|b⁻¹| * ‖z‖ + |b⁻¹| ^ 2) := by
    refine (norm_sub_le _ _).trans (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _)))
    simp only [norm_smul, norm_pow, innerSL_apply_norm, Real.norm_eq_abs]
    gcongr
    exact mul_le_of_le_one_right (by positivity) hy
  rw [norm_smul, norm_of_nonneg (exp_nonneg _)]
  calc _ ≤ exp (|b⁻¹| * ‖z‖) * exp (|b⁻¹| * ‖z‖ + |b⁻¹| ^ 2) := by gcongr
    _ = _ := by rw [← exp_add]; ring_nf

omit [NormedSpace ℝ F] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exponential growth of `g` passes to `z ↦ g (x + b z)`. -/
private theorem norm_comp_add_smul_le {g : E → F} {C r : ℝ}
    (hgC : ∀ y, ‖g y‖ ≤ C * exp (r * ‖y‖)) (b : ℝ) (x z : E) :
    ‖g (x + b • z)‖ ≤ C * exp (|r| * ‖x‖) * exp (|r| * |b| * ‖z‖) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hgC 0)
  calc ‖g (x + b • z)‖ ≤ C * exp (|r| * (‖x‖ + |b| * ‖z‖)) := by
        refine (hgC _).trans ?_
        gcongr
        · exact le_abs_self r
        · exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

/-- **The derivative of a Gaussian average in its location.** If `‖g y‖ ≤ C exp (r ‖y‖)` for every
`y`, then for `b ≠ 0` the Gaussian average `x ↦ 𝔼 g(x + b Z)` is differentiable, with derivative
`v ↦ b⁻¹ 𝔼 [⟪Z, v⟫ g(x + b Z)]`. The function `g` need not be continuous: the derivative falls on
the Gaussian density. -/
theorem hasFDerivAt_integral_comp_add_smul_stdGaussian {g : E → F} (hg : StronglyMeasurable g)
    {C r : ℝ} (hgC : ∀ y, ‖g y‖ ≤ C * exp (r * ‖y‖)) {b : ℝ} (hb : b ≠ 0) (x : E) :
    HasFDerivAt (fun y ↦ ∫ z, g (y + b • z) ∂stdGaussian E)
      (b⁻¹ • ∫ z, (innerSL ℝ z).smulRight (g (x + b • z)) ∂stdGaussian E) x := by
  have hgm : AEStronglyMeasurable (fun z ↦ g (x + b • z)) (stdGaussian E) :=
    (hg.comp_measurable (by fun_prop)).aestronglyMeasurable
  have hint (c : ℝ) : Integrable (fun z : E ↦ exp (c * ‖z‖)) (stdGaussian E) :=
    HasGaussianLaw.integrable_exp_mul_norm (P := stdGaussian E) IsGaussian.hasGaussianLaw_id c
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := stdGaussian E) (x₀ := x)
    (F := fun y z ↦ exp (⟪z, b⁻¹ • (y - x)⟫ - ‖b⁻¹ • (y - x)‖ ^ 2 / 2) • g (x + b • z))
    (F' := fun y z ↦ (exp (⟪z, b⁻¹ • (y - x)⟫ - ‖b⁻¹ • (y - x)‖ ^ 2 / 2) •
      (b⁻¹ • innerSL ℝ z - b⁻¹ ^ 2 • innerSL ℝ (y - x))).smulRight (g (x + b • z)))
    (bound := fun z ↦ exp (|b⁻¹| ^ 2) * (C * exp (|r| * ‖x‖)) *
      exp ((2 * |b⁻¹| + |r| * |b|) * ‖z‖))
    (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ((hint _).const_mul _) ?_
  · -- the Cameron–Martin formula moves the location from `g` to the weight
    have hF (y : E) : ∫ z, g (y + b • z) ∂stdGaussian E = ∫ z,
        exp (⟪z, b⁻¹ • (y - x)⟫ - ‖b⁻¹ • (y - x)‖ ^ 2 / 2) • g (x + b • z) ∂stdGaussian E := by
      rw [← TauCeti.Probability.integral_comp_add_right_stdGaussian (fun z ↦ g (x + b • z))]
      congr with z
      rw [smul_add, smul_smul, mul_inv_cancel₀ hb, one_smul]
      congr 1
      abel
    simp only [hF]
    refine key.congr_fderiv ?_
    rw [← integral_smul]
    congr with z v
    simp [smul_smul]
  · exact .of_forall fun y ↦ (Measurable.aestronglyMeasurable (by fun_prop)).smul hgm
  · simpa using ((hint _).const_mul _).mono' hgm
      (.of_forall (norm_comp_add_smul_le hgC b x))
  · have hs : Continuous fun p : (E →L[ℝ] ℝ) × F ↦ p.1.smulRight p.2 := by fun_prop
    exact hs.comp_aestronglyMeasurable
      ((Continuous.aestronglyMeasurable (by fun_prop)).prodMk hgm)
  · refine .of_forall fun z y hy ↦ ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ exp (2 * |b⁻¹| * ‖z‖ + |b⁻¹| ^ 2) *
          (C * exp (|r| * ‖x‖) * exp (|r| * |b| * ‖z‖)) := by
          gcongr
          · exact norm_exp_inner_sub_smul_le (mem_ball_iff_norm.1 hy).le z b
          · exact norm_comp_add_smul_le hgC b x z
      _ = _ := by rw [add_mul, exp_add, exp_add]; ring
  · exact .of_forall fun z y _ ↦ (hasFDerivAt_exp_inner_sub x y z b).smul_const _

/-- The operator `v ↦ 𝔼 [⟪Z, v⟫ h(Z)]` has norm at most `√(2/π) M` when `‖h‖ ≤ M`, since
`𝔼 |⟪Z, v⟫| = √(2/π) ‖v‖`. -/
theorem norm_integral_innerSL_smulRight_stdGaussian_le {h : E → F} {M : ℝ}
    (hM : ∀ z, ‖h z‖ ≤ M) :
    ‖∫ z, (innerSL ℝ z).smulRight (h z) ∂stdGaussian E‖ ≤ √(2 / π) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  by_cases hi : Integrable (fun z ↦ (innerSL ℝ z).smulRight (h z)) (stdGaussian E)
  swap
  · rw [integral_undef hi, norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : Integrable (fun z ↦ ⟪v, z⟫) (stdGaussian E) :=
    IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ v)
  rw [ContinuousLinearMap.integral_apply hi]
  calc _ ≤ ∫ z, |⟪v, z⟫| * M ∂stdGaussian E := by
        refine norm_integral_le_of_norm_le (hv.abs.mul_const M) (.of_forall fun z ↦ ?_)
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, innerSL_apply_apply, real_inner_comm]
        exact mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)
    _ = _ := by
        rw [integral_mul_const, TauCeti.Probability.integral_abs_inner_stdGaussian]
        ring

/-- **Gaussian smoothing of a bounded function is Lipschitz with a dimension-free constant**: if
`‖g‖ ≤ M`, the derivative of `x ↦ 𝔼 g(x + b Z)` has norm at most `|b|⁻¹ √(2/π) M`. -/
theorem norm_fderiv_integral_comp_add_smul_stdGaussian_le {g : E → F}
    (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {b : ℝ} (hb : b ≠ 0) (x : E) :
    ‖fderiv ℝ (fun y ↦ ∫ z, g (y + b • z) ∂stdGaussian E) x‖ ≤ |b|⁻¹ * (√(2 / π) * M) := by
  rw [(hasFDerivAt_integral_comp_add_smul_stdGaussian (C := M) (r := 0) hg (by simpa using hM)
    hb x).fderiv, norm_smul, Real.norm_eq_abs, abs_inv]
  gcongr
  exact norm_integral_innerSL_smulRight_stdGaussian_le fun z ↦ hM _

end ProbabilityTheory
