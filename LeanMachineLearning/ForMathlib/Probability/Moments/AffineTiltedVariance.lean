/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaConfined
public import LeanMachineLearning.ForMathlib.Probability.Moments.TiltedIntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variance under quadratically confined affine constraints

A bound on the second derivative along a fixed direction gives a lower bound on the
variance of a continuous linear observable under an exponential tilt.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace MeasureTheory

private theorem hasDerivAt_apply_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (x v : E) :
    HasDerivAt (fun t : ℝ => L (x + t • v)) (L v) 0 := by
  simpa only [map_add, map_smul, smul_eq_mul, id_eq, one_mul] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (L v)).const_add (L x)

private theorem hasDerivAt_comp_apply_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (x v : E) (c : ℝ)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d (L x + c)) :
    HasDerivAt (fun t : ℝ => f (L (x + t • v) + c)) (d * L v) 0 :=
  hf.comp_of_eq 0 ((hasDerivAt_apply_add_smul L x v).add_const c)
    (by rw [zero_smul, add_zero])

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

private theorem hasLineDerivAt_quad_sub_sum_sub_linear
    (κ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (a : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (b : E →L[ℝ] ℝ) (x v : E) :
    HasLineDerivAt ℝ (fun y => κ * ‖y‖ ^ 2 - ∑ k, u (a k y + c k) - b y)
      (2 * κ * ⟪x, v⟫ - ∑ k, deriv u (a k x + c k) * a k v - b v) x v := by
  have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hU : HasDerivAt (fun t : ℝ => ∑ k, u (a k (x + t • v) + c k))
      (∑ k, deriv u (a k x + c k) * a k v) 0 :=
    HasDerivAt.fun_sum fun k _ =>
      hasDerivAt_comp_apply_add_smul (a k) x v (c k) (hu _).hasDerivAt
  simpa only [HasLineDerivAt, zero_smul, add_zero, ← mul_assoc, mul_comm κ 2,
    Pi.sub_apply] using ((hp.norm_sq.const_mul κ).fun_sub hU).fun_sub
      (hasDerivAt_apply_add_smul b x v)

private theorem hasLineDerivAt_linear_sub_sum_sub_const
    (κ : ℝ) {u : ℝ → ℝ} (hu' : Differentiable ℝ (deriv u))
    (a : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (b : E →L[ℝ] ℝ) (x v : E) :
    HasLineDerivAt ℝ (fun y => 2 * κ * ⟪y, v⟫ -
      ∑ k, deriv u (a k y + c k) * a k v - b v)
      (2 * κ * ‖v‖ ^ 2 - ∑ k, deriv (deriv u) (a k x + c k) * (a k v) ^ 2) x v := by
  have hU : HasDerivAt (fun t : ℝ => ∑ k, deriv u (a k (x + t • v) + c k) * a k v)
      (∑ k, deriv (deriv u) (a k x + c k) * (a k v) ^ 2) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h := hasDerivAt_comp_apply_add_smul (a k) x v (c k) (hu' _).hasDerivAt
    simpa only [sq, mul_assoc, Pi.mul_apply] using h.mul_const (a k v)
  have hv := hasDerivAt_apply_add_smul (innerSL ℝ v) x v
  simpa only [HasLineDerivAt, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    real_inner_comm v _, Pi.sub_apply] using ((hv.const_mul (2 * κ)).sub hU).sub_const (b v)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]

/-- For quadratic confinement and a sum of potentials of affine constraints, the variance of
a linear observable is bounded below by the squared change in that observable along the
chosen direction divided by the directional curvature bound, when the latter is positive.
The multiplied form also holds in the zero direction. -/
theorem sq_apply_le_variance_tilted_mul_of_affine_potential
    {κ B D₁ D₂ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (hub : ∀ x, u x ≤ B)
    (h₁ : ∀ x, |deriv u x| ≤ D₁) (h₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (a : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (b L : E →L[ℝ] ℝ) (v : E) :
    let H (x : E) := κ * ‖x‖ ^ 2 - ∑ k, u (a k x + c k) - b x
    (L v) ^ 2 ≤ Var[(fun x => L x); μ₀.tilted (-H)] *
      (2 * κ * ‖v‖ ^ 2 + D₂ * ∑ k, (a k v) ^ 2) := by
  let H (x : E) := κ * ‖x‖ ^ 2 - ∑ k, u (a k x + c k) - b x
  change (L v) ^ 2 ≤ Var[(fun x => L x); μ₀.tilted (-H)] * _
  let μ := μ₀.tilted (-H)
  let S (x : E) := 2 * κ * ⟪x, v⟫ - ∑ k, deriv u (a k x + c k) * a k v - b v
  let S' (x : E) := 2 * κ * ‖v‖ ^ 2 - ∑ k, deriv (deriv u) (a k x + c k) * (a k v) ^ 2
  have hH (x : E) : HasLineDerivAt ℝ H (S x) x v :=
    hasLineDerivAt_quad_sub_sum_sub_linear κ hu a c b x v
  have hS (x : E) : HasLineDerivAt ℝ S (S' x) x v :=
    hasLineDerivAt_linear_sub_sum_sub_const κ hu' a c b x v
  have hHm : Measurable (-H) := by
    change Measurable fun x : E => -(κ * ‖x‖ ^ 2 - ∑ k, u (a k x + c k) - b x)
    exact (((measurable_norm.pow_const 2).const_mul κ).sub (Finset.measurable_sum _ fun k _ =>
      hu.continuous.measurable.comp ((a k).continuous.measurable.add_const _))).sub
        b.continuous.measurable |>.neg
  have hconf (x : E) : (-H) x ≤ (Fintype.card ι : ℝ) * B + ‖b‖ * ‖x‖ - κ * ‖x‖ ^ 2 := by
    have hsum : ∑ k, u (a k x + c k) ≤ (Fintype.card ι : ℝ) * B := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (k : ι) _ => hub (a k x + c k)
    have hbx := (le_abs_self (b x)).trans (b.le_opNorm x)
    change -(κ * ‖x‖ ^ 2 - ∑ k, u (a k x + c k) - b x) ≤ _
    linarith
  have hZ := integrable_exp_of_confining (μ := μ₀) hκ hHm hconf
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  have hlin (A : E →L[ℝ] ℝ) : MemLp (fun x => A x) 2 μ := by
    exact memLp_of_poly_bound_of_confining hκ hHm hconf A.continuous.aestronglyMeasurable
      (C := ‖A‖) (m := 1) (fun x => by
        simpa only [pow_one] using (A.le_opNorm x).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))) 2
  have hSu (k : ι) : MemLp (fun x => deriv u (a k x + c k) * a k v) 2 μ := by
    have hm := hu'.continuous.measurable.comp ((a k).continuous.measurable.add_const (c k))
    exact (MemLp.of_bound hm.aestronglyMeasurable D₁ (ae_of_all _ fun x => h₁ _)).mul_const _
  have hS2 : MemLp S 2 μ := by
    have hl := ((hlin (innerSL ℝ v)).const_mul (2 * κ)).sub
      (memLp_finsetSum Finset.univ fun k _ => hSu k)
    refine MemLp.ae_eq (ae_of_all _ fun x => ?_) (hl.sub (memLp_const (b v)))
    simp only [S, Pi.sub_apply, innerSL_apply_apply, real_inner_comm v x]
  have hS'i : Integrable S' μ := by
    have hm (k : ι) : Measurable fun x => deriv (deriv u) (a k x + c k) :=
      (measurable_deriv (f := deriv u)).comp ((a k).continuous.measurable.add_const (c k))
    have hb (k : ι) : Integrable (fun x => deriv (deriv u) (a k x + c k)) μ :=
      (MemLp.of_bound (hm k).aestronglyMeasurable D₂ (ae_of_all _ fun x => h₂ _)).integrable
        le_rfl
    exact (integrable_const _).sub (integrable_finsetSum Finset.univ fun k _ => (hb k).mul_const _)
  have hI : (∫ x, S x ^ 2 ∂μ) = ∫ x, S' x ∂μ := by
    simpa only [μ, pow_two] using (integral_lineDeriv_tilted_neg_eq_integral_mul
      (fun x _ => hH x) hS hZ (hS2.integrable one_le_two) hS'i (hS2.integrable_mul hS2)).symm
  have hIle : (∫ x, S' x ∂μ) ≤ 2 * κ * ‖v‖ ^ 2 + D₂ * ∑ k, (a k v) ^ 2 := by
    have he : (∫ _ : E, (2 * κ * ‖v‖ ^ 2 + D₂ * ∑ k, (a k v) ^ 2) ∂μ) =
        2 * κ * ‖v‖ ^ 2 + D₂ * ∑ k, (a k v) ^ 2 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← he]
    refine integral_mono hS'i (integrable_const _) fun x => ?_
    have hs : ∑ k, -D₂ * (a k v) ^ 2 ≤ ∑ k, deriv (deriv u) (a k x + c k) * (a k v) ^ 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ((abs_le.mp (h₂ _)).1) (sq_nonneg _)
    rw [← Finset.mul_sum, neg_mul] at hs
    change S' x ≤ _
    dsimp only [S']
    linarith
  have hv := sq_integral_lineDeriv_le_variance_mul_integral_sq hH
    (fun x => hasDerivAt_apply_add_smul L x v) hZ (hlin L) hS2 (integrable_const _)
  change (∫ x, L v ∂μ) ^ 2 ≤ Var[(fun x => L x); μ] * ∫ x, S x ^ 2 ∂μ at hv
  rw [integral_const, probReal_univ, one_smul, hI] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hIle (variance_nonneg _ _))

end MeasureTheory
