/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.TiltedIntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance

/-!
# Variance under quadratically confined affine constraints

A bound on the second derivative along a fixed direction gives a lower bound on the
variance of a continuous linear observable under an exponential tilt.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace MeasureTheory

private theorem hasDerivAt_comp_apply_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (x v : E) (c : ℝ)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d (L x + c)) :
    HasDerivAt (fun t : ℝ => f (L (x + t • v) + c)) (d * L v) 0 :=
  hf.comp_of_eq 0 ((L.hasFDerivAt.hasLineDerivAt v).add_const c)
    (by rw [zero_smul, add_zero])

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

private theorem hasLineDerivAt_quad_sub_sum_sub_linear
    (κ : ℝ) {u : ι → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k))
    (a : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (b : E →L[ℝ] ℝ) (x v : E) :
    HasLineDerivAt ℝ (fun y => κ * ‖y‖ ^ 2 - ∑ k, u k (a k y + c k) - b y)
      (2 * κ * ⟪x, v⟫ - ∑ k, deriv (u k) (a k x + c k) * a k v - b v) x v := by
  have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hU : HasDerivAt (fun t : ℝ => ∑ k, u k (a k (x + t • v) + c k))
      (∑ k, deriv (u k) (a k x + c k) * a k v) 0 :=
    HasDerivAt.fun_sum fun k _ =>
      hasDerivAt_comp_apply_add_smul (a k) x v (c k) (hu k _).hasDerivAt
  simpa only [HasLineDerivAt, zero_smul, add_zero, ← mul_assoc, mul_comm κ 2,
    Pi.sub_apply] using ((hp.norm_sq.const_mul κ).fun_sub hU).fun_sub
      (b.hasFDerivAt.hasLineDerivAt v)

private theorem hasLineDerivAt_linear_sub_sum_sub_const
    (κ : ℝ) {u : ι → ℝ → ℝ} (hu' : ∀ k, Differentiable ℝ (deriv (u k)))
    (a : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (b : E →L[ℝ] ℝ) (x v : E) :
    HasLineDerivAt ℝ (fun y => 2 * κ * ⟪y, v⟫ -
      ∑ k, deriv (u k) (a k y + c k) * a k v - b v)
      (2 * κ * ‖v‖ ^ 2 - ∑ k, deriv (deriv (u k)) (a k x + c k) * (a k v) ^ 2) x v := by
  have hU : HasDerivAt (fun t : ℝ => ∑ k, deriv (u k) (a k (x + t • v) + c k) * a k v)
      (∑ k, deriv (deriv (u k)) (a k x + c k) * (a k v) ^ 2) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h := hasDerivAt_comp_apply_add_smul (a k) x v (c k) (hu' k _).hasDerivAt
    simpa only [sq, mul_assoc, Pi.mul_apply] using h.mul_const (a k v)
  have hv := ((innerSL ℝ v).hasFDerivAt (x := x)).hasLineDerivAt v
  simpa only [HasLineDerivAt, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    real_inner_comm v _, Pi.sub_apply] using ((hv.const_mul (2 * κ)).sub hU).sub_const (b v)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- The potential `∑ₖ uₖ (aₖ x + cₖ) + b x - κ ‖x‖²` is measurable, and it is confining when
the `uₖ` are bounded above. -/
private theorem measurable_and_neg_quad_sub_sum_sub_linear_le (κ : ℝ) {B : ℝ} {u : ι → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) (hub : ∀ k x, u k x ≤ B) (a : ι → E →L[ℝ] ℝ) (c : ι → ℝ)
    (b : E →L[ℝ] ℝ) :
    Measurable (fun x : E => -(κ * ‖x‖ ^ 2 - ∑ k, u k (a k x + c k) - b x)) ∧
      ∀ x : E, -(κ * ‖x‖ ^ 2 - ∑ k, u k (a k x + c k) - b x) ≤
        (Fintype.card ι : ℝ) * B + ‖b‖ * ‖x‖ - κ * ‖x‖ ^ 2 := by
  refine ⟨(((measurable_norm.pow_const 2).const_mul κ).sub (Finset.measurable_sum _ fun k _ =>
    (hu k).continuous.measurable.comp ((a k).continuous.measurable.add_const _))).sub
      b.continuous.measurable |>.neg, fun x => ?_⟩
  have hsum : ∑ k, u k (a k x + c k) ≤ (Fintype.card ι : ℝ) * B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun (k : ι) _ => hub k (a k x + c k)
  have hbx := (le_abs_self (b x)).trans (b.le_opNorm x)
  linarith

/-- For quadratic confinement and a sum of potentials of affine constraints, the variance of
a linear observable is bounded below by the squared change in that observable along the
chosen direction divided by the directional curvature bound, when the latter is positive.
The multiplied form also holds in the zero direction. -/
theorem sq_apply_le_variance_tilted_mul_of_affine_potential
    {κ B D₁ D₂ : ℝ} (hκ : 0 < κ) {u : ι → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) (hu' : ∀ k, Differentiable ℝ (deriv (u k)))
    (hub : ∀ k x, u k x ≤ B)
    (h₁ : ∀ k x, |deriv (u k) x| ≤ D₁) (h₂ : ∀ k x, |deriv (deriv (u k)) x| ≤ D₂)
    (a : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (b L : E →L[ℝ] ℝ) (v : E) :
    (L v) ^ 2 ≤ Var[L; μ₀.tilted fun x => -(κ * ‖x‖ ^ 2 - ∑ k, u k (a k x + c k) - b x)] *
      (2 * κ * ‖v‖ ^ 2 + D₂ * ∑ k, (a k v) ^ 2) := by
  let H (x : E) := κ * ‖x‖ ^ 2 - ∑ k, u k (a k x + c k) - b x
  let μ := μ₀.tilted (-H)
  let S (x : E) := 2 * κ * ⟪x, v⟫ - ∑ k, deriv (u k) (a k x + c k) * a k v - b v
  let S' (x : E) := 2 * κ * ‖v‖ ^ 2 - ∑ k, deriv (deriv (u k)) (a k x + c k) * (a k v) ^ 2
  have hH (x : E) : HasLineDerivAt ℝ H (S x) x v :=
    hasLineDerivAt_quad_sub_sum_sub_linear κ hu a c b x v
  have hS (x : E) : HasLineDerivAt ℝ S (S' x) x v :=
    hasLineDerivAt_linear_sub_sum_sub_const κ hu' a c b x v
  obtain ⟨hHm, hconf⟩ : Measurable (-H) ∧
      ∀ x, (-H) x ≤ (Fintype.card ι : ℝ) * B + ‖b‖ * ‖x‖ - κ * ‖x‖ ^ 2 :=
    measurable_and_neg_quad_sub_sum_sub_linear_le κ hu hub a c b
  have hZ := integrable_exp_of_confining (μ := μ₀) hκ hHm.aestronglyMeasurable hconf
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  have hlin (A : E →L[ℝ] ℝ) : MemLp (fun x => A x) 2 μ :=
    memLp_of_poly_bound_of_confining hκ hHm.aestronglyMeasurable hconf
      A.continuous.aestronglyMeasurable
      (C := ‖A‖) (m := 1) (fun x => by
        simpa only [pow_one] using (A.le_opNorm x).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))) 2
  have hSu (k : ι) : MemLp (fun x => deriv (u k) (a k x + c k) * a k v) 2 μ := by
    have hm := (hu' k).continuous.measurable.comp ((a k).continuous.measurable.add_const (c k))
    exact (MemLp.of_bound hm.aestronglyMeasurable D₁ (ae_of_all _ fun x => h₁ k _)).mul_const _
  have hS2 : MemLp S 2 μ := by
    have hl := ((hlin (innerSL ℝ v)).const_mul (2 * κ)).sub
      (memLp_finsetSum Finset.univ fun k _ => hSu k)
    refine MemLp.ae_eq (ae_of_all _ fun x => ?_) (hl.sub (memLp_const (b v)))
    simp only [S, Pi.sub_apply, innerSL_apply_apply, real_inner_comm v x]
  have hS'i : Integrable S' μ := by
    have hb (k : ι) : Integrable (fun x => deriv (deriv (u k)) (a k x + c k)) μ :=
      (MemLp.of_bound ((measurable_deriv (deriv (u k))).comp
        ((a k).continuous.measurable.add_const (c k))).aestronglyMeasurable D₂
          (ae_of_all _ fun x => h₂ k _)).integrable le_rfl
    exact (integrable_const _).sub (integrable_finsetSum Finset.univ fun k _ => (hb k).mul_const _)
  have hI : (∫ x, S x ^ 2 ∂μ) = ∫ x, S' x ∂μ := by
    simpa only [μ, pow_two, smul_eq_mul] using (integral_lineDeriv_tilted_neg_eq_integral_smul
      (fun x _ => hH x) hS hZ (hS2.integrable one_le_two) hS'i (hS2.integrable_mul hS2)).symm
  have hIle : (∫ x, S' x ∂μ) ≤ 2 * κ * ‖v‖ ^ 2 + D₂ * ∑ k, (a k v) ^ 2 := by
    refine (integral_mono hS'i (integrable_const _) fun x => (?_ : _ - _ ≤ _)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    have hs : ∑ k, -D₂ * (a k v) ^ 2 ≤ ∑ k, deriv (deriv (u k)) (a k x + c k) * (a k v) ^ 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ((abs_le.mp (h₂ k _)).1) (sq_nonneg _)
    rw [← Finset.mul_sum, neg_mul] at hs
    linarith
  have hv := sq_integral_lineDeriv_le_variance_mul_integral_sq hH
    (fun x => L.hasFDerivAt.hasLineDerivAt v) hZ (hlin L) hS2 (integrable_const _)
  rw [integral_const, probReal_univ, one_smul, hI] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hIle (variance_nonneg _ _))

end MeasureTheory
