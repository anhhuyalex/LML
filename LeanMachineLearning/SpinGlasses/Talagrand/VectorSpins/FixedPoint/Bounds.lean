/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Bounds
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Energy
public import Mathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry

/-!
# Frobenius bounds for the replica-symmetric equations (end of the proof of Corollary 1.12.5)

If `q` and `ρ` satisfy the fixed-point equations (1.372)--(1.373) for spins with
`∑ᵤ ξᵤ² ≤ r`, then `‖q‖_F² ≤ r²` and `‖ρ‖_F² ≤ r²`.  These are the two hypotheses that
`abs_deriv_skVectorCavityAverage_le` and `abs_deriv_skVectorCavityAverage_le_sqrt` need.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- **The Frobenius bounds of Eq. (1.382) for the fixed point.**  If `q` and `ρ` satisfy the
replica-symmetric equations (1.372)--(1.373) for a random log-density `e ω` and spins with
`∑ᵤ ξᵤ² ≤ r`, then `∑ᵤᵥ qᵤᵥ² ≤ r²` and `∑ᵤᵥ ρᵤᵥ² ≤ r²`. -/
theorem sum_sq_skVectorFixedPoint_le {D : Type*} [Fintype D] (μ : Measure α)
    [IsProbabilityMeasure μ] (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (q ρ : D → D → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → α → ℝ}
    (hE : ∀ ω, Integrable (fun a => Real.exp (e ω a)) μ)
    (hEm : Measurable fun p : Ω × α => e p.1 p.2)
    (hρ : ∀ u v, ρ u v = ∫ ω, ∫ a, ξ a u * ξ a v ∂(μ.tilted (e ω)) ∂P)
    (hq : ∀ u v, q u v = ∫ ω, (∫ a, ξ a u ∂(μ.tilted (e ω))) *
      (∫ a, ξ a v ∂(μ.tilted (e ω))) ∂P) :
    (∑ u, ∑ v, q u v ^ 2 ≤ r ^ 2) ∧ (∑ u, ∑ v, ρ u v ^ 2 ≤ r ^ 2) := by
  have hprob (ω : Ω) : IsProbabilityMeasure (μ.tilted (e ω)) := isProbabilityMeasure_tilted (hE ω)
  have hm (u v : D) : Measurable fun a => ξ a u * ξ a v := (hξ u).mul (hξ v)
  -- Jensen's inequality, first for the Gibbs average at fixed `ω`, then for the average over `ω`
  have hG (ω : Ω) : ∑ u, (∫ a, ξ a u ∂(μ.tilted (e ω))) ^ 2 ≤ r :=
    sum_sq_integral_le_of_forall_sum_sq_le hξ hbound
  have hξ₂ (a : α) : ∑ j : D × D, (ξ a j.1 * ξ a j.2) ^ 2 ≤ r ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact sum_sum_sq_spin_mul_le ξ hbound a a
  have hH (ω : Ω) : ∑ j : D × D, (∫ a, ξ a j.1 * ξ a j.2 ∂(μ.tilted (e ω))) ^ 2 ≤ r ^ 2 :=
    sum_sq_integral_le_of_forall_sum_sq_le (fun j : D × D => hm j.1 j.2) hξ₂
  have hJ (f : D × D → Ω → ℝ) (hfm : ∀ j, Measurable (f j)) (hf : ∀ ω, ∑ j, f j ω ^ 2 ≤ r ^ 2) :
      ∑ u, ∑ v, (∫ ω, f (u, v) ω ∂P) ^ 2 ≤ r ^ 2 :=
    (Fintype.sum_prod_type fun j => (∫ ω, f j ω ∂P) ^ 2).symm.trans_le
      (sum_sq_integral_le_of_forall_sum_sq_le hfm hf)
  have hI {g : α → ℝ} (hg : Measurable g) : Measurable fun ω => ∫ a, g a ∂(μ.tilted (e ω)) :=
    measurable_integral_tilted hEm hg
  have hG₂ (ω : Ω) :
      ∑ j : D × D, ((∫ a, ξ a j.1 ∂(μ.tilted (e ω))) * ∫ a, ξ a j.2 ∂(μ.tilted (e ω))) ^ 2 ≤
        r ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact sum_sum_sq_spin_mul_le (fun ω u => ∫ a, ξ a u ∂(μ.tilted (e ω))) hG ω ω
  have hI₂ (j : D × D) : Measurable fun ω =>
      (∫ a, ξ a j.1 ∂(μ.tilted (e ω))) * ∫ a, ξ a j.2 ∂(μ.tilted (e ω)) :=
    (hI (hξ j.1)).mul (hI (hξ j.2))
  simp only [hq, hρ]
  have h₁ := hJ _ hI₂ hG₂
  have h₂ := hJ _ (fun j => hI (hm j.1 j.2)) hH
  exact ⟨h₁, h₂⟩

omit [MeasurableSpace Ω] in
/-- The decoupled log-density has an integrable exponential and is jointly measurable. -/
theorem integrable_exp_skVectorFieldExponent {D : Type*} [Fintype D] (μ : Measure α)
    [IsProbabilityMeasure μ] (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (β : ℝ) (ρ q : D → D → ℝ) (y : D → ℝ) :
    Integrable (fun a => Real.exp (skVectorFieldExponent ξ β ρ q y a)) μ := by
  have hξb : ∀ a u, |ξ a u| ≤ Real.sqrt r := abs_spin_le ξ hbound
  have hξξ : ∀ a u v, |ξ a u * ξ a v| ≤ r := fun a u v =>
    abs_spin_mul_le ξ hbound a a u v
  have hm : Measurable fun a => skVectorFieldExponent ξ β ρ q y a :=
    (Finset.measurable_sum _ fun u _ => (hξ u).const_mul _).add
      (measurable_const.mul (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _
        fun v _ => ((hξ u).mul (hξ v)).mul measurable_const))
  refine (integrable_const (Real.exp (∑ u, |y u| * Real.sqrt r +
    β ^ 2 / 2 * ∑ u, ∑ v, r * |ρ u v - q u v|))).mono' hm.exp.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ?_
  simp only [skVectorFieldExponent_def]
  have h1 : ∑ u, y u * ξ a u ≤ ∑ u, |y u| * Real.sqrt r :=
    Finset.sum_le_sum fun u _ => (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hξb a u) (abs_nonneg _))
  have h2 : ∑ u, ∑ v, ξ a u * ξ a v * (ρ u v - q u v) ≤ ∑ u, ∑ v, r * |ρ u v - q u v| :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hξξ a u v) (abs_nonneg _))
  have : 0 ≤ β ^ 2 / 2 := by positivity
  nlinarith

/-- **The fixed point satisfies the Frobenius bounds** `‖q‖_F² ≤ d²`, `‖ρ‖_F² ≤ d²` of Eq. (1.382),
for the Gaussian field `Y` of the cavity path: these are the hypotheses `hq2`, `hρ2` of
Corollary 1.12.5 (`abs_deriv_skVectorCavityAverage_le`,
  `abs_deriv_skVectorCavityAverage_le_sqrt`). -/
theorem sum_sq_skVectorFixedPoint_field_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ) (q ρ : Fin d → Fin d → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin d → Ω → ℝ} (hYm : ∀ u, Measurable (Y u))
    (hρ : ∀ u v, ρ u v = ∫ ω, ∫ a, ξ a u * ξ a v ∂(μ.tilted
      (skVectorFieldExponent ξ β ρ q (fun w => Y w ω))) ∂P)
    (hq : ∀ u v, q u v = ∫ ω, (∫ a, ξ a u ∂(μ.tilted
      (skVectorFieldExponent ξ β ρ q (fun w => Y w ω)))) *
      (∫ a, ξ a v ∂(μ.tilted (skVectorFieldExponent ξ β ρ q (fun w => Y w ω)))) ∂P) :
    (∑ u, ∑ v, q u v ^ 2 ≤ (d : ℝ) ^ 2) ∧ (∑ u, ∑ v, ρ u v ^ 2 ≤ (d : ℝ) ^ 2) :=
  sum_sq_skVectorFixedPoint_le μ ξ hξ hbound q ρ
    (e := fun ω => skVectorFieldExponent ξ β ρ q (fun w => Y w ω))
    (fun ω => integrable_exp_skVectorFieldExponent μ ξ hξ hbound β ρ q _)
    (by
      simp only [skVectorFieldExponent_def]
      exact (Finset.measurable_sum _ fun u _ => ((hYm u).comp measurable_fst).mul
        ((hξ u).comp measurable_snd)).add
        (measurable_const.mul (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _
          fun v _ => (((hξ u).comp measurable_snd).mul ((hξ v).comp measurable_snd)).mul
            measurable_const)))
    hρ hq

end SpinGlasses
