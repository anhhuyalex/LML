/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinCoord

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Gaussian integration by parts in one random row

Let `G` be a quadratically confined measure on `EuclideanSpace ℝ ι`, let `g` have independent
standard Gaussian entries, and let `S x = s ∑ i, g i x i`. Change the density of `G` by
`exp (u (S x))`. The field `S (σ i₀)` of one replica, multiplied by functions of the fields of the
replicas, is replaced by overlaps `s² ⟪σ i₀, σ j⟫` and derivatives of these functions.

## Main result

* `MeasureTheory.integral_integral_pi_tilted_row_field_mul_eq`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace MeasureTheory

universe v

/-- **Gaussian integration by parts in one row.** For `S g x = s ∑ i, g i x i` and the measures
`ν g ∝ exp (E₀ x + u (S g x)) dx`, the average of `S g (σ i₀) ∏ r, ψ r (S g (σ r))` is the sum over
the replicas `j` of the averages of `s² ⟪σ i₀, σ j⟫` times the product with `ψ j` replaced by
`ψ j' + ψ j u'`, minus the number of replicas times the average of
`s² ⟪σ i₀, τ⟫ u' (S g τ) ∏ r, ψ r (S g (σ r))` with one additional replica `τ`. -/
theorem integral_integral_pi_tilted_row_field_mul_eq {ι : Type*} {R : Type v} [Fintype ι]
    [Fintype R] [DecidableEq R] {κ B₀ : ℝ} (hκ : 0 < κ) {E₀ : EuclideanSpace ℝ ι → ℝ}
    (hE₀m : Measurable E₀) (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (s : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) {ψ : R → ℝ → ℝ}
    (hψ : ∀ r, Differentiable ℝ (ψ r)) {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁) (i₀ : R) {ν : (ι → ℝ) → Measure (EuclideanSpace ℝ ι)}
    (hν : ∀ g, ν g = volume.tilted fun x => E₀ x + u (s * ∑ i, g i * x i)) :
    ∫ g, ∫ σ, (s * ∑ i, g i * σ i₀ i) * ∏ r, ψ r (s * ∑ i, g i * σ r i)
        ∂(Measure.pi fun _ : R => ν g) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      (∑ j, ∫ g, ∫ σ : R → EuclideanSpace ℝ ι, s ^ 2 * ⟪σ i₀, σ j⟫ *
          ((deriv (ψ j) (s * ∑ i, g i * σ j i) + ψ j (s * ∑ i, g i * σ j i) *
            deriv u (s * ∑ i, g i * σ j i)) *
              ∏ r ∈ Finset.univ.erase j, ψ r (s * ∑ i, g i * σ r i))
          ∂(Measure.pi fun _ : R => ν g) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) -
        Fintype.card R * ∫ g, ∫ σ : Option R → EuclideanSpace ℝ ι, s ^ 2 * ⟪σ (some i₀), σ none⟫ *
          ((∏ r, ψ r (s * ∑ i, g i * σ (some r) i)) * deriv u (s * ∑ i, g i * σ none i))
          ∂(Measure.pi fun _ : Option R => ν g) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  obtain rfl : ν = fun g => volume.tilted fun x => E₀ x + u (s * ∑ i, g i * x i) := funext hν
  have hS (g : ι → ℝ) (x : EuclideanSpace ℝ ι) (ξ : ℝ) :
      (fun i => s * x i) ⬝ᵥ g + 0 * ξ = s * ∑ i, g i * x i := by
    rw [zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdot (x y : EuclideanSpace ℝ ι) :
      (fun i => s * x i) ⬝ᵥ (fun i => s * y i) = s ^ 2 * ⟪x, y⟫ := by
    rw [real_inner_comm, PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  have hbound (i : ι) (x : EuclideanSpace ℝ ι) : |s * x i| ≤ |s| * (1 + ‖x‖) ^ 1 := by
    rw [abs_mul, pow_one]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le x i).trans (by linarith only))
      (abs_nonneg s)
  have hSm (g : ι → ℝ) : Measurable fun x : EuclideanSpace ℝ ι => s * ∑ i, g i * x i := by
    fun_prop
  have hi (g : ι → ℝ) : Integrable fun x => Real.exp (E₀ x + u (s * ∑ i, g i * x i)) := by
    refine integrable_exp_of_confining (μ := volume) hκ (A := 0) (B := B₀)
      (hE₀m.add (hu.continuous.measurable.comp (hSm g))).aestronglyMeasurable fun x => ?_
    linarith only [hE₀_conf x, hu0 (s * ∑ i, g i * x i)]
  have h := stein_pi_tilted_prod_gaussianReal (μ := (volume : Measure (EuclideanSpace ℝ ι))) hκ
    hE₀m hE₀_conf (fun x i => s * x i) (fun x i => s * x i) (fun i => by fun_prop)
    (fun i => by fun_prop) hbound hbound 0 0 hu hu0 hD₁ ψ hψ hM₀ hM₁ (f := fun _ => 1)
    measurable_const (C_f := 1) (m_f := 0) (fun a => by simp) i₀
  simp only [hS, hdot, mul_zero, ite_self, add_zero, one_mul] at h
  have hψm (r : R) := (hψ r).continuous.measurable
  have hu'm := measurable_deriv u
  have hr {J : Type v} (g : ι → ℝ) (a : J) : Measurable fun σ : J → EuclideanSpace ℝ ι =>
      s * ∑ i, g i * σ a i := (hSm g).comp (measurable_pi_apply a)
  have e₁ (g : ι → ℝ) := integral_pi_tilted_prod_comp_fst (ν := gaussianReal 0 1) (R := R) (hi g)
    (f := fun σ => (s * ∑ i, g i * σ i₀ i) * ∏ r, ψ r (s * ∑ i, g i * σ r i))
    ((hr g i₀).mul (Finset.measurable_prod _ fun r _ => (hψm r).comp (hr g r)))
  have e₂ (j : R) (g : ι → ℝ) := integral_pi_tilted_prod_comp_fst (ν := gaussianReal 0 1)
    (R := R) (hi g) (f := fun σ => s ^ 2 * ⟪σ i₀, σ j⟫ *
      ((deriv (ψ j) (s * ∑ i, g i * σ j i) + ψ j (s * ∑ i, g i * σ j i) *
        deriv u (s * ∑ i, g i * σ j i)) * ∏ r ∈ Finset.univ.erase j, ψ r (s * ∑ i, g i * σ r i)))
    ((by fun_prop : Measurable fun σ : R → EuclideanSpace ℝ ι => s ^ 2 * ⟪σ i₀, σ j⟫).mul
      ((((measurable_deriv (ψ j)).comp (hr g j)).add (((hψm j).comp (hr g j)).mul
        (hu'm.comp (hr g j)))).mul (Finset.measurable_prod _ fun r _ => (hψm r).comp (hr g r))))
  have e₃ (g : ι → ℝ) := integral_pi_tilted_prod_comp_fst (ν := gaussianReal 0 1)
    (R := Option R) (hi g) (f := fun σ => s ^ 2 * ⟪σ (some i₀), σ none⟫ *
      ((∏ r, ψ r (s * ∑ i, g i * σ (some r) i)) * deriv u (s * ∑ i, g i * σ none i)))
    ((by fun_prop : Measurable fun σ : Option R → EuclideanSpace ℝ ι =>
      s ^ 2 * ⟪σ (some i₀), σ none⟫).mul ((Finset.measurable_prod _ fun r _ =>
        (hψm r).comp (hr g (some r))).mul (hu'm.comp (hr g none))))
  simp only [mul_assoc (s ^ 2 * _)] at h
  refine (integral_congr_ae (ae_of_all _ e₁)).symm.trans (h.trans ?_)
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ (e₂ j)))
    (congrArg _ (integral_congr_ae (ae_of_all _ e₃)))

end MeasureTheory
