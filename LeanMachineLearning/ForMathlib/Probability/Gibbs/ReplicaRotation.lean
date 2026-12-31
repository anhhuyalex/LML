/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Derivative of a replica Gibbs average along a rotation path

For an energy `E₀(a) + u(cos r · X(a) + sin r · Y(a))` the path parameter `r` rotates the pair
`(X, Y)`. This is the shape of the interpolation in Talagrand's cavity in `M` (Section 2.3), where
`X` is the removed constraint's field and `Y = √q z + √(1-q) ξ`.

* `hasDerivAt_integral_pi_tilted_rotation`: the derivative at `t` of the `R`-replica average of a
  bounded measurable observable is the covariance of the observable with `∑ᵢ E'(σᵢ)`, where
  `E' = u'(cos t X + sin t Y) (-sin t X + cos t Y)` is the pathwise derivative of the energy.

Only the exponential bound `E₀ + u ≤ B` and integrability of `|X| + |Y|` are used: the unbounded
Gaussian factor `-sin t X + cos t Y` is dominated by `|X| + |Y|`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MeasureTheory

/-- A differentiable function with bounded derivative along the path `cos r x + sin r y`: its
derivative, and a bound of it which does not depend on `r`. -/
private theorem hasDerivAt_comp_rotation_and_abs_le {g : ℝ → ℝ} (hg : Differentiable ℝ g) {D : ℝ}
    (hD : ∀ x, |deriv g x| ≤ D) (x y r : ℝ) :
    HasDerivAt (fun q => g (Real.cos q * x + Real.sin q * y))
        (deriv g (Real.cos r * x + Real.sin r * y) * (-Real.sin r * x + Real.cos r * y)) r ∧
      |deriv g (Real.cos r * x + Real.sin r * y) * (-Real.sin r * x + Real.cos r * y)| ≤
        D * (|x| + |y|) :=
  ⟨(hg _).hasDerivAt.comp r (by simpa using Real.hasDerivAt_cos_mul_add_sin_mul x y 0 r),
    abs_mul_le_mul_of_abs_le (hD _) (TauCeti.abs_neg_sin_mul_add_cos_mul_le r _ _)⟩

/-- **Derivative of a replica average along a rotation path.** -/
theorem hasDerivAt_integral_pi_tilted_rotation {α R : Type*} [MeasurableSpace α] [Fintype R]
    {ρ : Measure α} [IsFiniteMeasure ρ] [NeZero ρ] {E₀ X Y : α → ℝ} (hE₀ : Measurable E₀)
    (hX : Measurable X) (hY : Measurable Y) {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B₀ B₁ D : ℝ}
    (hE₀b : ∀ a, E₀ a ≤ B₀) (hub : ∀ x, u x ≤ B₁) (hD : ∀ x, |deriv u x| ≤ D)
    (hint : Integrable (fun a => |X a| + |Y a|) ρ) {f : (R → α) → ℝ} (hf : Measurable f)
    {C : ℝ} (hfb : ∀ σ, |f σ| ≤ C) (t : ℝ) :
    HasDerivAt (fun r => ∫ σ, f σ ∂(Measure.pi fun _ : R =>
        ρ.tilted fun a => E₀ a + u (Real.cos r * X a + Real.sin r * Y a)))
      ((∫ σ, f σ * ∑ i, (deriv u (Real.cos t * X (σ i) + Real.sin t * Y (σ i)) *
          (-Real.sin t * X (σ i) + Real.cos t * Y (σ i)))
          ∂(Measure.pi fun _ : R => ρ.tilted fun a =>
            E₀ a + u (Real.cos t * X a + Real.sin t * Y a))) -
        (∫ σ, f σ ∂(Measure.pi fun _ : R => ρ.tilted fun a =>
            E₀ a + u (Real.cos t * X a + Real.sin t * Y a))) *
          ∫ σ, ∑ i, (deriv u (Real.cos t * X (σ i) + Real.sin t * Y (σ i)) *
            (-Real.sin t * X (σ i) + Real.cos t * Y (σ i)))
            ∂(Measure.pi fun _ : R => ρ.tilted fun a =>
              E₀ a + u (Real.cos t * X a + Real.sin t * Y a))) t := by
  have hum : Measurable u := hu.continuous.measurable
  have hdu : Measurable (deriv u) := measurable_deriv u
  have h := hasDerivAt_integral_pi_tilted_moving (R := R) (μ := ρ)
    (E := fun r a => E₀ a + u (Real.cos r * X a + Real.sin r * Y a))
    (E' := fun r a => deriv u (Real.cos r * X a + Real.sin r * Y a) *
      (-Real.sin r * X a + Real.cos r * Y a))
    (t := t) (s := Set.univ) Filter.univ_mem
    (fun r _ => by fun_prop)
    (B := B₀ + B₁) (fun r _ a => add_le_add (hE₀b a) (hub _))
    (b := fun a => D * (|X a| + |Y a|)) (hint.const_mul D)
    (fun r _ a => (hasDerivAt_comp_rotation_and_abs_le hu hD (X a) (Y a) r).2)
    (fun a r _ => (hasDerivAt_comp_rotation_and_abs_le hu hD (X a) (Y a) r).1.const_add (E₀ a))
    (Ψ := fun _ => f) (Ψ' := fun _ _ => 0) (fun r _ => hf)
    (C := C) (C' := 0) (fun r _ σ => hfb σ) (fun r _ σ => by simp)
    (fun σ r _ => hasDerivAt_const r (f σ))
  simpa using h

/-- **Derivative along a rotation path of an average with a moving two-replica factor.** The
observable is `f σ · u'(S_r(σ_i)) u'(S_r(σ_j))` with `S_r = cos r X + sin r Y`, which moves with the
path parameter; its derivative contains the unbounded Gaussian factor `-sin r X + cos r Y` and is
dominated by `C D D₂ (w(σ_i) + w(σ_j))`, `w = |X| + |Y|`. This is the setting of the cavity
`B_v = u'(S_v^1) u'(S_v^2)`. -/
theorem hasDerivAt_integral_pi_tilted_rotation_deriv_mul {α R : Type*} [MeasurableSpace α]
    [Fintype R] {ρ : Measure α} [IsFiniteMeasure ρ] [NeZero ρ] {E₀ X Y : α → ℝ}
    (hE₀ : Measurable E₀) (hX : Measurable X) (hY : Measurable Y) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u)) {B₀ B₁ D D₂ : ℝ}
    (hE₀b : ∀ a, E₀ a ≤ B₀) (hub : ∀ x, u x ≤ B₁) (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (hint : Integrable (fun a => |X a| + |Y a|) ρ) {f : (R → α) → ℝ} (hf : Measurable f)
    {C : ℝ} (hfb : ∀ σ, |f σ| ≤ C) (i j : R) (t : ℝ) :
    HasDerivAt (fun r => ∫ σ, f σ * (deriv u (Real.cos r * X (σ i) + Real.sin r * Y (σ i)) *
        deriv u (Real.cos r * X (σ j) + Real.sin r * Y (σ j))) ∂(Measure.pi fun _ : R =>
        ρ.tilted fun a => E₀ a + u (Real.cos r * X a + Real.sin r * Y a)))
      ((∫ σ, f σ * (deriv (deriv u) (Real.cos t * X (σ i) + Real.sin t * Y (σ i)) *
          (-Real.sin t * X (σ i) + Real.cos t * Y (σ i)) *
          deriv u (Real.cos t * X (σ j) + Real.sin t * Y (σ j)) +
        deriv u (Real.cos t * X (σ i) + Real.sin t * Y (σ i)) *
          (deriv (deriv u) (Real.cos t * X (σ j) + Real.sin t * Y (σ j)) *
            (-Real.sin t * X (σ j) + Real.cos t * Y (σ j))))
          ∂(Measure.pi fun _ : R => ρ.tilted fun a =>
            E₀ a + u (Real.cos t * X a + Real.sin t * Y a))) +
      ((∫ σ, f σ * (deriv u (Real.cos t * X (σ i) + Real.sin t * Y (σ i)) *
          deriv u (Real.cos t * X (σ j) + Real.sin t * Y (σ j))) *
          ∑ k, (deriv u (Real.cos t * X (σ k) + Real.sin t * Y (σ k)) *
            (-Real.sin t * X (σ k) + Real.cos t * Y (σ k)))
          ∂(Measure.pi fun _ : R => ρ.tilted fun a =>
            E₀ a + u (Real.cos t * X a + Real.sin t * Y a))) -
        (∫ σ, f σ * (deriv u (Real.cos t * X (σ i) + Real.sin t * Y (σ i)) *
          deriv u (Real.cos t * X (σ j) + Real.sin t * Y (σ j)))
          ∂(Measure.pi fun _ : R => ρ.tilted fun a =>
            E₀ a + u (Real.cos t * X a + Real.sin t * Y a))) *
          ∫ σ, ∑ k, (deriv u (Real.cos t * X (σ k) + Real.sin t * Y (σ k)) *
            (-Real.sin t * X (σ k) + Real.cos t * Y (σ k)))
            ∂(Measure.pi fun _ : R => ρ.tilted fun a =>
              E₀ a + u (Real.cos t * X a + Real.sin t * Y a)))) t := by
  have hum : Measurable u := hu.continuous.measurable
  have hdu : Measurable (deriv u) := measurable_deriv u
  have hU (a : α) (r : ℝ) := hasDerivAt_comp_rotation_and_abs_le hu hD (X a) (Y a) r
  have hG (a : α) (r : ℝ) := hasDerivAt_comp_rotation_and_abs_le hu₂ hD₂ (X a) (Y a) r
  have hwI : Integrable (fun σ : R → α =>
      (|X (σ i)| + |Y (σ i)|) + (|X (σ j)| + |Y (σ j)|)) (Measure.pi fun _ : R => ρ) :=
    (integrable_comp_eval (μ := fun _ : R => ρ) (i := i) hint).add
      (integrable_comp_eval (μ := fun _ : R => ρ) (i := j) hint)
  have h := hasDerivAt_integral_pi_tilted_moving_of_integrable (R := R) (μ := ρ)
    (E := fun r a => E₀ a + u (Real.cos r * X a + Real.sin r * Y a))
    (E' := fun r a => deriv u (Real.cos r * X a + Real.sin r * Y a) *
      (-Real.sin r * X a + Real.cos r * Y a))
    (t := t) (s := Set.univ) Filter.univ_mem (fun r _ => by fun_prop)
    (B := B₀ + B₁)
    (fun r _ a => add_le_add (hE₀b a) (hub _)) (b := fun a => D * (|X a| + |Y a|))
    (hint.const_mul D) (fun r _ a => (hU a r).2) (fun a r _ => (hU a r).1.const_add (E₀ a))
    (Ψ := fun r σ => f σ * (deriv u (Real.cos r * X (σ i) + Real.sin r * Y (σ i)) *
      deriv u (Real.cos r * X (σ j) + Real.sin r * Y (σ j))))
    (Ψ' := fun r σ => f σ * (deriv (deriv u) (Real.cos r * X (σ i) + Real.sin r * Y (σ i)) *
        (-Real.sin r * X (σ i) + Real.cos r * Y (σ i)) *
        deriv u (Real.cos r * X (σ j) + Real.sin r * Y (σ j)) +
      deriv u (Real.cos r * X (σ i) + Real.sin r * Y (σ i)) *
        (deriv (deriv u) (Real.cos r * X (σ j) + Real.sin r * Y (σ j)) *
          (-Real.sin r * X (σ j) + Real.cos r * Y (σ j)))))
    (fun r _ => by fun_prop) (C := C * (D * D))
    (fun r _ σ => abs_mul_le_mul_of_abs_le (hfb σ) (abs_mul_le_mul_of_abs_le (hD _) (hD _)))
    (b₂ := fun σ => C * (D * D₂) * ((|X (σ i)| + |Y (σ i)|) + (|X (σ j)| + |Y (σ j)|)))
    (hwI.const_mul _)
    (fun r _ σ => (abs_mul_le_mul_of_abs_le (hfb σ) ((abs_add_le _ _).trans (add_le_add
      (abs_mul_le_mul_of_abs_le (hG (σ i) r).2 (hD _))
      (abs_mul_le_mul_of_abs_le (hD _) (hG (σ j) r).2)))).trans_eq (by ring))
    (fun σ r _ => ((hG (σ i) r).1.mul (hG (σ j) r).1).const_mul (f σ))
  simpa using h

end MeasureTheory
