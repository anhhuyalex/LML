/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.DerivativeFluctuation
public import LeanMachineLearning.ForMathlib.Probability.Moments.CGFConvex
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Derivative fluctuations of a random cumulant-generating function

Talagrand, *Spin Glasses*, Section 4.5, (4.130)–(4.131). For a random family of probability
measures `ν ω` and a bounded observable `X`, the pressure `φ ω λ = w * log ∫ exp (λ X) d(ν ω)` is
convex and differentiable on all of `ℝ`, with derivative the tilted mean of `w X`. Its average over
`ω` is differentiable with derivative the average of these tilted means (dominated
differentiation, using the uniform bound `|X| ≤ C`). So all the hypotheses of Lemma 4.5.2
(`DerivativeFluctuationData`) except the two curvature bounds come for free.

* `ProbabilityTheory.hasDerivAt_mul_cgf`: the derivative of `w * cgf X ν`.
* `ProbabilityTheory.DerivativeFluctuationData.of_cgf`: the hypotheses of Lemma 4.5.2 for the
  random pressure, given the curvature bounds (4.132)–(4.133) as increments of the tilted means.
-/

@[expose] public section

open Set MeasureTheory

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}

/-- The derivative of `w * cgf X ν` for a bounded `X` on a finite measure: `w` times the tilted
mean of `X`. -/
theorem hasDerivAt_mul_cgf {ν : Measure α} [IsFiniteMeasure ν] {X : α → ℝ} (hX : AEMeasurable X ν)
    {C : ℝ} (hC : ∀ a, |X a| ≤ C) (w t : ℝ) :
    HasDerivAt (fun s => w * cgf X ν s) (w * ∫ a, X a ∂(ν.tilted fun a => t * X a)) t :=
  (hasDerivAt_log_integral_exp_mul_of_ae_abs_le hX (ae_of_all _ hC) t).const_mul w

/-- **The hypotheses of Lemma 4.5.2 for a random pressure.** Let `ν ω` be probability measures,
`X` a measurable observable with `|X| ≤ C`, `w ≥ 0` and `λ₀ > 0`. The random pressure
`φ ω λ = w * cgf X (ν ω) λ` and its average `φb` satisfy `DerivativeFluctuationData` with
`C₀ = w C`, the mean derivative being the average of the tilted means, provided the tilted means
increase by at most `C₁ (y - x)` on average and on the event `G`. -/
theorem DerivativeFluctuationData.of_cgf [IsProbabilityMeasure P] {ν : Ω → Measure α}
    [∀ ω, IsProbabilityMeasure (ν ω)] {X : α → ℝ} (hX : Measurable X) {C w lam₀ C₁ : ℝ}
    (hw : 0 ≤ w) (hlam : 0 < lam₀) (hC : ∀ a, |X a| ≤ C)
    (hmeas : ∀ t, AEStronglyMeasurable (fun ω => cgf X (ν ω) t) P)
    (hmeas' : ∀ t, AEStronglyMeasurable (fun ω => ∫ a, X a ∂((ν ω).tilted fun a => t * X a)) P)
    {G : Set Ω} (hG : MeasurableSet G)
    (hmean : ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y →
      ∫ ω, w * ∫ a, X a ∂((ν ω).tilted fun a => y * X a) ∂P -
        ∫ ω, w * ∫ a, X a ∂((ν ω).tilted fun a => x * X a) ∂P ≤ C₁ * (y - x))
    (hon : ∀ ω ∈ G, ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y →
      w * ∫ a, X a ∂((ν ω).tilted fun a => y * X a) -
        w * ∫ a, X a ∂((ν ω).tilted fun a => x * X a) ≤ C₁ * (y - x)) :
    DerivativeFluctuationData P (fun ω t => w * cgf X (ν ω) t)
      (fun t => ∫ ω, w * cgf X (ν ω) t ∂P)
      (fun t => ∫ ω, w * ∫ a, X a ∂((ν ω).tilted fun a => t * X a) ∂P) lam₀ (w * C) C₁ G := by
  have hd : ∀ ω t, HasDerivAt (fun s => w * cgf X (ν ω) s)
      (w * ∫ a, X a ∂((ν ω).tilted fun a => t * X a)) t := fun ω t =>
    hasDerivAt_mul_cgf hX.aemeasurable hC w t
  have hdw : ∀ ω, ∀ x ∈ Icc 0 lam₀, derivWithin (fun s => w * cgf X (ν ω) s) (Icc 0 lam₀) x =
      w * ∫ a, X a ∂((ν ω).tilted fun a => x * X a) := fun ω x hx =>
    (hd ω x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam x hx)
  have htX : ∀ t a, |t * X a| ≤ |t| * C := fun t a => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg t)
  have hbd : ∀ ω t, |w * ∫ a, X a ∂((ν ω).tilted fun a => t * X a)| ≤ w * C := fun ω t => by
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (abs_integral_tilted_le (integrable_exp_of_ae_le
      (hX.aemeasurable.const_mul t) (ae_of_all _ fun a => (le_abs_self _).trans (htX t a))) hC) hw
  have hint : ∀ t, Integrable (fun ω => w * cgf X (ν ω) t) P := fun t =>
    Integrable.of_bound ((hmeas t).const_mul w) (|w| * (|t| * C)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_log_integral_exp_le_of_ae_abs_le
        (hX.aemeasurable.const_mul t) (ae_of_all _ (htX t))) (abs_nonneg w))
  have hdb : ∀ t, HasDerivAt (fun s => ∫ ω, w * cgf X (ν ω) s ∂P)
      (∫ ω, w * ∫ a, X a ∂((ν ω).tilted fun a => t * X a) ∂P) t := fun t =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun _ => w * C)
      Filter.univ_mem (Filter.Eventually.of_forall fun s => (hmeas s).const_mul w) (hint t)
      ((hmeas' t).const_mul w)
      (ae_of_all _ fun ω x _ => by simpa only [Real.norm_eq_abs] using hbd ω x)
      (integrable_const _) (ae_of_all _ fun ω x _ => hd ω x)).2
  exact
    { convex := fun ω => by
        have := ((convexOn_cgf (μ := ν ω) hX.aemeasurable).subset
          (by rw [integrableExpSet_eq_univ_of_ae_abs_le hX.aemeasurable (ae_of_all _ hC)]
              exact subset_univ _) (convex_Icc 0 lam₀)).smul hw
        simpa only [smul_eq_mul] using this
      differentiable := fun ω x _ => (hd ω x).differentiableAt.differentiableWithinAt
      measurable_deriv := fun x hx => ((hmeas' x).const_mul w).congr
        (ae_of_all _ fun ω => (hdw ω x hx).symm)
      abs_deriv_le := fun ω x hx => by rw [hdw ω x hx]; exact hbd ω x
      hasDerivWithinAt := fun x _ => (hdb x).hasDerivWithinAt
      deriv_eq_integral := fun x hx => integral_congr_ae (ae_of_all _ fun ω => (hdw ω x hx).symm)
      sub_le_mean := hmean
      measurableSet := hG
      sub_le_on := fun ω hω x hx y hy hxy => by
        rw [hdw ω y hy, hdw ω x hx]; exact hon ω hω x hx y hy hxy }

end ProbabilityTheory
