/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianSmoothedPotential
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedConfinedContinuity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomConstraintPathDerivative
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Uniform confinement for random constraints with continuous parameters

Consider an energy with random linear constraints, whose coefficients and confinement depend
continuously on a parameter. The potentials are Lipschitz, nonpositive and have at most linear
growth. This file proves the hypotheses of the continuity theorems of
`LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedConfinedContinuity` for this energy. Hence
the mean free energy, and the disorder averages of Gibbs averages with one or two replicas, are
continuous in the parameter. Standard deviations may vanish.

## Main results

* `ProbabilityTheory.exists_confining_random_constraints`: measurability, uniform confinement, and
  continuity in the parameter.
-/

@[expose] public section

open MeasureTheory Function

namespace ProbabilityTheory

/-- **Uniform confinement and continuity for random constraints.** The constraint `k` is
`u k (Y t ω x k + δ t ξ)`, where `ξ` is averaged inside the partition function, and
`Y t ω x k = α t * ∑ i, g k i * X i x + β t * v k`. The field is `γ t * ∑ i, g₀ i * X i x`, and the
confinement is `κ t * q x` with `q x ≥ ‖x‖²` and `κ t ≥ κ₀ > 0`. The coefficients are continuous and
bounded on `s`. Then the energy is measurable, it is confined up to a random linear term, uniformly
in `t ∈ s`, and it is continuous in `t` for every disorder and state. -/
theorem exists_confining_random_constraints {T K ι E : Type*} [TopologicalSpace T] [Fintype K]
    [Fintype ι] [NormedAddCommGroup E] [MeasurableSpace E] {s : Set T} {κ₀ κ₁ D L B : ℝ}
    (hκ₀ : 0 < κ₀) (hB : 0 ≤ B) {X : ι → E → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i x, |X i x| ≤ ‖x‖) {q : E → ℝ} (hqm : Measurable q) (hq : ∀ x, ‖x‖ ^ 2 ≤ q x)
    (hqL : ∀ x, ‖x‖ ≤ 1 → q x ≤ L) {l : NNReal} {u : K → ℝ → ℝ} (hu : ∀ k, LipschitzWith l (u k))
    (hu0 : ∀ k y, u k y ≤ 0) (hD : 0 ≤ D) (huD : ∀ k y, -D * (1 + |y|) ≤ u k y)
    {α β δ γ κ : T → ℝ}
    (hα : ContinuousOn α s ∧ ∀ t ∈ s, |α t| ≤ B) (hβ : ContinuousOn β s ∧ ∀ t ∈ s, |β t| ≤ B)
    (hδ : ContinuousOn δ s ∧ ∀ t ∈ s, |δ t| ≤ B) (hγ : ContinuousOn γ s ∧ ∀ t ∈ s, |γ t| ≤ B)
    (hκ : ContinuousOn κ s ∧ ∀ t ∈ s, κ₀ ≤ κ t ∧ κ t ≤ κ₁)
    {Y : T → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → E → K → ℝ}
    (hY : ∀ t ω x k, Y t ω x k = α t * ∑ i, ω.1 k i * X i x + β t * ω.2.1 k)
    {e : T → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → E → ℝ}
    (he : ∀ t ω x, e t ω x = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y t ω x k + δ t * ξ))
      ∂gaussianReal 0 1)) + γ t * ∑ i, ω.2.2 i * X i x - κ t * q x) :
    ∃ (C : ℝ) (S : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → ℝ), 0 ≤ C ∧ (∀ ω, 1 ≤ S ω) ∧
      (∀ n : ℕ, Integrable (fun ω => S ω ^ n) (Measure.prod
        (Measure.pi fun _ : K => Measure.pi fun _ : ι => gaussianReal 0 1)
        (Measure.prod (Measure.pi fun _ : K => gaussianReal 0 1)
          (Measure.pi fun _ : ι => gaussianReal 0 1)))) ∧
      (∀ t, Measurable (uncurry (e t))) ∧
      (∀ t ∈ s, ∀ ω x, e t ω x ≤ C * S ω * ‖x‖ - κ₀ * ‖x‖ ^ 2) ∧
      (∀ t ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e t ω x) ∧
      ∀ ω x, ContinuousOn (fun t => e t ω x) s := by
  obtain ⟨S, hS1, hSm, H⟩ := exists_constraint_energy_bounds K ι E
  have hW (k) (z d : ℝ) := (neg_mul_le_log_integral_exp_comp_shift (α := 1) (z := 0) (δ := d)
    (hu k) (huD k) zero_le_one le_rfl hD rfl).1 z
  simp only [one_mul, add_zero, abs_zero] at hW
  have hW0 (k) (y d : ℝ) : Real.log (∫ ξ, Real.exp (u k (y + d * ξ)) ∂gaussianReal 0 1) ≤ 0 :=
    log_integral_exp_nonpos (ae_of_all _ fun ξ => hu0 k _)
  have hem (t) : Measurable (uncurry (e t)) := by
    have h1 (k) : Measurable fun y => Real.log (∫ ξ, Real.exp (u k (y + δ t * ξ))
        ∂gaussianReal 0 1) :=
      ((continuous_smoothedPotential (hu k)).1.comp (by fun_prop :
        Continuous fun y : ℝ => (y, δ t))).measurable
    have h2 (k) : Measurable fun p : ((K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) × E =>
        Real.log (∫ ξ, Real.exp (u k (α t * ∑ i, p.1.1 k i * X i p.2 + β t * p.1.2.1 k + δ t * ξ))
          ∂gaussianReal 0 1) := (h1 k).comp (by fun_prop)
    simp only [uncurry_def, he, hY]
    exact ((Finset.measurable_fun_sum _ fun k _ => h2 k).add (by fun_prop)).sub (by fun_prop)
  have hb (t) (ht : t ∈ s) (ω) (x) := H (κ := κ₀) (D := D * (1 + B)) (L := κ₁ * |L|)
    (B := B) (q := fun x => κ t * q x) hX
    (fun x => mul_le_mul (hκ.2 t ht).1 (hq x) (sq_nonneg _) (hκ₀.le.trans (hκ.2 t ht).1))
    (fun x hx => mul_le_mul (hκ.2 t ht).2 ((hqL x hx).trans (le_abs_self L))
      ((sq_nonneg _).trans (hq x)) (hκ₀.le.trans ((hκ.2 t ht).1.trans (hκ.2 t ht).2)))
    (W := fun k y => Real.log (∫ ξ, Real.exp (u k (y + δ t * ξ)) ∂gaussianReal 0 1))
    (fun k y => hW0 k y (δ t)) (fun k y => (mul_le_mul_of_nonneg_right (neg_le_neg
      (mul_le_mul_of_nonneg_left (add_le_add_right (hδ.2 t ht) 1) hD)) (by positivity)).trans
        (hW k y (δ t))) (hα.2 t ht) (hβ.2 t ht) (hγ.2 t ht) rfl ω x
  simp only [← hY, ← he] at hb
  refine ⟨_, S, ?_, hS1, hSm, hem, fun t ht ω x => (hb t ht ω x).1,
    fun t ht ω x => (hb t ht ω x).2, fun ω x => ?_⟩
  · positivity
  · simp only [he, hY]
    exact ((continuousOn_finsetSum _ fun k _ =>
      (continuous_smoothedPotential (hu k)).1.comp_continuousOn
        (((hα.1.mul continuousOn_const).add (hβ.1.mul continuousOn_const)).prodMk hδ.1)).add
      (hγ.1.mul continuousOn_const)).sub (hκ.1.mul continuousOn_const)

end ProbabilityTheory
