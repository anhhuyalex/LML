/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Integrating the auxiliary Gaussian spins of the perceptron smart path

Talagrand, Section 2.2, Exercise 2.2.1 and (2.20). The full system has `N + 1` spins;
the spin coordinates are the first `N` spins and the last spin separately. The auxiliary
Gaussian coordinates are part of the configuration, independently for each replica, while
the disorder `ω = ((g, a), y)` is held fixed.

Integrating the auxiliary coordinates replaces each potential by its log exponential integral.
Only measurability and an upper bound on the potential are needed; the three-derivative
assumptions of the chapter are unnecessary for this identity. It also allows no constraints,
one full spin and an empty replica type. The model objects are those of `SmartPathModel`; no
effective-potential definition is added.

* `integral_pi_perceptron_smart_path_auxiliary`: the perceptron energy `∑_k u(S_k)`, with one log
  exponential integral per constraint.
* `integral_pi_smartPathFieldEnergy_auxiliary`: a general field energy `V(S_{·,t})`
  (`smartPathFieldEnergy`, used also by the V-statistics model of Chapter 5), with one log
  exponential integral over all auxiliary coordinates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace SpinGlasses

/-- **Exercise 2.2.1.** A spin-only replica observable has the same average after integrating
out the auxiliary Gaussian spins. The direct logarithmic expression is the book's `u_t`; the field
`smartPathFieldNoAux t ω (σ, 0) k` is the field of (2.14), which does not depend on the auxiliary
coordinates. The identity holds for every real coefficient parameter `t`; the smart path uses
`0 ≤ t ≤ 1`. The effective energy is written with its last-field term first, by commutativity of
addition. -/
theorem integral_pi_perceptron_smart_path_auxiliary {N M : ℕ} {R : Type*} [Fintype R]
    {u : ℝ → ℝ} (hu : Measurable u) {D : ℝ} (hD : ∀ x, u x ≤ D)
    (ω : SmartPathDisorder N M) (t : ℝ) (F : (R → PerceptronSpin N) → ℝ) :
    ∫ x : R → SmartPathState N M, F (fun r => (x r).1)
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)) =
      ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted
        (fun σ : PerceptronSpin N => ((σ.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 +
          ∑ k, Real.log (∫ z, Real.exp (u (smartPathFieldNoAux t ω (σ, 0) k +
            Real.sqrt ((1 - t) / (N + 1)) * z)) ∂gaussianReal 0 1))) := by
  exact integral_pi_tilted_count_prod_sum (fun _ : Fin M => gaussianReal 0 1)
    (fun σ : PerceptronSpin N => ((σ.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2)
    (fun σ k z => u (smartPathFieldNoAux t ω (σ, 0) k + Real.sqrt ((1 - t) / (N + 1)) * z))
    (fun σ k => hu.comp (by fun_prop)) (fun _ => D) (fun _ _ z => hD _) F

/-- **Exercise 2.2.1 for a general field energy** (also Talagrand (5.13) with the auxiliary
Gaussians integrated out). For the smart-path energy `ε √(1 - t) y + V(S_{·,t})` of a measurable `V`
bounded above, a spin-only replica observable has the same average as for the counting measure
tilted by `ε √(1 - t) y + log ∫ exp V(S⁰_· + √((1 - t)/(N + 1)) z) dγ^{⊗M}(z)`, where `S⁰` is the
field without auxiliary spins. No product structure of `V` is needed. -/
theorem integral_pi_smartPathFieldEnergy_auxiliary {N M : ℕ} {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {D : ℝ} (hD : ∀ S, V S ≤ D)
    (ω : SmartPathDisorder N M) (t : ℝ) (F : (R → PerceptronSpin N) → ℝ) :
    ∫ x : R → SmartPathState N M, F (fun r => (x r).1)
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) =
      ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted
        (fun σ : PerceptronSpin N => ((σ.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 +
          Real.log (∫ z, Real.exp (V fun k => smartPathFieldNoAux t ω (σ, 0) k +
            Real.sqrt ((1 - t) / (N + 1)) * z k)
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)))) := by
  have hE : smartPathFieldEnergy V t ω = fun p : SmartPathState N M =>
      ((p.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 + V fun k =>
        smartPathFieldNoAux t ω (p.1, 0) k + Real.sqrt ((1 - t) / (N + 1)) * p.2 k := by
    funext p
    rfl
  rw [hE, smartPathBase_eq]
  set D₀ : PerceptronSpin N → ℝ := fun σ => ((σ.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 with hD₀
  have hD₀M : ∀ σ, D₀ σ ≤ ∑ τ, |D₀ τ| := fun σ => (le_abs_self _).trans
    (Finset.single_le_sum (fun τ _ => abs_nonneg (D₀ τ)) (Finset.mem_univ σ))
  exact integral_pi_tilted_prod_add (A := PerceptronSpin N) Measure.count
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (D := D₀)
    (W := fun σ z => V fun k => smartPathFieldNoAux t ω (σ, 0) k +
      Real.sqrt ((1 - t) / (N + 1)) * z k)
    (measurable_of_countable _) hD₀M
    (measurable_from_prod_countable_right fun σ => hV.comp (by fun_prop)) (fun _ _ => hD _)
    (measurable_of_countable F).aestronglyMeasurable

end SpinGlasses
