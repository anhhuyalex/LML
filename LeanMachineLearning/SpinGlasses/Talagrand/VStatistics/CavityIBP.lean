/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityFieldIBP
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityPath
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityGaussianCoordinates

/-!
# Lemma 5.3.2: the derivative of the second cavity interpolation for observables of the spins

Talagrand, Section 5.3, Lemma 5.3.2 (the identity behind (5.35)). The derivative of
`s ↦ 𝔼 ν_{t,s}(f)`, for a function `f` of the spins `σ¹, …, σⁿ` only, is the special case of the
derivative for observables of the interpolated fields
(`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_field_eq`, `CavityFieldIBP`) with
vanishing field partials (`replicaFieldObservable_of_spin`). In that case the cross-replica terms
`MeasureTheory.fieldCrossTerm` with kernel `sin s cos s (q − R^t)` and speeds `∂_kV(S̃)`, summed
over `k ∈ J`, are `2 sin s cos s` times one replica pair average, of the kernel
`(q − R^t) ∑_{k∈J} ∂_kV(S̃) ⊗ ∂_kV(S̃)`
(`MeasureTheory.sum_integral_fieldCrossTerm_zero_partials_eq`). A function of the spins on the
finite set of configurations is automatically measurable and bounded, so no such hypothesis is
needed.

## Main statements

* `SpinGlasses.hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq`: Lemma 5.3.2 as a
  derivative, for a `SmartPathFieldPotential` and old rows whose entries in the rows `k ∈ J` are
  integrable standard Gaussian coordinates;
  `…_gaussianRows` for the book's i.i.d. `𝒩(0, 1)` rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Finset
open scoped NNReal Topology

namespace SpinGlasses

variable {N M : ℕ}

/-- **Lemma 5.3.2, the derivative of the second interpolation.** For a field energy `V` with
`|V| ≤ B`, partials `|∂_kV| ≤ D`, diagonal second partials `|∂_k²V| ≤ D₂`
(`SmartPathFieldPotential`), `t, q ∈ [0, 1]`, old rows
with integrable entries that are standard Gaussian coordinates of their law in the rows `k ∈ J`,
and any function `f` of the spins of the replicas,
`d/ds 𝔼 ν_s(f) = 2 sin s cos s 𝔼 ⟨f · pair((q − R^t) ∑_{k∈J} ∂_kV(S̃) ⊗ ∂_kV(S̃))⟩_s`. -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq {R : Type*} [Fintype R]
    [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    (f : (R → PerceptronSpin N) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (2 * Real.sin s * Real.cos s * ∫ p, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s := by
  have hf : Measurable f := measurable_of_finite f
  obtain ⟨C, hfb⟩ := Finite.exists_le fun x ↦ |f x|
  have hFm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1 :=
    hf.comp (by fun_prop)
  have h := hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_field_eq (R := R) hV J ht hq v
    hPold hPoldi (replicaFieldObservable_of_spin (X := R → PerceptronSpin N) (R := R)
      (ι := Fin M) hf hfb) s
  refine h.congr_deriv ((sum_integral_fieldCrossTerm_zero_partials_eq
    (μ := (smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergy V J t q s p.1 p.2 x)
    (measurable_cavityFieldEnergy (N := N) hV.measurable J t q s) hFm (fun σ => hfb _) J
    (v := fun k p x => V' k (cavityFieldVec J t q s p.1 p.2 x))
    (fun k _ => (hV.measurable_partial k).comp (measurable_cavityFieldVec J t q s))
    (fun k _ p x => hV.abs_partial_le k _)
    (U := fun x y => q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1)
    (measurable_const.sub (measurable_cavityCoef_dotProduct t))
    (fun x y => (abs_sub _ _).trans (add_le_add le_rfl (abs_cavityCoef_dotProduct_le t _ _)))
    (fun x y => by rw [dotProduct_comm]) (Real.sin s * Real.cos s)).trans ?_)
  rw [mul_assoc 2 (Real.sin s)]

/-- **Lemma 5.3.2 for the book's Gaussian rows.** -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_gaussianRows {R : Type*}
    [Fintype R] [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (2 * Real.sin s * Real.cos s * ∫ p, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y))
        ∂((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s :=
  hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq hV J ht hq v
    (fun k _ i => isStdGaussianCoord_gaussianRows k i)
    (fun k i => integrable_comp_eval (μ := fun _ : Fin M => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1) (i := k) (integrable_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1)
        (i := i) (f := fun x : ℝ => x) (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1)))
    f s

end SpinGlasses
