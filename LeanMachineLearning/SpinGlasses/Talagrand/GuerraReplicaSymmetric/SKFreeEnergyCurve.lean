/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCovarianceRows
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The derivative of the SK free energy along a curve of parameters

Along a curve `(b, η)` of inverse temperatures and fields the free energy per spin of the SK model
has the derivative `(b b' / 2) (1 - 𝔼 ⟨R₁₂²⟩) + η' 𝔼 ⟨N⁻¹ ∑ᵢ σᵢ⟩`. The derivative in the inverse
temperature is Talagrand's Eq. (1.84).

## Main results

* `SpinGlasses.hasDerivAt_sk_free_energy_path`: the derivative along a curve.
* `SpinGlasses.hasDerivAt_sk_free_energy_path_replica_avg`: the same in the notation of replica
  averages for `N + 1` spins, with the mean of the last spin.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The derivative of the SK free energy along a curve in the `(β, h)`-plane.** Let `b` and `η` be
continuously differentiable near `s`. The free energy per spin at `(b, η)` has the derivative
`(b b' / 2) (1 - 𝔼 ⟨R₁₂²⟩) + η' 𝔼 ⟨N⁻¹ ∑ᵢ σᵢ⟩` at `s`. -/
theorem hasDerivAt_sk_free_energy_path {N : ℕ} (hN : 0 < N) {b b' η η' : ℝ → ℝ} {s : ℝ}
    (hb : ∀ᶠ r in 𝓝 s, HasDerivAt b (b' r) r) (hb' : ContinuousAt b' s)
    (hη : ∀ᶠ r in 𝓝 s, HasDerivAt η (η' r) r) (hη' : ContinuousAt η' s) :
    HasDerivAt (fun r => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * b r *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            η r * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (b' s * (b s / 2 * (1 - ∫ g : FinPairs N → ℝ, ∫ x : (Fin N → ℤˣ) × (Fin N → ℤˣ),
          ((N : ℝ)⁻¹ * ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((x.2 i : ℤ) : ℝ))) ^ 2
          ∂((Measure.count.tilted fun σ => (√N)⁻¹ * b s *
              (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
              η s * ∑ i, ((σ i : ℤ) : ℝ)).prod
            (Measure.count.tilted fun σ => (√N)⁻¹ * b s *
              (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
              η s * ∑ i, ((σ i : ℤ) : ℝ)))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) +
        η' s * ∫ g : FinPairs N → ℝ, ∫ σ : Fin N → ℤˣ, (N : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ)
          ∂(Measure.count.tilted fun σ => (√N)⁻¹ * b s *
            (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            η s * ∑ i, ((σ i : ℤ) : ℝ))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) s := by
  let u : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ := fun g σ => (√N)⁻¹ *
    (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))
  let m : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ := fun _ σ => ∑ i, ((σ i : ℤ) : ℝ)
  have e (r : ℝ) (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
      ∑ k : Fin 2, ![b r, η r] k * (![u, m] k) g σ = (√N)⁻¹ * b r *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          η r * ∑ i, ((σ i : ℤ) : ℝ) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, u, m]
    ring
  have key := (hasDerivAt_integral_log_sum_exp_sum_mul
    (μ := Measure.pi fun _ : FinPairs N => gaussianReal 0 1) (X := ![u, m])
    (fun k σ => by
      fin_cases k
      · exact ((hasGaussianLaw_sk_pair_field N (√N)⁻¹).eval σ).integrable
      · exact integrable_const (∑ i, ((σ i : ℤ) : ℝ)))
    (c := fun r => ![b r, η r]) (c' := fun r => ![b' r, η' r]) (t := s)
    (fun k => by fin_cases k; exacts [hb, hη]) fun k => by
      fin_cases k; exacts [hb', hη']).const_mul (N : ℝ)⁻¹
  simp only [e] at key
  refine key.congr_deriv ?_
  rw [← (hasDerivAt_sk_free_energy_beta N (η s) (b s)).unique
    (hasDerivAt_sk_free_energy_beta_overlap hN (η s) (b s))]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, u, m,
    integral_const_mul]
  ring

/-- **The derivative of the SK free energy along a curve in the `(β, h)`-plane, in the notation
of replica averages.** For `N + 1` spins the derivative at `s` is
`(b b' / 2) (1 - ν (R₁₂²)) + η' ν (σ_{N+1})`, where `ν` is the replica average at `(b s, η s)`. -/
theorem hasDerivAt_sk_free_energy_path_replica_avg (N : ℕ) {b b' η η' : ℝ → ℝ} {s : ℝ}
    (hb : ∀ᶠ r in 𝓝 s, HasDerivAt b (b' r) r) (hb' : ContinuousAt b' s)
    (hη : ∀ᶠ r in 𝓝 s, HasDerivAt η (η' r) r) (hη' : ContinuousAt η' s)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N (b s) (η s) ν₂ 2)
    (ν₁ : ((Fin 1 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₁ : skReplicaAverage% N (b s) (η s) ν₁ 1) :
    HasDerivAt (fun r => ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ g : FinPairs (N + 1) → ℝ,
        Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp ((√((N + 1 : ℕ) : ℝ))⁻¹ * b r *
          (∑ p : FinPairs (N + 1), g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            η r * ∑ i, ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1))
      (b' s * (b s / 2 * (1 - ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ))) ^ 2))) +
        η' s * ν₁ (fun σ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ))) s := by
  refine (hasDerivAt_sk_free_energy_path N.succ_pos hb hb' hη hη').congr_deriv ?_
  have h1 := sk_replica_avg_site_mean N 1 (b s) (η s) ν₁ hν₁ (fun c => ((c 0 : ℤˣ) : ℝ))
    (fun _ => 1) fun _ _ => rfl
  simp only [mul_one] at h1
  rw [← h1, hν₁, hν₂]
  have e2 (μ : Measure (Fin (N + 1) → ℤˣ)) [SigmaFinite μ]
      (f : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ) → ℝ) :
      ∫ x, f x ∂μ.prod μ = ∫ σ, f (σ 0, σ 1) ∂Measure.pi fun _ : Fin 2 => μ :=
    ((measurePreserving_finTwoArrow μ).integral_comp' f).symm
  have e1 (μ : Measure (Fin (N + 1) → ℤˣ)) [IsProbabilityMeasure μ]
      (f : (Fin (N + 1) → ℤˣ) → ℝ) :
      ∫ x, f x ∂μ = ∫ σ, f (σ 0) ∂Measure.pi fun _ : Fin 1 => μ :=
    (integral_comp_eval (μ := fun _ : Fin 1 => μ) (i := 0)
      Measurable.of_discrete.aestronglyMeasurable).symm
  simp only [e1, e2, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]

end SpinGlasses
