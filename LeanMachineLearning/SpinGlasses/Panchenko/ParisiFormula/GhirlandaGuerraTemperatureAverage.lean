/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.GhirlandaGuerraAverage
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.MixedPSpin
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.SKModel
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-!
# The Ghirlanda–Guerra identities of `p`-spin models on average over the temperature

The energy of a mixed `p`-spin model on `N` spins is a Gaussian field with the covariance `N ξ(R)`,
where `R` is the overlap. So the general theorem for Gaussian fields gives the Ghirlanda–Guerra
identities for `ξ(R)` on average over the temperature, at every `N`, with a bound of the order
`N ^ (-1 / 4)`. No perturbation is added to the energy, and a fixed function, for example an
external field, is allowed.

The theorem `SpinGlasses.tendsto_integral_overlap_pow_and_defect` has the limit `N → ∞` of the
identities at a fixed temperature. It uses the Parisi formula. The bounds here do not use it.

## Main results

* `SpinGlasses.intervalIntegral_abs_mixedPSpin_defect_le`: the mixed `p`-spin models.
* `SpinGlasses.intervalIntegral_abs_sk_defect_le`: the Sherrington-Kirkpatrick model.

## References

* [P. Contucci and C. Giardinà, *The Ghirlanda–Guerra identities*, J. Stat. Phys. 126 (2007),
  arXiv:math-ph/0505055], Theorem 1, for the limit without a rate.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 1.1, for the models.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace SpinGlasses

variable {ι R : Type*} [Fintype ι] [Nonempty ι] [Fintype R] [DecidableEq R]

/-- **The Ghirlanda–Guerra identities for a mixed `p`-spin model.** Let `H` be the Hamiltonian of
the mixed `p`-spin model on `N = |ι|` Ising spins with the coefficients `β p`, where `β 0 = 0`,
`∑ₚ |β p| < ∞` and `∑ₚ β p ^ 2 = 1`. Let `C σ τ = ∑ₚ β p ^ 2 R(σ, τ) ^ p` with the overlap `R`, and
let `S t g` be the Gibbs measure of the energy `h + t H` with a fixed function `h`. For a function
`|Φ| ≤ 1` of `n = |R|` replicas, the defect
`𝔼⟨Φ (∑_{r ≠ r₀} C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨C(σ¹, σ²)⟩`, integrated in
absolute value over `t ∈ [0, b]`, is at most `(20 n + 80 √(b √N)) / √N`. -/
theorem intervalIntegral_abs_mixedPSpin_defect_le {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p => |β p|) (hβ1 : ∑' p, β p ^ 2 = 1)
    {H : (∀ p : ℕ, (Fin p → ι) → ℝ) → (ι → ℤˣ) → ℝ}
    (hH : ∀ g σ, H g σ = ∑' p, β p * ((√(Fintype.card ι))⁻¹ ^ (p - 1) *
      ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ))) (h : (ι → ℤˣ) → ℝ)
    {C : (ι → ℤˣ) → (ι → ℤˣ) → ℝ} (hC : ∀ σ τ, C σ τ = ∑' p, β p ^ 2 * ((Fintype.card ι : ℝ)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) ^ p)
    {S : ℝ → (∀ p : ℕ, (Fin p → ι) → ℝ) → Measure (ι → ℤˣ)}
    (hS : ∀ t g, S t g = Measure.count.tilted fun σ => h σ + t * H g σ)
    {P : Measure (∀ p : ℕ, (Fin p → ι) → ℝ)}
    (hP : P = Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1)
    (r₀ : R) {Φ : (R → ι → ℤˣ) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, |(∫ g, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => S t g) ∂P) +
        (∫ g, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => S t g) ∂P) *
        ∫ g, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => S t g) ∂P| ≤
      (20 * Fintype.card R + 80 * √(b * √(Fintype.card ι))) / √(Fintype.card ι) := by
  subst hP
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  let v : (ι → ℤˣ) → ι → ℝ := fun σ i => ((σ i : ℤ) : ℝ)
  have hv (σ : ι → ℤˣ) : v σ ⬝ᵥ v σ = Fintype.card ι := dotProduct_units_cast_self σ
  refine intervalIntegral_abs_gibbs_replica_defect_le_of_variance (g := fun σ g => H g σ)
    (mixedPSpin_hasGaussianLaw v H hH hβ0 hβ fun σ => (hv σ).le)
    (fun σ => integral_mixedPSpin_eq_zero v H hH hβ0 hβ (hv σ).le) hN (fun σ τ => ?_)
    (fun σ => ?_) hS r₀ hΦ hb
  · rw [hC, integral_mixedPSpin_mul_mixedPSpin v H hH hβ0 hβ (hv σ).le (hv τ).le]
  · simp only [hC, dotProduct_units_cast_self, inv_mul_cancel₀ hN.ne', one_pow, mul_one, hβ1]

/-- **The Ghirlanda–Guerra identities for the Sherrington-Kirkpatrick model.** Let `H` be the
Hamiltonian of the model on `N = |ι|` Ising spins, let `C σ τ` be the square of the overlap, and let
`S t g` be the Gibbs measure of the energy `h + t H` with a fixed function `h`, for example an
external field. For a function `|Φ| ≤ 1` of `n = |R|` replicas, the defect
`𝔼⟨Φ (∑_{r ≠ r₀} C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨C(σ¹, σ²)⟩`, integrated in
absolute value over `t ∈ [0, b]`, is at most `(20 n + 80 √(b √N)) / √N`. -/
theorem intervalIntegral_abs_sk_defect_le {H : (ι → ι → ℝ) → (ι → ℤˣ) → ℝ}
    (hH : ∀ G σ, H G σ = (√(Fintype.card ι))⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (Matrix.of G *ᵥ fun i => ((σ i : ℤ) : ℝ))))
    (h : (ι → ℤˣ) → ℝ) {C : (ι → ℤˣ) → (ι → ℤˣ) → ℝ} (hC : ∀ σ τ, C σ τ = ((Fintype.card ι : ℝ)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) ^ 2)
    {S : ℝ → (ι → ι → ℝ) → Measure (ι → ℤˣ)}
    (hS : ∀ t g, S t g = Measure.count.tilted fun σ => h σ + t * H g σ)
    {P : Measure (ι → ι → ℝ)}
    (hP : P = Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1)
    (r₀ : R) {Φ : (R → ι → ℤˣ) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, |(∫ g, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => S t g) ∂P) +
        (∫ g, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => S t g) ∂P) *
        ∫ g, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => S t g) ∂P| ≤
      (20 * Fintype.card R + 80 * √(b * √(Fintype.card ι))) / √(Fintype.card ι) := by
  subst hP
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine intervalIntegral_abs_gibbs_replica_defect_le_of_variance (g := fun σ g => H g σ)
    (hasGaussianLaw_skHamiltonian H hH) (integral_skHamiltonian_eq_zero H hH) hN (fun σ τ => ?_)
    (fun σ => ?_) hS r₀ hΦ hb
  · rw [hC, integral_skHamiltonian_mul_skHamiltonian_units H hH]
  · rw [hC, dotProduct_units_cast_self, inv_mul_cancel₀ hN.ne', one_pow]

end SpinGlasses
