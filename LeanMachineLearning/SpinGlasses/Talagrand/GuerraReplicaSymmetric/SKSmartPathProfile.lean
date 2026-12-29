/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKReplicaSymmetricBound
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The free energy along the SK smart path

Along the trigonometric smart path `s ↦ cos s · X + sin s · Y + h` between the SK pair field `X`
and Guerra's cavity field `Y`, the normalized free energy `φ(s) = N⁻¹ 𝔼 log Z_s` is differentiable
with derivative `(β² / 2) sin s cos s (A(s) - (1 - q)²)`, where
`A(s) = 𝔼⟨(R₁,₂ - q)²⟩_s ≥ 0` is the expected squared overlap of two replicas.  The endpoints are
the SK free energy (`s = 0`) and the decoupled free energy `log 2 + 𝔼 log cosh (β √q z + h)`
(`s = π / 2`).  This profile is shared by Guerra's bound (Theorem 1.3.7) and the
Aizenman–Lebowitz–Ruelle formula (Theorem 1.4.10).

## Main declarations

* `ProbabilityTheory.integrable_log_cosh_affine_gaussianReal`.
* `SpinGlasses.exists_sk_smart_path_profile_field_law`: the profile for a random field vector with
  an arbitrary law with integrable coordinates; the next two theorems are special cases.
* `SpinGlasses.exists_sk_smart_path_profile_site_field`: the profile for a deterministic field
  `hᵢ` that may depend on the site; `SpinGlasses.exists_sk_smart_path_profile` is the constant
  field.
* `SpinGlasses.exists_sk_smart_path_profile_random_field`: i.i.d. random fields of a law `μ` with a
  finite first moment.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Sections 1.3-1.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The SK smart-path profile for an external field with an arbitrary law.**  The external field
`η : Fin N → ℝ` is a random vector of law `ρ` with integrable coordinates, independent of the two
Gaussian disorders; its coordinates may be dependent.  Then there are functions `φ` (the normalized
free energy along the smart path) and `A` (the expected squared overlap along the smart path) with
`φ 0` the SK free energy, `φ (π/2) = 𝔼 N⁻¹ ∑ᵢ (log 2 + 𝔼 log cosh (β √q z + ηᵢ))` the decoupled
free energy, `φ' = (β²/2) sin cos (A - (1-q)²)` and `A ≥ 0`.  A Dirac law gives a deterministic
field that depends on the site, and a product law gives i.i.d. fields. -/
theorem exists_sk_smart_path_profile_field_law {N : ℕ} (hN : 0 < N) (β q : ℝ) (hq : 0 ≤ q)
    {ρ : Measure (Fin N → ℝ)} [IsProbabilityMeasure ρ]
    (hρ : ∀ i, Integrable (fun η : Fin N → ℝ => η i) ρ) :
    ∃ φ A : ℝ → ℝ,
      φ 0 = (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂(ρ.prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ∧
      φ (Real.pi / 2) = ∫ η, (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
        ∫ x : ℝ, Real.log (Real.cosh (β * √q * x + η i)) ∂(gaussianReal 0 1)) ∂ρ ∧
      (∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t) ∧
      (∀ t, 0 ≤ A t) ∧
      (∀ t, A t = ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)),
          ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((√N)⁻¹ * β *
              ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
          ∂(ρ.prod
            ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin N => gaussianReal 0 1)))) ∧
      ∀ s, φ s = (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)),
        Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (Real.cos s * ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂(ρ.prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨F, G, hF, hG, -, -, hFG, hF0, hG0, h0, hcov⟩ := exists_sk_smart_path_fields hN β q hq rfl
  have hB (σ : Fin N → ℤˣ) : Integrable (fun η : Fin N → ℝ => ∑ i, η i * ((σ i : ℤ) : ℝ)) ρ :=
    integrable_finsetSum _ fun i _ => (hρ i).mul_const _
  have hder (t : ℝ) := hasDerivAt_normalized_log_sum_exp_trig_random_field
    (X := fun σ (ω : (FinPairs N → ℝ) × (Fin N → ℝ)) => F ω.1 σ) (Y := fun σ ω => G ω.2 σ)
    (N := N) β q t
    (fun σ τ => (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))
    hFG hF0 hG0 h0 (fun σ τ => by
      have := hcov σ τ
      field_simp at this ⊢
      linarith only [this])
    (inv_mul_units_dotProduct_self (by simp) (by positivity)) hB
  simp only [hF, hG] at hder
  refine ⟨_, _, ?_, ?_, hder, fun t => integral_nonneg fun ω => integral_nonneg fun σ =>
    sq_nonneg _, fun t => rfl, fun s => rfl⟩
  · simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
    rw [integral_prod_prod_fst_fst ρ _ _ fun ω : (Fin N → ℝ) × (FinPairs N → ℝ) =>
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))]
  · have hZ : Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℝ) => Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ) + ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))))
        (ρ.prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
      integrable_log_sum_exp fun σ => (((hasGaussianLaw_const_mul_sum_family (β * √q)
        fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)).eval σ).integrable.comp_snd ρ).add
          ((hB σ).comp_fst _)
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add]
    rw [integral_prod_prod_fst_snd ρ _ _ fun ω : (Fin N → ℝ) × (Fin N → ℝ) =>
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ) +
        ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))), integral_prod _ hZ, integral_const_mul]
    simp only [integral_log_sum_exp_site_field]

/-- **The SK smart-path profile for a field depending on the site.**  For `N > 0`, `q ≥ 0` and
external fields `ηᵢ` there are functions `φ` (the normalized free energy along the smart path)
and `A` (the expected squared overlap along the smart path) with `φ 0` the SK free energy,
`φ (π/2) = N⁻¹ ∑ᵢ (log 2 + 𝔼 log cosh (β √q z + ηᵢ))` the decoupled free energy,
`φ' = (β²/2) sin cos (A - (1-q)²)` and `A ≥ 0`, where `A t` is the expectation over the two
disorders of the Gibbs average of `(R₁,₂ - q)²` for the smart-path energy at time `t`.
This is the case of a Dirac law in `exists_sk_smart_path_profile_field_law`. -/
theorem exists_sk_smart_path_profile_site_field {N : ℕ} (hN : 0 < N) (β q : ℝ) (hq : 0 ≤ q)
    (η : Fin N → ℝ) :
    ∃ φ A : ℝ → ℝ,
      φ 0 = (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((Real.sqrt N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          ∑ i, η i * ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
      φ (Real.pi / 2) = (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
        ∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + η i)) ∂(gaussianReal 0 1)) ∧
      (∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t) ∧
      (∀ t, 0 ≤ A t) ∧
      (∀ t, A t = ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * Real.sqrt q * ∑ i, ω.2 i * ((a i : ℤ) : ℝ)) +
            ∑ i, η i * ((a i : ℤ) : ℝ))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ∧
      ∀ s, φ s = (N : ℝ)⁻¹ * ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (Real.cos s * ((Real.sqrt N)⁻¹ * β *
            ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin s * (β * Real.sqrt q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, η i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  obtain ⟨φ, A, h0, hpi, hd, hA0, hA, hφ⟩ := exists_sk_smart_path_profile_field_law hN β q hq
    (ρ := Measure.dirac η) fun i => integrable_dirac (by simp)
  simp only [integral_dirac_prod, integral_dirac] at h0 hpi hA hφ
  exact ⟨φ, A, h0, hpi, hd, hA0, hA, hφ⟩

/-- **The SK smart-path profile.**  For `N > 0`, `q ≥ 0` there are functions `φ` (the normalized
free energy along the smart path) and `A` (the expected squared overlap along the smart path)
with `φ 0` the SK free energy, `φ (π/2)` the decoupled free energy,
`φ' = (β²/2) sin cos (A - (1-q)²)` and `A ≥ 0`, where `A t` is the expectation over the two
disorders of the Gibbs average of `(R₁,₂ - q)²` for the smart-path energy at time `t`.  This is
the case `ηᵢ = h` of `exists_sk_smart_path_profile_site_field`. -/
theorem exists_sk_smart_path_profile {N : ℕ} (hN : 0 < N) (β h q : ℝ) (hq : 0 ≤ q) :
    ∃ φ A : ℝ → ℝ,
      φ 0 = (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((Real.sqrt N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          h * ∑ i, ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
      φ (Real.pi / 2) = Real.log 2 +
        ∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + h)) ∂(gaussianReal 0 1) ∧
      (∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t) ∧
      (∀ t, 0 ≤ A t) ∧
      (∀ t, A t = ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * Real.sqrt q * ∑ i, ω.2 i * ((a i : ℤ) : ℝ)) +
            h * ∑ i, ((a i : ℤ) : ℝ))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ∧
      ∀ s, φ s = (N : ℝ)⁻¹ * ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (Real.cos s * ((Real.sqrt N)⁻¹ * β *
            ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin s * (β * Real.sqrt q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  obtain ⟨φ, A, h0, hpi, hd, hA0, hA, hφ⟩ :=
    exists_sk_smart_path_profile_site_field hN β q hq fun _ => h
  refine ⟨φ, A, ?_, ?_, hd, hA0, fun t => ?_, fun s => ?_⟩
  · simpa only [← Finset.mul_sum] using h0
  · rw [hpi]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_pos.2 hN).ne' _
  · simpa only [← Finset.mul_sum] using hA t
  · simpa only [← Finset.mul_sum] using hφ s

section RandomField

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The SK smart-path profile for a random external field.**  The fields `hᵢ` are i.i.d. of
law `μ` with a finite first moment and independent of the two Gaussian disorders.  Then the
normalized free energy `φ` along the smart path, averaged over the fields, starts at the SK free
energy, ends at `log 2 + 𝔼 log cosh (β √q z + h)`, and has derivative
`(β² / 2) sin cos (A - (1 - q)²)`, where `A t ≥ 0` is the expected squared overlap at time `t`.
This is the case of a product law in `exists_sk_smart_path_profile_field_law`. -/
theorem exists_sk_smart_path_profile_random_field {N : ℕ} (hN : 0 < N) (β q : ℝ) (hq : 0 ≤ q)
    (hμ : Integrable (fun x => x) μ) :
    ∃ φ A : ℝ → ℝ,
      φ 0 = (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ∧
      φ (Real.pi / 2) = Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(μ.prod (gaussianReal 0 1)) ∧
      (∀ t, HasDerivAt φ (β ^ 2 / 2 * Real.sin t * Real.cos t * (A t - (1 - q) ^ 2)) t) ∧
      (∀ t, 0 ≤ A t) ∧
      (∀ t, A t = ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)),
          ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((√N)⁻¹ * β *
              ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
          ∂((Measure.pi fun _ : Fin N => μ).prod
            ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin N => gaussianReal 0 1)))) ∧
      ∀ s, φ s = (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)),
        Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (Real.cos s * ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.2.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((σ i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) := by
  obtain ⟨φ, A, h0, hpi, hd, hA0, hA, hφ⟩ := exists_sk_smart_path_profile_field_law hN β q hq
    (ρ := Measure.pi fun _ : Fin N => μ) fun i =>
      integrable_comp_eval (μ := fun _ : Fin N => μ) (i := i) hμ
  exact ⟨φ, A, h0, hpi.trans (integral_inv_mul_sum_log_cosh_site_field μ hμ hN _), hd, hA0, hA, hφ⟩

end RandomField

end SpinGlasses
