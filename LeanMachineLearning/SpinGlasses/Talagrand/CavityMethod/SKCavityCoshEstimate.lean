/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.NestedReplicaPair
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityGaussian

/-!
# The cavity `cosh` estimate (Talagrand Eq. 1.181)

The interpolation `s ↦ 𝔼 log ⟨cosh(cos s X + sin s Y + h)⟩` between the cavity field
(`s = 0`) and the decoupled Gaussian field (`s = π / 2`) has derivative `sin s cos s D(s)`
with `D(s)` uniformly within `K1 ν` of `-β² (1 - q)`.  Combined with the endpoint lemma
`sk_cavity_cosh_estimate_of_deriv_bound` this proves the hypothesis `h_cosh` of
`sk_cavity_free_energy_increment_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Derivative of the cavity `cosh` interpolation (Talagrand Eqs. 1.178--1.181).**
For any measurable family of old-system energies `A η` over a probability space `P₀`, the path
`s ↦ 𝔼 log ⟨cosh(cos s X + sin s Y + h)⟩_{A η}` has derivative `sin t cos t D` at every `t`,
where `D` is within `β² cosh(2h) exp(2β²) ν` of `-β² (1 - q)`, `ν` the average of `|R - q|`. -/
theorem exists_hasDerivAt_sk_cavity_cosh_path
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N : ℕ) (hN : 0 < N) (β h q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (A : Ω₀ → (Fin N → ℤˣ) → ℝ) (hA : ∀ ρ, Measurable fun η => A η ρ) (t : ℝ) :
    ∃ D : ℝ, HasDerivAt (fun s => ∫ η, ∫ ω : (Fin N → ℝ) × ℝ,
        Real.log (∫ ρ : Fin N → ℤˣ, Real.cosh (Real.cos s *
          ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, ω.1 i * (ρ i : ℝ)) +
          Real.sin s * (β * ω.2 * Real.sqrt q) + h) ∂Measure.count.tilted (A η))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) ∂P₀)
      (Real.sin t * Real.cos t * D) t ∧
      |D - (-β ^ 2 * (1 - q))| ≤
        β ^ 2 * (Real.cosh (2 * h) * Real.exp (2 * β ^ 2)) *
          ∫ η, ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
            |(N : ℝ)⁻¹ * ∑ i, (p.1 i : ℝ) * (p.2 i : ℝ) - q|
            ∂((Measure.count.tilted (A η)).prod (Measure.count.tilted (A η))) ∂P₀ := by
  have _ : Nonempty (Fin N → ℤˣ) := ⟨fun _ => 1⟩
  let P : Measure ((Fin N → ℝ) × ℝ) :=
    (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)
  let X : (Fin N → ℤˣ) → (Fin N → ℝ) × ℝ → ℝ := fun σ ω =>
    (Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, ω.1 i * (σ i : ℝ)
  let Y : (Fin N → ℤˣ) → (Fin N → ℝ) × ℝ → ℝ := fun _ ω => β * ω.2 * Real.sqrt q
  let E : Ω₀ → (Fin N → ℝ) × ℝ → (Fin N → ℤˣ) × ℤˣ → ℝ := fun η ω x =>
    A η x.1 + (x.2 : ℝ) * (Real.cos t * X x.1 ω + Real.sin t * Y x.1 ω + h)
  let G : (Fin N → ℤˣ) × ℤˣ → (Fin N → ℤˣ) × ℤˣ → ℝ := fun a b => (a.2 : ℝ) * (b.2 : ℝ) *
    (β ^ 2 * ((N : ℝ)⁻¹ * ∑ i, (a.1 i : ℝ) * (b.1 i : ℝ) - q))
  let J : Ω₀ → ℝ := fun η => ∫ ω, ∫ p, G p.1 p.2
    ∂((Measure.count.tilted (E η ω)).prod (Measure.count.tilted (E η ω))) ∂P
  have hE (x : (Fin N → ℤˣ) × ℤˣ) : Measurable fun w : Ω₀ × ((Fin N → ℝ) × ℝ) => E w.1 w.2 x :=
    ((hA x.1).comp measurable_fst).add (by simp only [X, Y]; fun_prop)
  have hJ : Integrable J P₀ := (integrable_nested_prod_gibbs P₀ P E hE G).2
  have hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P := by
    convert hasGaussianLaw_sk_cavity_N_fields N β q using 1
    ext ω (σ | σ) <;> rfl
  have hder := hasDerivAt_integral_conditional_log_integral_cosh_trig P₀ (X := X) (Y := Y) hXY
    (integral_sk_cavity_N_edge_field_eq_zero N β)
    (fun _ => integral_sk_cavity_N_scalar_field_eq_zero N β q)
    (fun σ _ => integral_sk_cavity_N_edge_mul_scalar_eq_zero N β q σ) A
    (fun a => (hA a).aemeasurable) (fun _ => h) t
  refine ⟨-β ^ 2 * (1 - q) + ∫ η, J η ∂P₀, hder.congr_deriv ?_, ?_⟩
  · refine (integral_congr_ae (g := fun η => Real.sin t * Real.cos t *
      (-β ^ 2 * (1 - q) + J η)) (ae_of_all _ fun η => ?_)).trans ?_
    · have hfun (ω : (Fin N → ℝ) × ℝ) : (fun x : (Fin N → ℤˣ) × ℤˣ =>
          Real.cos t * ((x.2 : ℝ) * X x.1 ω) + Real.sin t * ((x.2 : ℝ) * Y x.1 ω) +
            A η x.1 + (x.2 : ℝ) * h) = E η ω := funext fun x => by
        simp only [E]
        ring
      simp only [hfun]
      have hbracket := integral_integral_sk_cavity_covariance_bracket_eq N hN β h q t hq.1 (A η)
        P rfl X Y (fun _ _ => rfl) (fun _ _ => rfl)
        (fun ρ ω => Real.cos t * X ρ ω + Real.sin t * Y ρ ω + h) fun _ _ => rfl
      exact hbracket
    · rw [integral_const_mul, integral_const_add_of_isProbabilityMeasure P₀ _ _ hJ]
  · rw [add_sub_cancel_left]
    exact abs_integral_integral_sk_cavity_signed_overlap_le P₀ N β h q t hN hq A hA
      (fun ρ ω => Real.cos t * X ρ ω + Real.sin t * Y ρ ω + h) fun _ _ => rfl

/-- **Talagrand Eq. (1.181): the cavity `cosh` estimate.**  The expected log of the Gibbs
average of `cosh(N^{-1/2} β ∑ gᵢ ρᵢ + h)` over the cavity couplings and the old couplings is
within `β² cosh(2h) exp(2β²) ν` of `(β²/2)(1 - q) + 𝔼 log cosh(β z √q + h)`, where `ν` is the
old-system average of `|R_{1,2} - q|`.  This is the hypothesis `h_cosh` of
`sk_cavity_free_energy_increment_le`. -/
theorem sk_cavity_cosh_estimate (N : ℕ) (β h q : ℝ) (hN : 0 < N)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ w : (FinPairs N → ℝ) × (Fin N → ℝ),
      Real.log (∫ ρ : Fin N → ℤˣ,
        Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β *
          ∑ i : Fin N, w.2 i * (ρ i : ℝ) + h)
        ∂Measure.count.tilted (fun ρ =>
          (Real.sqrt (N : ℝ))⁻¹ * β *
            (∑ p : FinPairs N, w.1 p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) +
            h * ∑ i, (ρ i : ℝ)))
      ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1))) -
      (β ^ 2 / 2 * (1 - q) +
        ∫ z : ℝ, Real.log (Real.cosh (β * z * Real.sqrt q + h)) ∂gaussianReal 0 1)| ≤
    (β ^ 2 * Real.cosh (2 * h) * Real.exp (2 * β ^ 2)) *
      ∫ g' : FinPairs N → ℝ,
        ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
          |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i : ℝ) * (p.2 i : ℝ) - q|
          ∂((Measure.count.tilted (fun ρ =>
            (Real.sqrt (N : ℝ))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) +
              h * ∑ i, (ρ i : ℝ))).prod
            (Measure.count.tilted (fun ρ =>
              (Real.sqrt (N : ℝ))⁻¹ * β *
                (∑ p : FinPairs N, g' p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) +
                h * ∑ i, (ρ i : ℝ))))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  have _ : Nonempty (Fin N → ℤˣ) := ⟨fun _ => 1⟩
  let A : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ := fun g' ρ =>
    (Real.sqrt (N : ℝ))⁻¹ * β *
      (∑ p : FinPairs N, g' p * (ρ p.val.1 : ℝ) * (ρ p.val.2 : ℝ)) + h * ∑ i, (ρ i : ℝ)
  have hA : ∀ ρ, Measurable fun η => A η ρ := fun ρ => by simp only [A]; fun_prop
  let ν : ℝ := ∫ g' : FinPairs N → ℝ,
    ∫ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
      |(N : ℝ)⁻¹ * ∑ i : Fin N, (p.1 i : ℝ) * (p.2 i : ℝ) - q|
      ∂((Measure.count.tilted (A g')).prod (Measure.count.tilted (A g')))
    ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
  let φ : ℝ → ℝ := fun s => ∫ η, ∫ ω : (Fin N → ℝ) × ℝ,
    Real.log (∫ ρ : Fin N → ℤˣ, Real.cosh (Real.cos s *
      ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, ω.1 i * (ρ i : ℝ)) +
      Real.sin s * (β * ω.2 * Real.sqrt q) + h) ∂Measure.count.tilted (A η))
    ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
    ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
  have hd : ∀ s, ∃ D, HasDerivAt φ (Real.sin s * Real.cos s * D) s ∧
      (s ∈ Set.Icc 0 (Real.pi / 2) →
        |D - (-β ^ 2 * (1 - q))| ≤ 2 * (β ^ 2 * Real.cosh (2 * h) * Real.exp (2 * β ^ 2)) * ν) := by
    intro s
    obtain ⟨D, hD, hDb⟩ := exists_hasDerivAt_sk_cavity_cosh_path
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) N hN β h q hq A hA s
    refine ⟨D, hD, fun _ => hDb.trans ?_⟩
    have : 0 ≤ β ^ 2 * (Real.cosh (2 * h) * Real.exp (2 * β ^ 2)) * ν := by positivity
    nlinarith
  have hpi : φ (Real.pi / 2) =
      ∫ z : ℝ, Real.log (Real.cosh (β * z * Real.sqrt q + h)) ∂gaussianReal 0 1 := by
    simp only [φ, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add,
      integral_const, probReal_univ, one_smul]
    rw [integral_fun_snd (μ := Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (ν := gaussianReal 0 1) fun z => Real.log (Real.cosh (β * z * Real.sqrt q + h))]
    simp
  have h0 : φ 0 = ∫ w : (FinPairs N → ℝ) × (Fin N → ℝ),
      Real.log (∫ ρ : Fin N → ℤˣ,
        Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β *
          ∑ i : Fin N, w.2 i * (ρ i : ℝ) + h)
        ∂Measure.count.tilted (A w.1))
      ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
    simp only [φ, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
    rw [integral_prod _ (integrable_log_integral_cosh_sk_cavity N _ h hA)]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only
    rw [integral_fun_fst (μ := Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (ν := gaussianReal 0 1) fun u => Real.log (∫ ρ : Fin N → ℤˣ,
        Real.cosh ((Real.sqrt (N : ℝ))⁻¹ * β * ∑ i : Fin N, u i * (ρ i : ℝ) + h)
        ∂Measure.count.tilted (A η))]
    simp
  exact sk_cavity_cosh_estimate_of_deriv_bound β q _ _ ν _ φ h0 hpi hd

end SpinGlasses
