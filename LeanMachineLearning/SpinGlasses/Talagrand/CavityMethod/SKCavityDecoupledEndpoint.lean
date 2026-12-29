/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.CavityPath
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupled
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDomination
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry

/-!
# The decoupled endpoint of the cavity path (Talagrand's Lemma 1.6.2)

At `t = 0` (the angle `π / 2`) the last spin is decoupled from the first `N`, so the path
average of `f⁻(σ⁻) ∏_{r ∈ I} ε_r` factors into `𝔼 (tanh Y)^|I|` times the average of `f⁻`
over the `N`-spin system with the old-pair energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Talagrand's Lemma 1.6.2 (Eq. (1.150)).** At the decoupled endpoint of the cavity path, with
`Y = β z √q + h`, the average of `f⁻(σ⁻) ∏_{r ∈ I} ε_r` is `𝔼 (tanh Y)^{|I|}` times the average of
`f⁻` under the `N`-spin Gibbs measure of the old-pair energy. -/
theorem sk_cavity_decoupled_endpoint (N n : ℕ) (β q h : ℝ) (I : Finset (Fin n))
    (F : (Fin n → Fin N → ℤˣ) → ℝ) :
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          F (fun r i => σ r i.castSucc) * ∏ r ∈ I, ((σ r (Fin.last N) : ℤˣ) : ℝ)
          ∂(Measure.pi fun _ : Fin n =>
            Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    (∫ z, Real.tanh (β * z * Real.sqrt q + h) ^ I.card ∂(gaussianReal 0 1)) *
      ∫ g', ∫ ρ : Fin n → Fin N → ℤˣ, F ρ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  have he (x : (Fin N → ℤˣ) × ℤˣ) : e x = Fin.snoc x.1 x.2 :=
    MeasurableEquiv.finSuccProd_symm_apply N x
  have hpt (g' : FinPairs N → ℝ) (ω : (Fin N → ℝ) × ℝ) :
      ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          F (fun r i => σ r i.castSucc) * ∏ r ∈ I, ((σ r (Fin.last N) : ℤˣ) : ℝ)
          ∂(Measure.pi fun _ : Fin n =>
            Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω)) =
        Real.tanh (β * ω.2 * Real.sqrt q + h) ^ I.card *
          ∫ ρ : Fin n → Fin N → ℤˣ, F ρ
            ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
              (fun r : Fin N → ℤˣ =>
                (Real.sqrt (N + 1))⁻¹ * β *
                  (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
                h * ∑ i : Fin N, (r i : ℝ))) := by
    rw [integral_pi_count_tilted_equiv (R := Fin n) e (skCavityPathEnergy N β q h (π / 2) g' ω)]
    have hE : (fun x : (Fin N → ℤˣ) × ℤˣ =>
        skCavityPathEnergy N β q h (π / 2) g' ω (e x)) =
        fun x => ((Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (x.1 p.val.1 : ℝ) * (x.1 p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (x.1 i : ℝ)) +
          ((x.2 : ℤˣ) : ℝ) * (β * ω.2 * Real.sqrt q + h) := by
      funext x
      simp only [skCavityPathEnergy_pi_div_two, he, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hE]
    simp only [he, Fin.snoc_castSucc, Fin.snoc_last]
    exact integral_pi_count_tilted_decoupled_spin
      (fun r : Fin N → ℤˣ => (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
        h * ∑ i : Fin N, (r i : ℝ)) (β * ω.2 * Real.sqrt q + h) F I
  simp_rw [hpt, integral_mul_const]
  have hz : ∫ ω : (Fin N → ℝ) × ℝ, Real.tanh (β * ω.2 * Real.sqrt q + h) ^ I.card
      ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ z, Real.tanh (β * z * Real.sqrt q + h) ^ I.card ∂(gaussianReal 0 1) :=
    integral_prod_fun_snd_of_isProbabilityMeasure
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) (gaussianReal 0 1)
      fun z => Real.tanh (β * z * Real.sqrt q + h) ^ I.card
  simp_rw [hz]
  exact integral_const_mul _ _

end SpinGlasses
