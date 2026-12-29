/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.GibbsFluctuationMoment
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKOverlapConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.GibbsGramMoments
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted

/-!
# The general Gaussian fluctuation principle for the SK model (Talagrand, Theorem 1.7.11)

For `4 β² < 1`, `q = 𝔼 tanh²(β √q z + h)`, a smooth `U` all of whose derivatives have all
Gaussian moments (the book's condition (1.196)) and `k ≥ 1`,
`𝔼 (⟨U(N^{-1/2} ∑ y_i (σ_i - ⟨σ_i⟩))⟩ - 𝔼_ξ U(ξ √(1-q)))^{2k} ≤ K / N^k`
(`SpinGlasses.sk_general_gaussian_fluctuation`).  For every fixed disorder `g` the model-independent
bound `exists_gibbs_fluctuation_pow_le_of_gaussian_moments` controls the left-hand side by a
multiple of the overlap
moment; the SK model enters only through the moment bound `sk_overlap_moment_le_of_exp` for the
overlap, which is then integrated over `g`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.7.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace SpinGlasses

/-- The overlap moment of the SK Gibbs measure is integrable in the disorder. -/
theorem integrable_overlapMoment_skGibbsEnergy (N : ℕ) (β h q : ℝ) (k : ℕ) :
    Integrable (fun g : FinPairs N → ℝ =>
      overlapMoment (fun (i : Fin N) (a : Fin N → ℤˣ) => ((a i : ℤ) : ℝ))
        (skGibbsEnergy N β h g) q k) (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  refine integrable_integral_pi_count_tilted_det (R := Fin 2)
    (g := fun a g => skGibbsEnergy N β h g a)
    (fun a => (measurable_skGibbsEnergy N β h a).aemeasurable)
    (fun τ => ((N : ℝ)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q) ^ (2 * k))

open scoped ContDiff in
/-- **The general Gaussian fluctuation principle (Talagrand, Theorem 1.7.11).**  Let
`4 β² < 1`, let `q = 𝔼 tanh²(β √q z + h)` and let `U` be smooth with `𝔼 |U^{(j)}(z)|^n < ∞` for
every centered Gaussian `z` and all `j`, `n` (condition (1.196)).  Then for every `k ≥ 1` there is
`K` such that for every `N ≥ 1`
`𝔼 (⟨U(N^{-1/2} ∑ y_i σ̇_i)⟩ - 𝔼_ξ U(ξ √(1-q)))^{2k} ≤ K / N^k`, where `σ̇_i = σ_i - ⟨σ_i⟩`, `y` is
a standard Gaussian vector independent of the disorder `g`, and `𝔼` is over `g` and `y`.
Exponentially tame functions satisfy (1.196) (`ExpTame.integrable_abs_iterate_deriv_pow`). -/
theorem sk_general_gaussian_fluctuation (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hβ : 4 * β ^ 2 < 1) {U : ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hmom : ∀ j n : ℕ, ∀ w : ℝ≥0, Integrable (fun x => |deriv^[j] U x| ^ n) (gaussianReal 0 w))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ y : Fin N → ℝ,
        ((∫ a, U ((fun i => (Real.sqrt N)⁻¹ * (((a i : ℤ) : ℝ) -
              ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)))) ⬝ᵥ y)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g))) -
          ∫ t, U (Real.sqrt (1 - q) * t) ∂(gaussianReal 0 1)) ^ (2 * k)
          ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / (N : ℝ) ^ k := by
  have hq := fixedPoint_mem_Icc hfix
  obtain ⟨C, hC0, hC⟩ := exists_gibbs_fluctuation_pow_le_of_gaussian_moments hk hU hmom hq.1 hq.2
  obtain ⟨K', hK'0, hK'⟩ := sk_overlap_moment_le_of_exp β h q hfix hβ k
  refine ⟨C * K' + 1, by positivity, fun N hN => ?_⟩
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  set ξ : Fin N → (Fin N → ℤˣ) → ℝ := fun i a => ((a i : ℤ) : ℝ) with hξ
  have hξ_sq : ∀ i a, ξ i a ^ 2 = 1 := fun i a => Int.units_cast_sq (a i)
  set P : Measure (FinPairs N → ℝ) := Measure.pi fun _ : FinPairs N => gaussianReal 0 1 with hP
  set J : (FinPairs N → ℝ) → ℝ := fun g => overlapMoment ξ (skGibbsEnergy N β h g) q k with hJ
  have hJint : Integrable J P := integrable_overlapMoment_skGibbsEnergy N β h q k
  calc _ ≤ ∫ g, C * J g ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun g => integral_nonneg fun y =>
          Even.pow_nonneg ⟨k, by ring⟩ _) (hJint.const_mul C) (ae_of_all _ fun g =>
          hC N hN (Fin N → ℤˣ) ξ hξ_sq (skGibbsEnergy N β h g) _ fun a j => rfl)
    _ = C * ∫ g, J g ∂P := integral_const_mul _ _
    _ ≤ C * (K' / (N : ℝ) ^ k) := mul_le_mul_of_nonneg_left (hK' N hN) hC0
    _ ≤ (C * K' + 1) / (N : ℝ) ^ k := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hNk.le

end SpinGlasses
