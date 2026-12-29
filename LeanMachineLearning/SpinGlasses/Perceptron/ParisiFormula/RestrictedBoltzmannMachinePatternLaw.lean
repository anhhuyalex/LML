/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachine
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawExponentialMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature

/-!
# Restricted Boltzmann machines with couplings of a general law

The couplings of the random restricted Boltzmann machine are `β N^{-1/2} x a i`, where the `x a i`
are independent with a common law `ρ`. The law has mean `0`, variance `1` and an exponential moment;
random signs are an example. For bounded hidden units, the activation of the equivalent Ising
perceptron is Lipschitz. So the free energy per visible unit has the same limit as for Gaussian
couplings.

## Main results

* `SpinGlasses.tendsto_integral_abs_bipartiteFreeEnergy_sub_of_exp_moment`,
  `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_of_exp_moment`: the Parisi formula, in `L¹` and
  in mean.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_iff_gaussian`: the mean free energy converges to
  a number if and only if it does so for Gaussian couplings. This carries over the annealed region.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff_of_exp_moment`: for two
  layers of signs the annealed region is `α β⁴ ≤ 1` for every such law of the couplings.

## References

* A. Barra, G. Genovese, F. Guerra, *Equilibrium statistical mechanics of bipartite spin systems*,
  2011, arXiv:1012.1261 (Gaussian couplings).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open TauCeti.Probability (rademacherMeasure)

namespace SpinGlasses

variable {μ ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α β B θ : ℝ} {M : ℕ → ℕ}

/-- For hidden units in `[-B, B]`, the function `exp (β y t)` is integrable in `t` for all `y`, and
the activation `y ↦ log ∫ exp (β y t) dμ(t)` is continuous and of linear growth. -/
private theorem activation_of_ae_abs_le [NeZero μ] [IsFiniteMeasure μ] (hb : ∀ᵐ t ∂μ, |t| ≤ B)
    (β : ℝ) : (∀ y, Integrable (fun t => Real.exp (β * y * t)) μ) ∧
      Continuous (fun y => cgf id μ (β * y)) ∧
        (fun y => cgf id μ (β * y)) =O[⊤] fun y => 1 + |y| := by
  have hl := (lipschitzWith_cgf_of_ae_abs_le (X := id) (B := B.toNNReal) aemeasurable_id
    (hb.mono fun t ht => ht.trans (Real.le_coe_toNNReal B))).comp
      (lipschitzWith_smul β)
  refine ⟨fun y => ?_, hl.continuous, hl.isBigO_one_add_abs⟩
  have h : β * y ∈ integrableExpSet id μ := by
    simp [integrableExpSet_eq_univ_of_ae_abs_le aemeasurable_id hb]
  exact h

/-- **The Parisi formula for restricted Boltzmann machines with couplings of a general law.** The
visible units are `N` uniform signs, the `M N` hidden units have the finite law `μ ≠ 0` on
`[-B, B]`, and the couplings are `β N^{-1/2} x a i`. The `x a i` are independent with the law `ρ`,
with mean `0`, variance `1` and `𝔼 exp (θ |x|) < ∞` for one `θ > 0`. If `M N / N → α` with
`α ≥ 0`, then the free energy per visible unit converges in `L¹` to the same value as for Gaussian
couplings. -/
theorem tendsto_integral_abs_bipartiteFreeEnergy_sub_of_exp_moment [NeZero μ] [IsFiniteMeasure μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hθ : 0 < θ) (he : Integrable (fun x => Real.exp (θ * |x|)) ρ)
    (h1 : ∫ x, x ∂ρ = 0) (h2 : ∫ x, x ^ 2 ∂ρ = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) - perceptronParisiValue (fun y => cgf id μ (β * y)) α|
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => ρ)) atTop (𝓝 0) := by
  obtain ⟨hi, hc, hO⟩ := activation_of_ae_abs_le hb β
  simp only [bipartiteFreeEnergy_rademacherMeasure hi]
  exact tendsto_integral_abs_perceptronFreeEnergy_sub_of_exp_moment hθ he h1 h2 hc.measurable hO
    (.of_forall fun _ => hc.continuousAt) hα hM

/-- **The mean free energy with couplings of a general law** converges to the variational value,
under the conditions of `tendsto_integral_abs_bipartiteFreeEnergy_sub_of_exp_moment`. -/
theorem tendsto_integral_bipartiteFreeEnergy_of_exp_moment [NeZero μ] [IsFiniteMeasure μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hθ : 0 < θ) (he : Integrable (fun x => Real.exp (θ * |x|)) ρ)
    (h1 : ∫ x, x ∂ρ = 0) (h2 : ∫ x, x ^ 2 ∂ρ = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => ρ)) atTop
          (𝓝 (perceptronParisiValue (fun y => cgf id μ (β * y)) α)) := by
  obtain ⟨hi, hc, hO⟩ := activation_of_ae_abs_le hb β
  simp only [bipartiteFreeEnergy_rademacherMeasure hi]
  exact tendsto_integral_perceptronFreeEnergy_of_exp_moment hθ he h1 h2 hc.measurable hO
    (.of_forall fun _ => hc.continuousAt) hα hM

/-- **Universality of the limit.** Under the conditions of
`tendsto_integral_abs_bipartiteFreeEnergy_sub_of_exp_moment`, the mean free energy per visible unit
converges to `v` if and only if it converges to `v` for Gaussian couplings. So each statement that
identifies the limit for Gaussian couplings holds for the law `ρ`. -/
theorem tendsto_integral_bipartiteFreeEnergy_iff_gaussian [NeZero μ] [IsFiniteMeasure μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hθ : 0 < θ) (he : Integrable (fun x => Real.exp (θ * |x|)) ρ)
    (h1 : ∫ x, x ∂ρ = 0) (h2 : ∫ x, x ^ 2 ∂ρ = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (v : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => ρ)) atTop (𝓝 v) ↔
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂patternLaw[M N, N]) atTop (𝓝 v) := by
  have h := tendsto_integral_bipartiteFreeEnergy_of_exp_moment (β := β) hb hθ he h1 h2 hα hM
  obtain ⟨-, hc, hO⟩ := activation_of_ae_abs_le hb β
  have hG := tendsto_integral_perceptronFreeEnergy hc.measurable hO hα hM
  simp only [← bipartiteFreeEnergy_rademacherMeasure (activation_of_ae_abs_le hb β).1] at hG
  exact ⟨fun h' => tendsto_nhds_unique h h' ▸ hG, fun h' => tendsto_nhds_unique hG h' ▸ h⟩

/-- **The annealed region of two layers of signs does not depend on the law of the couplings.** The
`x a i` are independent with the law `ρ`, with mean `0`, variance `1` and `𝔼 exp (θ |x|) < ∞` for
one `θ > 0`, and `M N / N → α` with `α ≥ 0`. The mean free energy per visible unit of two layers of
uniform signs converges to `α β² / 2` if and only if `α β⁴ ≤ 1`. -/
theorem tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff_of_exp_moment (hθ : 0 < θ)
    (he : Integrable (fun x => Real.exp (θ * |x|)) ρ) (h1 : ∫ x, x ∂ρ = 0)
    (h2 : ∫ x, x ^ 2 ∂ρ = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => rademacherMeasure) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => ρ)) atTop
          (𝓝 (α * (β ^ 2 / 2))) ↔ α * β ^ 4 ≤ 1 := by
  have hb : ∀ᵐ t ∂rademacherMeasure, |t| ≤ 1 :=
    ae_rademacherMeasure_mem_Icc.mono fun _ h => abs_le.2 h
  exact (tendsto_integral_bipartiteFreeEnergy_iff_gaussian hb hθ he h1 h2 hα hM _).trans
    (tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff hα hM)

end SpinGlasses
