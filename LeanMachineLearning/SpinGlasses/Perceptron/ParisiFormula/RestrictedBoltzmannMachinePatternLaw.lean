/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachine
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachineRandomUnits
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawExponentialMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationPatternLaw
import LeanMachineLearning.ForMathlib.Probability.Moments.CGFGaussianPoint
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature

/-!
# Restricted Boltzmann machines with couplings of a general law

The couplings of the random restricted Boltzmann machine are `β N^{-1/2} x a i`, where the `x a i`
are independent. Their laws may depend on the visible unit `i`. They have mean `0`, variance `1` and
a common bound for an exponential moment; random signs are an example. For bounded hidden units, the
activation of the equivalent Ising perceptron is Lipschitz. So the free energy per visible unit has
the same limit as for Gaussian couplings.

## Main results

* `SpinGlasses.tendsto_integral_abs_bipartiteFreeEnergy_sub_of_exp_moment`,
  `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_of_exp_moment`: the Parisi formula, in `L¹` and
  in mean.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_iff_gaussian`: the mean free energy converges to
  a number if and only if it does so for Gaussian couplings. This carries over the annealed region.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff_of_exp_moment`: for two
  layers of signs the annealed region is `α β⁴ ≤ 1` for all such laws of the couplings.
* `SpinGlasses.tendsto_bipartiteFreeEnergy_random_units_of_exp_moment`,
  `SpinGlasses.tendsto_bipartiteFreeEnergy_bias_of_exp_moment`: the Parisi formula for hidden units
  with random laws and for random biases.

## References

* A. Barra, G. Genovese, F. Guerra, *Equilibrium statistical mechanics of bipartite spin systems*,
  2011, arXiv:1012.1261 (Gaussian couplings).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function
open TauCeti.Probability (rademacherMeasure)

namespace SpinGlasses

variable {μ : Measure ℝ} {ρ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (ρ N a i)]
  {α β B θ κ : ℝ} {M : ℕ → ℕ}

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
visible units are `N` uniform signs, the `M N` hidden units have the finite law `μ ≠ 0` on `[-B,
B]`, and the couplings are `β N^{-1/2} x a i`. The `x a i` are independent, and `x a i` has the law
`ρ N a i` with mean `0`, variance `1` and `𝔼 exp (θ |x|) ≤ κ` for one `θ > 0`. If `M N / N → α` with
`α ≥ 0`, then the free energy per visible unit converges in `L¹` to the same value as for Gaussian
couplings. -/
theorem tendsto_integral_abs_bipartiteFreeEnergy_sub_of_exp_moment [NeZero μ] [IsFiniteMeasure μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂ρ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) - perceptronParisiValue (fun y => cgf id μ (β * y)) α|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop (𝓝 0) := by
  obtain ⟨hi, hc, hO⟩ := activation_of_ae_abs_le hb β
  simp only [bipartiteFreeEnergy_rademacherMeasure hi]
  exact tendsto_integral_abs_perceptronFreeEnergy_sub_of_exp_moment hθ he hκ h1 h2 hc.measurable hO
    (.of_forall fun _ => hc.continuousAt) hα hM

/-- **The mean free energy with couplings of a general law** converges to the variational value,
under the conditions of `tendsto_integral_abs_bipartiteFreeEnergy_sub_of_exp_moment`. -/
theorem tendsto_integral_bipartiteFreeEnergy_of_exp_moment [NeZero μ] [IsFiniteMeasure μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂ρ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop
          (𝓝 (perceptronParisiValue (fun y => cgf id μ (β * y)) α)) := by
  obtain ⟨hi, hc, hO⟩ := activation_of_ae_abs_le hb β
  simp only [bipartiteFreeEnergy_rademacherMeasure hi]
  exact tendsto_integral_perceptronFreeEnergy_of_exp_moment hθ he hκ h1 h2 hc.measurable hO
    (.of_forall fun _ => hc.continuousAt) hα hM

/-- **Universality of the limit.** Under the conditions of
`tendsto_integral_abs_bipartiteFreeEnergy_sub_of_exp_moment`, the mean free energy per visible unit
converges to `v` if and only if it converges to `v` for Gaussian couplings. So each statement that
identifies the limit for Gaussian couplings holds for the laws `ρ N a i`. -/
theorem tendsto_integral_bipartiteFreeEnergy_iff_gaussian [NeZero μ] [IsFiniteMeasure μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂ρ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (v : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop (𝓝 v) ↔
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂patternLaw[M N, N]) atTop (𝓝 v) := by
  have h := tendsto_integral_bipartiteFreeEnergy_of_exp_moment (β := β) hb hθ he hκ h1 h2 hα hM
  obtain ⟨-, hc, hO⟩ := activation_of_ae_abs_le hb β
  have hG := tendsto_integral_perceptronFreeEnergy hc.measurable hO hα hM
  simp only [← bipartiteFreeEnergy_rademacherMeasure (activation_of_ae_abs_le hb β).1] at hG
  exact ⟨fun h' => tendsto_nhds_unique h h' ▸ hG, fun h' => tendsto_nhds_unique hG h' ▸ h⟩

/-- **The annealed region of two layers of signs does not depend on the law of the couplings.** The
`x a i` are independent, and `x a i` has the law `ρ N a i` with mean `0`, variance `1` and `𝔼 exp (θ
|x|) ≤ κ` for one `θ > 0`, and `M N / N → α` with `α ≥ 0`. The mean free energy per visible unit of
two layers of uniform signs converges to `α β² / 2` if and only if `α β⁴ ≤ 1`. -/
theorem tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff_of_exp_moment (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂ρ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => rademacherMeasure) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop
          (𝓝 (α * (β ^ 2 / 2))) ↔ α * β ^ 4 ≤ 1 := by
  have hb : ∀ᵐ t ∂rademacherMeasure, |t| ≤ 1 :=
    ae_rademacherMeasure_mem_Icc.mono fun _ h => abs_le.2 h
  exact (tendsto_integral_bipartiteFreeEnergy_iff_gaussian hb hθ he hκ h1 h2 hα hM _).trans
    (tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff hα hM)

/-! ### Hidden units with random laws -/

/-- **Hidden units with random laws and couplings of a general law.** The visible units are `N`
uniform signs. The hidden units have independent types `θ` with the law `ν`, and the law of a unit
of the type `θ` is a finite measure `μ θ ≠ 0`, which lies on `[-B, B]` for almost every `θ`. The
couplings are `β N^{-1/2} x a i`, where the `x a i` are independent, and `x a i` has the law `ρ N a
i` with mean `0`, variance `1` and `𝔼 exp (t |x|) ≤ κ` for one `t > 0`. The activation `log ∫ exp (β
y h) dμ θ (h)` is jointly measurable, and the logarithm of the mass of `μ θ` is integrable over `θ`.
If `M N / N → α` with `α ≥ 0`, then the free energy per visible unit converges, in `L¹` and in mean,
to the same value as for Gaussian couplings. -/
theorem tendsto_bipartiteFreeEnergy_random_units_of_exp_moment {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {μ : Θ → Measure ℝ} [∀ θ, IsFiniteMeasure (μ θ)]
    [∀ θ, NeZero (μ θ)] (hb : ∀ᵐ θ ∂ν, ∀ᵐ h ∂μ θ, |h| ≤ B)
    (hμ : Measurable (uncurry fun θ y => cgf id (μ θ) (β * y)))
    (hm : Integrable (fun θ => Real.log ((μ θ).real Set.univ)) ν) {t : ℝ} (ht : 0 < t)
    (he : ∀ N a i, Integrable (fun x => Real.exp (t * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (t * |x|) ∂ρ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ (x a).1) ((β / √N) • Matrix.of fun a => (x a).2) -
          randomPerceptronParisiValue ν (fun θ y => cgf id (μ θ) (β * y)) α|
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (ρ N a)))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ (x a).1) ((β / √N) • Matrix.of fun a => (x a).2)
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (ρ N a)))) atTop
        (𝓝 (randomPerceptronParisiValue ν (fun θ y => cgf id (μ θ) (β * y)) α)) := by
  have hlin : ∀ᵐ θ ∂ν, ∀ y, |cgf id (μ θ) (β * y)| ≤
      |Real.log ((μ θ).real Set.univ)| + |β| * B * |y| := hb.mono fun θ hθ y => by
    have h := abs_log_integral_exp_sub_log_measureReal_le (μ := μ θ) (f := fun h => β * y * h)
      (C := |β| * B * |y|) (by fun_prop) (hθ.mono fun h hh => by
        rw [abs_mul, abs_mul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (abs_nonneg β))
          (abs_nonneg y))
    simp only [cgf, mgf, id_eq]
    linarith only [h, abs_sub_abs_le_abs_sub (Real.log (∫ h, Real.exp (β * y * h) ∂μ θ))
      (Real.log ((μ θ).real Set.univ))]
  have h := tendsto_isingPatternFreeEnergy_of_exp_moment ht he hκ h1 h2 hμ hm.abs hlin
    (hb.mono fun θ hθ => .of_forall fun y =>
      (activation_of_ae_abs_le hθ β).2.1.continuousAt) hα hM
  have e (N : ℕ) := ae_bipartiteFreeEnergy_eq_isingPatternFreeEnergy (ν := ν) (μ := μ) (β := β)
    (hb.mono fun θ hθ => (activation_of_ae_abs_le hθ β).1) fun a : Fin (M N) =>
      Measure.pi (ρ N a)
  exact ⟨h.1.congr fun N => integral_congr_ae ((e N).mono fun x hx => by simp only [hx]),
    h.2.congr fun N => congrArg _ (integral_congr_ae ((e N).mono fun _ hx => hx.symm))⟩

/-- **Random biases and couplings of a general law.** In the situation of
`tendsto_bipartiteFreeEnergy_random_units_of_exp_moment`, let the hidden units have independent
biases `b` with the law `ν`: the law of a hidden unit with the bias `b` has the density `exp (b h)`
with respect to a finite measure `μ ≠ 0` on `[-B, B]`. The only condition on the bias is
`𝔼 |b| < ∞`. For uniform signs `h` the activation is `log cosh (b + β y)`. -/
theorem tendsto_bipartiteFreeEnergy_bias_of_exp_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NeZero μ] [IsFiniteMeasure μ] (hb : ∀ᵐ h ∂μ, |h| ≤ B) (hν : Integrable id ν) {t : ℝ}
    (ht : 0 < t) (he : ∀ N a i, Integrable (fun x => Real.exp (t * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (t * |x|) ∂ρ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ.withDensity fun h => ENNReal.ofReal (Real.exp ((x a).1 * h)))
          ((β / √N) • Matrix.of fun a => (x a).2) -
          randomPerceptronParisiValue ν (fun b y => cgf id μ (b + β * y)) α|
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (ρ N a)))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ.withDensity fun h => ENNReal.ofReal (Real.exp ((x a).1 * h)))
          ((β / √N) • Matrix.of fun a => (x a).2)
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (ρ N a)))) atTop
        (𝓝 (randomPerceptronParisiValue ν (fun b y => cgf id μ (b + β * y)) α)) := by
  have hall := integrable_log_integral_exp_bias_of_abs_le hb hν 0
  have hexp (b : ℝ) : Integrable (fun h => Real.exp (b * h)) μ := by simpa using hall.1 b
  have _ (b : ℝ) := neZero_withDensity_exp (μ := μ) (measurable_const_mul b)
  have _ (b : ℝ) : IsFiniteMeasure (μ.withDensity fun h => ENNReal.ofReal (Real.exp (b * h))) :=
    isFiniteMeasure_withDensity_ofReal (hexp b).2
  have e := fun b y => (integrable_and_cgf_withDensity_exp_mul (μ := μ) b y).2
  have e0 (b : ℝ) := e b 0
  simp only [cgf_zero', add_zero] at e0
  have h := tendsto_bipartiteFreeEnergy_random_units_of_exp_moment (α := α) (β := β) (B := B)
    (ν := ν) (μ := fun b => μ.withDensity fun h => ENNReal.ofReal (Real.exp (b * h)))
    (.of_forall fun b => (withDensity_absolutelyContinuous μ _).ae_le hb)
    (by simp only [e]; exact (measurable_cgf aemeasurable_id).comp (by fun_prop))
    (by simp only [e0]; exact hall.2.2) ht he hκ h1 h2 hα hM
  simpa only [e] using h

end SpinGlasses
