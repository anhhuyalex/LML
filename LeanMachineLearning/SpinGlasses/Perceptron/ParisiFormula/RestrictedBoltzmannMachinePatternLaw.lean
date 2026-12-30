/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SubGaussianPatternLaw
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Probability.Moments.Convex
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachine
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachineRandomUnits
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawExponentialMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.CGFGaussianPoint
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.Basic

/-!
# Restricted Boltzmann machines with couplings of a general law

The couplings of the random restricted Boltzmann machine are `β N^{-1/2} x a i`, where the `x a i`
are independent. Their laws may depend on the visible unit `i`. They have mean `0`, variance `1` and
a common bound for an exponential moment; random signs are an example. For bounded hidden units, the
activation of the equivalent Ising perceptron is Lipschitz. So the free energy per visible unit has
the same limit as for Gaussian couplings.

## Main results

* `SpinGlasses.tendsto_bipartiteFreeEnergy_of_exp_moment`: the Parisi formula for bounded hidden
  units, in `L¹` and in mean.
* `SpinGlasses.tendsto_bipartiteFreeEnergy_of_hasSubgaussianMGF`: the Parisi formula for unbounded
  hidden units and sub-Gaussian couplings.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_iff_gaussian`: the mean free energy converges to
  a number if and only if it does so for Gaussian couplings. This carries over the annealed region.
* `SpinGlasses.tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff_of_exp_moment`: for two
  layers of signs the annealed region is `α β⁴ ≤ 1` for all such laws of the couplings.
* `SpinGlasses.tendsto_bipartiteFreeEnergy_random_units_of_exp_moment`,
  `SpinGlasses.tendsto_bipartiteFreeEnergy_bias_of_exp_moment`: the Parisi formula for hidden units
  with random laws and for random biases.
* `SpinGlasses.tendsto_bipartiteFreeEnergy_random_units_of_hasSubgaussianMGF`,
  `SpinGlasses.tendsto_bipartiteFreeEnergy_bias_of_hasSubgaussianMGF`: the same for unbounded hidden
  units and sub-Gaussian couplings.

## References

* A. Barra, G. Genovese, F. Guerra, *Equilibrium statistical mechanics of bipartite spin systems*,
  2011, arXiv:1012.1261 (Gaussian couplings).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Function
open scoped NNReal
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
`α ≥ 0`, then the free energy per visible unit converges, in `L¹` and in mean, to the same value as
for Gaussian couplings. -/
theorem tendsto_bipartiteFreeEnergy_of_exp_moment [NeZero μ] [IsFiniteMeasure μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂ρ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) - perceptronParisiValue (fun y => cgf id μ (β * y)) α|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop
          (𝓝 (perceptronParisiValue (fun y => cgf id μ (β * y)) α)) := by
  obtain ⟨hi, hc, hO⟩ := activation_of_ae_abs_le hb β
  simp only [bipartiteFreeEnergy_rademacherMeasure hi]
  exact tendsto_perceptronFreeEnergy_of_exp_moment hθ he hκ h1 h2 hc.measurable hO
    (.of_forall fun _ => hc.continuousAt) hM

/-- If `exp (y t)` is `μ`-integrable for all `y` and `log ∫ exp (y t) dμ(t) ≤ A + w y² / 2`, then
this logarithm is a continuous function of `y`, and by convexity it has a quadratic lower bound. -/
private theorem continuous_cgf_and_abs_cgf_le
    (hi : ∀ y, Integrable (fun t => Real.exp (y * t)) μ) {A w : ℝ}
    (hw : ∀ y, cgf id μ y ≤ A + w / 2 * y ^ 2) :
    Continuous (cgf id μ) ∧
      ∀ y, |cgf id μ y| ≤ 2 * |cgf id μ 0| + |A| + |w| / 2 * y ^ 2 := by
  have hu : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall hi
  have hcv : ConvexOn ℝ Set.univ (cgf id μ) := hu ▸ TauCeti.convexOn_cgf
  refine ⟨continuousOn_univ.1 (hcv.continuousOn isOpen_univ), fun y => ?_⟩
  have h := hcv.2 (Set.mem_univ y) (Set.mem_univ (-y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 := hw y
  have h2 := hw (-y)
  have h3 : w / 2 * y ^ 2 ≤ |w| / 2 * y ^ 2 := by
    gcongr
    exact le_abs_self w
  simp only [smul_eq_mul, mul_neg, add_neg_cancel, neg_sq] at h h2
  rw [abs_le]
  constructor <;> linarith [le_abs_self A, neg_abs_le (cgf id μ 0), abs_nonneg (cgf id μ 0)]

/-- **The Parisi formula for restricted Boltzmann machines with unbounded hidden units and
sub-Gaussian couplings.** The visible units are `N` uniform signs, and the `M N` hidden units have
the law `μ ≠ 0`, where `exp (y t)` is `μ`-integrable for all `y` and
`log ∫ exp (y t) dμ(t) ≤ A + w y² / 2`. The couplings are `β N^{-1/2} x a i`, where the `x a i` are
independent, and `x a i` has the law `ρ N a i` with variance `1`, which is sub-Gaussian with the
parameter `v`. If `v w β² < 1` and `M N / N → α`, then the free energy per visible unit converges,
in `L¹` and in mean, to the same value as for Gaussian couplings. For a probability measure `μ` that
is sub-Gaussian with the parameter `w`, the bound holds with `A = 0`. -/
theorem tendsto_bipartiteFreeEnergy_of_hasSubgaussianMGF [NeZero μ] [SigmaFinite μ]
    (hi : ∀ y, Integrable (fun t => Real.exp (y * t)) μ) {A w : ℝ}
    (hw : ∀ y, cgf id μ y ≤ A + w / 2 * y ^ 2) {v : ℝ≥0}
    (hρ : ∀ N a i, HasSubgaussianMGF id v (ρ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1)
    (hβ : v * (w * β ^ 2) < 1) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ)
      ((β / √N) • Matrix.of x) - perceptronParisiValue (fun y => cgf id μ (β * y)) α|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop
          (𝓝 (perceptronParisiValue (fun y => cgf id μ (β * y)) α)) := by
  have hl := continuous_cgf_and_abs_cgf_le hi hw
  have hc := hl.1
  simp only [bipartiteFreeEnergy_rademacherMeasure fun y => hi (β * y)]
  refine tendsto_perceptronFreeEnergy_of_isBigO_sq hρ h2 (by fun_prop)
    (.of_forall fun x => by fun_prop) hβ (fun x => (hw (β * x)).trans_eq (by ring))
      (Asymptotics.isBigO_top.2 ⟨2 * |cgf id μ 0| + |A| + |w| / 2 * β ^ 2, fun x => ?_⟩) hM
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have h6 : 0 ≤ (2 * |cgf id μ 0| + |A|) * x ^ 2 := by positivity
  have h7 : 0 ≤ |w| / 2 * β ^ 2 := by positivity
  linarith [hl.2 (β * x)]

/-- **Universality of the limit.** Under the conditions of
`tendsto_bipartiteFreeEnergy_of_exp_moment`, the mean free energy per visible unit
converges to `v` if and only if it converges to `v` for Gaussian couplings. So each statement that
identifies the limit for Gaussian couplings holds for the laws `ρ N a i`. -/
theorem tendsto_integral_bipartiteFreeEnergy_iff_gaussian [NeZero μ] [IsFiniteMeasure μ]
    (hb : ∀ᵐ t ∂μ, |t| ≤ B) (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂ρ N a i ≤ κ)
    (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (v : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop (𝓝 v) ↔
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => μ) ((β / √N) • Matrix.of x)
        ∂patternLaw[M N, N]) atTop (𝓝 v) := by
  have h := (tendsto_bipartiteFreeEnergy_of_exp_moment (β := β) hb hθ he hκ h1 h2 hM).2
  obtain ⟨-, hc, hO⟩ := activation_of_ae_abs_le hb β
  have hG := tendsto_integral_perceptronFreeEnergy hc.measurable hO hM
  simp only [← bipartiteFreeEnergy_rademacherMeasure (activation_of_ae_abs_le hb β).1] at hG
  exact ⟨fun h' => tendsto_nhds_unique h h' ▸ hG, fun h' => tendsto_nhds_unique hG h' ▸ h⟩

/-- **The annealed region of two layers of signs does not depend on the law of the couplings.** The
`x a i` are independent, and `x a i` has the law `ρ N a i` with mean `0`, variance `1` and `𝔼 exp (θ
|x|) ≤ κ` for one `θ > 0`, and `M N / N → α` with `α ≥ 0`. The mean free energy per visible unit of
two layers of uniform signs converges to `α β² / 2` if and only if `α β⁴ ≤ 1`. -/
theorem tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff_of_exp_moment (hθ : 0 < θ)
    (he : ∀ N a i, Integrable (fun x => Real.exp (θ * |x|)) (ρ N a i))
    (hκ : ∀ N a i, ∫ x, Real.exp (θ * |x|) ∂ρ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂ρ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy
      (fun _ => rademacherMeasure) (fun _ => rademacherMeasure) ((β / √N) • Matrix.of x)
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (ρ N a))) atTop
          (𝓝 (α * (β ^ 2 / 2))) ↔ α * β ^ 4 ≤ 1 := by
  have hb : ∀ᵐ t ∂rademacherMeasure, |t| ≤ 1 :=
    TauCeti.Probability.ae_mem_Icc_rademacherMeasure.mono fun _ h => abs_le.2 h
  exact (tendsto_integral_bipartiteFreeEnergy_iff_gaussian hb hθ he hκ h1 h2 hM _).trans
    (tendsto_integral_bipartiteFreeEnergy_rademacherMeasure_iff hM)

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
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1)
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
      (activation_of_ae_abs_le hθ β).2.1.continuousAt) hM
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
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1)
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
    (by simp only [e0]; exact hall.2.2) ht he hκ h1 h2 hM
  simpa only [e] using h

/-- **Unbounded hidden units with random laws and sub-Gaussian couplings.** The visible units are
`N` uniform signs. The hidden units have independent types `θ` with the law `ν`, and the law of a
unit of the type `θ` is a σ-finite measure `μ θ ≠ 0`. For almost every `θ` the function `exp (y h)`
is `μ θ`-integrable for all `y`, and `log ∫ exp (y h) dμ θ (h) ≤ k θ + w y² / 2`, where `k` and the
logarithm of the mass of `μ θ` are integrable over `θ`. The couplings are `β N^{-1/2} x a i`, where
the `x a i` are independent, and `x a i` has the law `ρ N a i` with variance `1`, which is
sub-Gaussian with the parameter `v`. If `v w β² < 1` and `M N / N → α`, then the free energy per
visible unit converges, in `L¹` and in mean, to the same value as for Gaussian couplings. -/
theorem tendsto_bipartiteFreeEnergy_random_units_of_hasSubgaussianMGF {Θ : Type*}
    [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {μ : Θ → Measure ℝ}
    [∀ θ, SigmaFinite (μ θ)] [∀ θ, NeZero (μ θ)] {k : Θ → ℝ} {w : ℝ}
    (hi : ∀ᵐ θ ∂ν, ∀ y, Integrable (fun h => Real.exp (y * h)) (μ θ))
    (hμ : Measurable (uncurry fun θ y => cgf id (μ θ) (β * y))) (hk : Integrable k ν)
    (hw : ∀ᵐ θ ∂ν, ∀ y, cgf id (μ θ) y ≤ k θ + w / 2 * y ^ 2)
    (hm : Integrable (fun θ => Real.log ((μ θ).real Set.univ)) ν) {v : ℝ≥0}
    (hρ : ∀ N a i, HasSubgaussianMGF id v (ρ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1)
    (hβ : v * (w * β ^ 2) < 1) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ (x a).1) ((β / √N) • Matrix.of fun a => (x a).2) -
          randomPerceptronParisiValue ν (fun θ y => cgf id (μ θ) (β * y)) α|
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (ρ N a)))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, bipartiteFreeEnergy (fun _ => rademacherMeasure)
        (fun a => μ (x a).1) ((β / √N) • Matrix.of fun a => (x a).2)
      ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (ρ N a)))) atTop
        (𝓝 (randomPerceptronParisiValue ν (fun θ y => cgf id (μ θ) (β * y)) α)) := by
  have hl := (hi.and hw).mono fun θ h => continuous_cgf_and_abs_cgf_le h.1 h.2
  have h := tendsto_isingPatternFreeEnergy_of_abs_le_sq (b := w * β ^ 2) (L := |w| / 2 * β ^ 2)
    (k := fun θ => 2 * |Real.log ((μ θ).real Set.univ)| + |k θ|) hρ h2 hμ
    ((hm.abs.const_mul 2).add hk.abs) (hl.mono fun θ h => .of_forall fun y =>
      (h.1.comp (continuous_const_mul β)).continuousAt) hβ
    (hw.mono fun θ h y => (h (β * y)).trans ?_)
    (hl.mono fun θ h y => ((h.2 (β * y)).trans_eq (by rw [cgf_zero']; ring))) hM
  · have e (N : ℕ) := ae_bipartiteFreeEnergy_eq_isingPatternFreeEnergy (ν := ν) (μ := μ) (β := β)
      (hi.mono fun θ h y => h (β * y)) fun a : Fin (M N) => Measure.pi (ρ N a)
    exact ⟨h.1.congr fun N => integral_congr_ae ((e N).mono fun x hx => by simp only [hx]),
      h.2.congr fun N => congrArg _ (integral_congr_ae ((e N).mono fun _ hx => hx.symm))⟩
  · have h3 : w / 2 * (β * y) ^ 2 = w * β ^ 2 / 2 * y ^ 2 := by ring
    linarith [le_abs_self (k θ), abs_nonneg (Real.log ((μ θ).real Set.univ))]

/-- **Random biases, unbounded hidden units and sub-Gaussian couplings.** The hidden units have
independent biases `b` with the law `ν`, where `𝔼 b² < ∞`: the law of a hidden unit with the bias
`b` has the density `exp (b h)` with respect to a σ-finite measure `μ ≠ 0`. Let `exp (y h)` be
`μ`-integrable for all `y`, and `log ∫ exp (y h) dμ(h) ≤ A + w y² / 2` with `w ≥ 0`. The couplings
are as in `tendsto_bipartiteFreeEnergy_random_units_of_hasSubgaussianMGF`. If `v w β² < 1` and
`M N / N → α`, then the free energy per visible unit converges, in `L¹` and in mean, to the same
value as for Gaussian couplings. -/
theorem tendsto_bipartiteFreeEnergy_bias_of_hasSubgaussianMGF {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NeZero μ] [SigmaFinite μ]
    (hi : ∀ y, Integrable (fun h => Real.exp (y * h)) μ) {A : ℝ} {w : ℝ≥0}
    (hw : ∀ y, cgf id μ y ≤ A + w / 2 * y ^ 2) (hν : MemLp id 2 ν) {v : ℝ≥0}
    (hρ : ∀ N a i, HasSubgaussianMGF id v (ρ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂ρ N a i = 1)
    (hβ : v * (w * β ^ 2) < 1) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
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
  have _ (b : ℝ) := neZero_withDensity_exp (μ := μ) (measurable_const_mul b)
  have e := fun b y => (integrable_and_cgf_withDensity_exp_mul (μ := μ) b y)
  have e0 (b : ℝ) := (e b 0).2
  simp only [cgf_zero', add_zero] at e0
  have hl := continuous_cgf_and_abs_cgf_le hi hw
  have hsq : Integrable (fun b : ℝ => b ^ 2) ν := hν.integrable_sq
  -- a constant `c > 1` such that the bound with `c w` in place of `w` is still allowed
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℝ, v * (c * w * β ^ 2) < 1 ∧ 1 < c := by
    have h1 : Tendsto (fun c : ℝ => v * (c * w * β ^ 2)) (𝓝 1) (𝓝 (v * (w * β ^ 2))) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    exact ((h1.eventually_lt_const hβ).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
  have hc0 : 0 < c - 1 := sub_pos.2 hc1
  have h := tendsto_bipartiteFreeEnergy_random_units_of_hasSubgaussianMGF (α := α) (β := β)
    (ν := ν) (μ := fun b => μ.withDensity fun h => ENNReal.ofReal (Real.exp (b * h)))
    (k := fun b => A + w / 2 * (c / (c - 1)) * b ^ 2) (w := c * w)
    (.of_forall fun b y => (e b y).1.2 (hi _)) ?_
    ((integrable_const A).add (hsq.const_mul _)) (.of_forall fun b y => ?_) ?_ hρ h2 hc hM
  · simpa only [(e _ _).2] using h
  · simp only [(e _ _).2]
    exact (measurable_cgf aemeasurable_id).comp (by fun_prop)
  · rw [(e b y).2]
    refine (hw _).trans ?_
    have h3 : (b + y) ^ 2 ≤ c / (c - 1) * b ^ 2 + c * y ^ 2 := by
      rw [← sub_nonneg, show c / (c - 1) * b ^ 2 + c * y ^ 2 - (b + y) ^ 2 =
        (b - (c - 1) * y) ^ 2 / (c - 1) by field_simp; ring]
      positivity
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (w : ℝ) / 2)
    linarith
  · simp only [e0]
    exact ((integrable_const _).add (hsq.const_mul _)).mono'
      hl.1.aestronglyMeasurable (.of_forall hl.2)

end SpinGlasses
