/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.IndependentLinearForms
import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudLogPartition
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIncrement
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIndependentTerms
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathApproximation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.GaussianFields
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Poisson.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The free energy of the Ising perceptron with finitely many spins

The Ising perceptron has the spins `σ` in `{-1, 1}^N` and `M` patterns `x a` in `ℝ^N`. Its free
energy is `F = log 2^{-N} ∑ σ, exp (∑ a, f (N^{-1/2} σ · x a))`
(`SpinGlasses.perceptronFreeEnergy`). The patterns are independent standard Gaussian vectors. This
file has the estimates for fixed `N` and `M` that do not use any information on the Gibbs measure.

## Main results

* `SpinGlasses.integral_perceptronFreeEnergy_mem_Icc`: `M 𝔼 f(G) ≤ 𝔼 F ≤ M log 𝔼 exp f(G)`.
* `SpinGlasses.abs_isingPatternFreeEnergy_succ_sub_le`: one more pattern changes `F` by at most
  `sup |U|`.
* `SpinGlasses.abs_integral_poissonMeasure_log_sum_mul_exp_sub_le`: with a Poisson number of
  patterns of mean `r`, the mean free energy is within `sup |U| (√r + |r - m|)` of the mean free
  energy with `m` patterns, for patterns with any joint law and any positive weights of the spins.
* `SpinGlasses.hasDerivAt_integral_poissonMeasure_isingPatternFreeEnergy`: its derivative in `r` is
  the mean increment from one more pattern.
* `SpinGlasses.variance_isingPatternFreeEnergy_le`,
  `SpinGlasses.variance_perceptronFreeEnergy_le`: `Var F ≤ M 𝔼 exp |f(G)|`. The function `f` need
  not be bounded. With `M = O(N)`, the variance of `F / N` is `O(1 / N)`.
* `SpinGlasses.memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le`: `Var F ≤ K² M` if
  `|U| ≤ K`.
* `SpinGlasses.tendsto_integral_sq_isingPatternFreeEnergy_sub_of_tendsto_integral`,
  `SpinGlasses.tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le`: if the mean free energy
  per spin converges, then the free energy per spin converges in mean square and in `L¹`. The law of
  the patterns and the energies are arbitrary.
* `SpinGlasses.exists_contDiff_forall_abs_perceptronFreeEnergy_sub_le`: for every measurable `f` of
  linear growth and every `ε > 0` there is one smooth function `g` with compact support such that
  the mean free energies differ by at most `ε M` for all `N` and `M`, and such that the values of
  the variational formula differ by at most `α ε` for all `α ≥ 0`.
* `SpinGlasses.exists_parameters_forall_isGhirlandaGuerraOverlapLaw_perceptron`: the perturbed
  perceptron has parameters for which every weak limit of the laws of the overlap array satisfies
  the Ghirlanda–Guerra identities, for every measurable `f` with `𝔼 exp |f(G)| < ∞`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Eq. (2.1), Sections 4, 5.2
  and 8.1, Lemma 5.3.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped Matrix ContDiff

namespace SpinGlasses

open scoped IsingPerturbation

/-- The standard Gaussian law of `M` patterns in `ℝ^N`. -/
scoped notation "patternLaw[" M ", " N "]" =>
  Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1

/-- The field `N^{-1/2} σ · x` of a pattern `x` at the configuration `σ`. -/
scoped notation "patternField[" N ", " σ ", " x "]" =>
  (fun i : Fin N => (√((N : ℕ) : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ x

/-- **The free energy of `N` Ising spins with independent terms**: the patterns `x a` are points of
any space `𝒳`, a pattern `y` contributes the energy `U σ y` to the configuration `σ`, and the free
energy is `log 2^{-N} ∑ σ, exp (∑ a, U σ (x a))`. For the perceptron, `U σ y = f (N^{-1/2} σ · y)`.
If each pattern has its own random activation function, then a point of `𝒳` is a pair `(θ, y)` and
`U σ (θ, y) = f θ (N^{-1/2} σ · y)`. -/
noncomputable def isingPatternFreeEnergy {𝒳 : Type*} {N M : ℕ} (U : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (x : Fin M → 𝒳) : ℝ :=
  Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, U σ (x a)))

/-- **The free energy of the Ising perceptron** with the activation function `f` and the patterns
`x a`: `log 2^{-N} ∑ σ, exp (∑ a, f (N^{-1/2} σ · x a))`. The pressure of the paper is this number
divided by `N`. -/
noncomputable def perceptronFreeEnergy (f : ℝ → ℝ) {N M : ℕ} (x : Fin M → Fin N → ℝ) : ℝ :=
  Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a]))

variable {f g : ℝ → ℝ} {N M : ℕ} {α ε : ℝ} {𝒳 : Type*} {U : (Fin N → ℤˣ) → 𝒳 → ℝ}

theorem isingPatternFreeEnergy_def (U : (Fin N → ℤˣ) → 𝒳 → ℝ) (x : Fin M → 𝒳) :
    isingPatternFreeEnergy U x =
      Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, U σ (x a))) := rfl

/-- The free energy with the weight `2^{-N}` as part of the energy. -/
theorem isingPatternFreeEnergy_eq_log_sum_exp (U : (Fin N → ℤˣ) → 𝒳 → ℝ) (x : Fin M → 𝒳) :
    isingPatternFreeEnergy U x =
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp (-Real.log (2 ^ N) + ∑ a, U σ (x a))) := by
  simp only [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 ^ N),
    ← Finset.mul_sum]
  exact isingPatternFreeEnergy_def U x

/-- The free energy is nondecreasing in the energies of the patterns. -/
theorem isingPatternFreeEnergy_mono {U V : (Fin N → ℤˣ) → 𝒳 → ℝ} {x : Fin M → 𝒳}
    (h : ∀ σ a, U σ (x a) ≤ V σ (x a)) :
    isingPatternFreeEnergy U x ≤ isingPatternFreeEnergy V x := by
  simp only [isingPatternFreeEnergy_eq_log_sum_exp]
  exact Finset.log_sum_exp_mono fun σ _ =>
    add_le_add_right (Finset.sum_le_sum fun a _ => h σ a) _

/-- **One configuration gives a lower bound:** the free energy is at least the energy of the
configuration `σ` minus `N log 2`. -/
theorem sum_sub_mul_log_two_le_isingPatternFreeEnergy (U : (Fin N → ℤˣ) → 𝒳 → ℝ) (x : Fin M → 𝒳)
    (σ : Fin N → ℤˣ) : ∑ a, U σ (x a) - N * Real.log 2 ≤ isingPatternFreeEnergy U x := by
  rw [isingPatternFreeEnergy_eq_log_sum_exp, ← Real.log_pow, sub_eq_neg_add]
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
    (Finset.single_le_sum (f := fun σ => Real.exp (-Real.log (2 ^ N) + ∑ a, U σ (x a)))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)))

/-- The free energy is a measurable function of the patterns. -/
@[fun_prop]
theorem measurable_isingPatternFreeEnergy [MeasurableSpace 𝒳] (hU : ∀ σ, Measurable (U σ)) :
    Measurable fun x : Fin M → 𝒳 => isingPatternFreeEnergy U x := by
  simp only [isingPatternFreeEnergy_def]
  fun_prop

/-- The perceptron is the case where a pattern is a vector `y` and its energy is
`f (N^{-1/2} σ · y)`. -/
theorem perceptronFreeEnergy_eq_isingPatternFreeEnergy (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    perceptronFreeEnergy f x = isingPatternFreeEnergy (fun σ y => f patternField[N, σ, y]) x := rfl

theorem perceptronFreeEnergy_def (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) : perceptronFreeEnergy f x =
    Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a])) := rfl

/-- The free energy with the weight `2^{-N}` as part of the energy. -/
theorem perceptronFreeEnergy_eq_log_sum_exp (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    perceptronFreeEnergy f x = Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (-Real.log (2 ^ N) + ∑ a, f patternField[N, σ, x a])) :=
  isingPatternFreeEnergy_eq_log_sum_exp (fun σ y => f patternField[N, σ, y]) x

/-- The pressure for the sum over the spins is the free energy for the uniform mean plus
`N log 2`. -/
theorem log_sum_exp_eq_perceptronFreeEnergy_add {N M : ℕ} (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f ((√(N : ℝ))⁻¹ * ∑ i, x a i * ((σ i : ℤ) : ℝ)))) =
      perceptronFreeEnergy f x + N * Real.log 2 := by
  simp only [inv_sqrt_mul_sum_eq_patternField]
  rw [perceptronFreeEnergy_def, Real.log_mul (by positivity)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_inv,
    Real.log_pow]
  ring

/-- The field of a standard Gaussian pattern is a standard Gaussian variable. -/
theorem measurePreserving_patternField (hN : N ≠ 0) (σ : Fin N → ℤˣ) :
    MeasurePreserving (fun x : Fin N → ℝ => patternField[N, σ, x])
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, map_dotProduct_pi_gaussianReal_of_dotProduct_self ?_⟩
  have h : ∀ i, (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ) * ((√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) = (N : ℝ)⁻¹ :=
    fun i => by
      have h1 : ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = 1 := by
        rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
      rw [mul_mul_mul_comm, h1, mul_one]
      rw [← mul_inv, Real.mul_self_sqrt N.cast_nonneg]
  simp [dotProduct, h, hN]

/-- The fields of all configurations in one standard Gaussian pattern are a Gaussian process. -/
theorem isGaussianProcess_patternField (N : ℕ) :
    IsGaussianProcess (fun (σ : Fin N → ℤˣ) (x : Fin N → ℝ) => patternField[N, σ, x])
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
  isGaussianProcess_dotProduct_pi_gaussianReal _

/-- The covariance of the fields of two configurations in one pattern is their overlap. -/
theorem integral_patternField_mul_patternField (σ σ' : Fin N → ℤˣ) :
    ∫ x, patternField[N, σ, x] * patternField[N, σ', x]
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) = overlap[N, σ, σ'] := by
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.sqrt_inv, mul_mul_mul_comm, Real.mul_self_sqrt (inv_nonneg.2 (Nat.cast_nonneg _))]

/-- The mean of a function of the field of a standard Gaussian pattern. -/
theorem integral_comp_patternField (hN : N ≠ 0) {F : ℝ → ℝ}
    (hF : AEStronglyMeasurable F (gaussianReal 0 1)) (σ : Fin N → ℤˣ) :
    ∫ x, F patternField[N, σ, x] ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      ∫ y, F y ∂gaussianReal 0 1 :=
  (measurePreserving_patternField hN σ).integral_comp_of_aestronglyMeasurable hF

/-- A function that is integrable for the Gaussian law is integrable along the field of a pattern.
-/
theorem integrable_comp_patternField (hN : N ≠ 0) {F : ℝ → ℝ}
    (hF : Integrable F (gaussianReal 0 1)) (σ : Fin N → ℤˣ) :
    Integrable (fun x => F patternField[N, σ, x]) (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
  (measurePreserving_patternField hN σ).integrable_comp_of_integrable hF

/-- The number `log ∑ exp h` for the weights `2^{-N}` is `0`. -/
private theorem log_sum_exp_neg_log_two_pow (N : ℕ) :
    Real.log (∑ _σ : Fin N → ℤˣ, Real.exp (-Real.log (2 ^ N))) = 0 := by
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  simp

/-- **The mean free energy lies between the mean and the annealed value**:
`M 𝔼 f(G) ≤ 𝔼 F ≤ M log 𝔼 exp f(G)`. -/
theorem integral_perceptronFreeEnergy_mem_Icc (hN : N ≠ 0) (hf : Integrable f (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (M : ℕ) :
    ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N] ∈
      Set.Icc (M * ∫ y, f y ∂gaussianReal 0 1)
        (M * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1)) := by
  have h := integral_log_sum_exp_comp_mem_Icc (ι := Fin M) (measurePreserving_patternField hN) hf
    hfe fun _ => -Real.log (2 ^ N)
  simpa only [← perceptronFreeEnergy_eq_log_sum_exp, log_sum_exp_neg_log_two_pow, zero_add,
    Fintype.card_fin] using h

/-- The free energy is a measurable function of the patterns. -/
@[fun_prop]
theorem measurable_perceptronFreeEnergy (hf : Measurable f) :
    Measurable fun x : Fin M → Fin N → ℝ => perceptronFreeEnergy f x :=
  measurable_isingPatternFreeEnergy (U := fun σ y => f patternField[N, σ, y]) fun _ => by fun_prop

/-- **The free energy of independent patterns is integrable,** if the energy of one pattern is
integrable for every configuration. The patterns may have different laws. -/
theorem integrable_isingPatternFreeEnergy [MeasurableSpace 𝒳] {ρ : Fin M → Measure 𝒳}
    [∀ a, IsProbabilityMeasure (ρ a)]
    (hU : ∀ a σ, Integrable (U σ) (ρ a)) :
    Integrable (fun x => isingPatternFreeEnergy U x) (Measure.pi ρ) := by
  simp only [isingPatternFreeEnergy_eq_log_sum_exp]
  exact integrable_log_sum_exp fun σ => (integrable_const _).add (integrable_finsetSum _
    fun a _ => (measurePreserving_eval ρ a).integrable_comp_of_integrable (hU a σ))

/-- The free energy with Gaussian patterns is integrable if `f(G)` is. -/
theorem integrable_perceptronFreeEnergy_of_integrable (hf : Integrable f (gaussianReal 0 1))
    (N M : ℕ) :
    Integrable (fun x => perceptronFreeEnergy f x) patternLaw[M, N] := by
  refine integrable_isingPatternFreeEnergy (U := fun σ y => f patternField[N, σ, y]) fun _ σ => ?_
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact integrable_comp_patternField hN hf σ

/-- The free energy of the first `M` patterns of a sequence of independent patterns has the same
mean as the free energy of `M` independent patterns. -/
theorem integral_isingPatternFreeEnergy_infinitePi [MeasurableSpace 𝒳] (ρ : Measure 𝒳)
    [IsProbabilityMeasure ρ] (M : ℕ) (hU : ∀ σ, Measurable (U σ)) :
    ∫ x, isingPatternFreeEnergy U (fun a : Fin M => x a) ∂(Measure.infinitePi fun _ : ℕ => ρ) =
      ∫ x, isingPatternFreeEnergy U x ∂(Measure.pi fun _ : Fin M => ρ) :=
  (Measure.measurePreserving_restrict_infinitePi ρ
    (Fin.val_injective (n := M))).integral_comp_of_aestronglyMeasurable
      (g := fun x => isingPatternFreeEnergy U x)
      (measurable_isingPatternFreeEnergy hU).aestronglyMeasurable

/-- The free energy of the first `M` patterns of a sequence of independent Gaussian patterns has the
same mean as the free energy of `M` independent Gaussian patterns. -/
theorem integral_perceptronFreeEnergy_infinitePi (M : ℕ) (hf : Measurable f) :
    ∫ x, perceptronFreeEnergy f (fun a : Fin M => x a)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N] :=
  integral_isingPatternFreeEnergy_infinitePi (U := fun σ y => f patternField[N, σ, y])
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) M fun _ => by fun_prop

/-- The energy of independent patterns is integrable, if the energy of one pattern is bounded. -/
theorem integrable_sum_pattern_of_abs_le [MeasurableSpace 𝒳] {ρ : Measure 𝒳}
    [IsProbabilityMeasure ρ] (hU : ∀ σ, Measurable (U σ)) {B : ℝ} (hB : ∀ σ y, |U σ y| ≤ B)
    (M : ℕ) (σ : Fin N → ℤˣ) :
    Integrable (fun x : Fin M → 𝒳 => ∑ a, U σ (x a)) (Measure.pi fun _ : Fin M => ρ) :=
  integrable_finsetSum _ fun a _ => .of_bound
    ((hU σ).comp (measurable_pi_apply a)).aestronglyMeasurable B (ae_of_all _ fun _ => hB _ _)

/-- The mean free energy without the weight `2^{-N}`. -/
theorem integral_isingPatternFreeEnergy_eq [MeasurableSpace 𝒳] {ρ : Measure 𝒳}
    [IsProbabilityMeasure ρ] (hU : ∀ σ, Measurable (U σ)) {B : ℝ} (hB : ∀ σ y, |U σ y| ≤ B)
    (M : ℕ) : ∫ x, isingPatternFreeEnergy U x ∂(Measure.pi fun _ : Fin M => ρ) =
      ∫ x, Real.log (∑ σ, Real.exp (∑ a, U σ (x a))) ∂(Measure.pi fun _ : Fin M => ρ) -
        N * Real.log 2 := by
  have hZ (x : Fin M → 𝒳) : ∑ σ, Real.exp (∑ a, U σ (x a)) ≠ 0 :=
    (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  simp only [isingPatternFreeEnergy_def, Real.log_mul (by positivity : ((2 : ℝ) ^ N)⁻¹ ≠ 0) (hZ _),
    Real.log_inv, Real.log_pow]
  rw [integral_add (integrable_const _) (integrable_log_sum_exp
    (integrable_sum_pattern_of_abs_le hU hB M)), integral_const, probReal_univ, one_smul]
  ring

/-- The energy of the patterns is integrable. -/
theorem integrable_sum_comp_patternField (M : ℕ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (σ : Fin N → ℤˣ) :
    Integrable (fun x : Fin M → Fin N → ℝ => ∑ a, f patternField[N, σ, x a]) patternLaw[M, N] :=
  integrable_sum_pattern_of_abs_le (U := fun σ x => f patternField[N, σ, x])
    (fun _ => hf.comp (by fun_prop)) (fun _ _ => hB _) M σ

/-- The mean free energy of the perceptron without the weight `2^{-N}`. -/
theorem integral_perceptronFreeEnergy_eq (M : ℕ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N] =
      ∫ x, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, f patternField[N, σ, x a]))
        ∂patternLaw[M, N] - N * Real.log 2 := by
  simpa only [isingPatternFreeEnergy_def, perceptronFreeEnergy_def] using
    integral_isingPatternFreeEnergy_eq (U := fun (σ : Fin N → ℤˣ) x => f patternField[N, σ, x])
      (ρ := Measure.pi fun _ : Fin N => gaussianReal 0 1) (fun _ => hf.comp (by fun_prop))
      (fun _ _ => hB _) M

/-- **The variance of the free energy** of `M` independent patterns is at most `M D`, if
`𝔼 exp |U σ y| ≤ D` for every pattern and every configuration `σ`. The laws of the patterns may be
different. With `M = O(N)` patterns, the pressure `F / N` has
a variance of the order `1 / N`, so it is close to its mean. -/
theorem variance_isingPatternFreeEnergy_le [MeasurableSpace 𝒳] {M : ℕ}
    {ρ : Fin M → Measure 𝒳} [∀ a, IsProbabilityMeasure (ρ a)] (hU : ∀ σ, Measurable (U σ))
    (hUe : ∀ a σ, Integrable (fun y => Real.exp |U σ y|) (ρ a)) {D : ℝ}
    (hD : ∀ a σ, ∫ y, Real.exp |U σ y| ∂ρ a ≤ D) :
    MemLp (fun x => isingPatternFreeEnergy U x) 2 (Measure.pi ρ) ∧
      Var[fun x => isingPatternFreeEnergy U x; Measure.pi ρ] ≤ M * D := by
  obtain ⟨h1, h2⟩ := integral_sq_log_sum_exp_sub_le (S := Fin N → ℤˣ) (μ := ρ)
    (g := fun _ => U) (fun _ => hU) hUe (C := fun _ => D) hD
    (fun _ => -Real.log (2 ^ N)) (φ := fun x => isingPatternFreeEnergy U x)
    (isingPatternFreeEnergy_eq_log_sum_exp U)
  refine ⟨h1, ?_⟩
  rw [variance_eq_integral h1.aestronglyMeasurable.aemeasurable]
  simpa using h2

/-- **The variance of the free energy for bounded energies.** If `|U σ y| ≤ K`, then the free energy
of `m` independent patterns of any laws is square integrable, and its variance is at most `K² m`. -/
theorem memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le [MeasurableSpace 𝒳]
    {m : ℕ} (ρ : Fin m → Measure 𝒳) [∀ a, IsProbabilityMeasure (ρ a)]
    (hU : ∀ σ, Measurable (U σ)) {K : ℝ} (hK : ∀ σ y, |U σ y| ≤ K) :
    MemLp (fun x => isingPatternFreeEnergy U x) 2 (Measure.pi ρ) ∧
      Var[fun x => isingPatternFreeEnergy U x; Measure.pi ρ] ≤ K ^ 2 * m := by
  have hm (σ : Fin N → ℤˣ) (a : Fin m) : MemLp (fun x : Fin m → 𝒳 => U σ (x a)) 2
      (Measure.pi ρ) :=
    .of_bound ((hU σ).comp (measurable_pi_apply a)).aestronglyMeasurable K
      (ae_of_all _ fun x => hK _ _)
  have h1 := memLp_two_log_sum_exp (μ := Measure.pi ρ) fun σ : Fin N → ℤˣ =>
    (memLp_const (-Real.log (2 ^ N))).add (memLp_finsetSum Finset.univ fun a _ => hm σ a)
  have h2 := variance_log_sum_exp_add_sum_le_of_abs_le (μ := ρ)
    (g := fun _ => U) (fun _ => hU) (fun _ => hK) fun _ => -Real.log (2 ^ N)
  rw [Fintype.card_fin] at h2
  have e := funext (isingPatternFreeEnergy_eq_log_sum_exp (M := m) U)
  exact ⟨by rw [e]; exact h1, by rw [e]; exact h2⟩

/-- **The variance of the free energy of the perceptron** is at most `M 𝔼 exp |f(G)|`. -/
theorem variance_perceptronFreeEnergy_le (hN : N ≠ 0) (hf : Measurable f)
    (hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1)) (M : ℕ) :
    MemLp (fun x => perceptronFreeEnergy f x) 2 patternLaw[M, N] ∧
      Var[fun x => perceptronFreeEnergy f x; patternLaw[M, N]] ≤
        M * ∫ y, Real.exp |f y| ∂gaussianReal 0 1 :=
  variance_isingPatternFreeEnergy_le (U := fun σ y => f patternField[N, σ, y])
    (fun _ => hf.comp (by fun_prop)) (fun _ => integrable_comp_patternField hN hfe)
    (fun _ σ => (integral_comp_patternField hN hfe.aestronglyMeasurable σ).le)

/-! ### Convergence of the free energy per spin -/

section Convergence

variable {𝒳 : ℕ → Type*} [∀ N, MeasurableSpace (𝒳 N)] {M : ℕ → ℕ}
  {ρ : ∀ N, Fin (M N) → Measure (𝒳 N)} [∀ N a, IsProbabilityMeasure (ρ N a)]
  {U : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ} {α B : ℝ}

/-- **Convergence of the mean free energy implies convergence in mean square,** if the variance of
the free energy is at most `D` times the number of patterns. The pattern spaces, the laws of
the patterns and the energies `U N` may change with `N`, and `M N / N` converges. -/
theorem tendsto_integral_sq_isingPatternFreeEnergy_sub_of_tendsto_integral {D : ℝ}
    (hV : ∀ᶠ N in atTop, MemLp (fun x => isingPatternFreeEnergy (U N) x) 2
        (Measure.pi (ρ N)) ∧
      Var[fun x => isingPatternFreeEnergy (U N) x; Measure.pi (ρ N)] ≤ M N * D)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {P : ℝ}
    (hP : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy (U N) x
      ∂(Measure.pi (ρ N))) atTop (𝓝 P)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * isingPatternFreeEnergy (U N) x - P) ^ 2
      ∂(Measure.pi (ρ N))) atTop (𝓝 0) := by
  have hlim := (hM.mul tendsto_inv_atTop_nhds_zero_nat).mul_const D
  rw [mul_zero, zero_mul] at hlim
  refine tendsto_integral_sq_sub_of_tendsto_variance
    (hV.mono fun N h => h.1.const_mul (N : ℝ)⁻¹) (by simpa only [integral_const_mul] using hP)
    (squeeze_zero' (.of_forall fun N => variance_nonneg _ _) (hV.mono fun N h => ?_) hlim)
  rw [variance_const_mul]
  exact (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)).trans_eq (by ring)

/-- For bounded energies, convergence of the mean free energy implies convergence in mean
square. -/
theorem tendsto_integral_sq_isingPatternFreeEnergy_sub_of_abs_le
    (hU : ∀ N σ, Measurable (U N σ)) (hB : ∀ N σ y, |U N σ y| ≤ B)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {P : ℝ}
    (hP : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy (U N) x
      ∂(Measure.pi (ρ N))) atTop (𝓝 P)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * isingPatternFreeEnergy (U N) x - P) ^ 2
      ∂(Measure.pi (ρ N))) atTop (𝓝 0) :=
  tendsto_integral_sq_isingPatternFreeEnergy_sub_of_tendsto_integral (.of_forall fun N =>
    (memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le (ρ N) (hU N) (hB N)).imp_right
      fun h => h.trans_eq (mul_comm _ _)) hM hP

/-- For bounded energies, convergence of the mean free energy implies convergence in `L¹`. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le
    (hU : ∀ N σ, Measurable (U N σ)) (hB : ∀ N σ y, |U N σ y| ≤ B)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {P : ℝ}
    (hP : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy (U N) x
      ∂(Measure.pi (ρ N))) atTop (𝓝 P)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy (U N) x - P|
      ∂(Measure.pi (ρ N))) atTop (𝓝 0) :=
  tendsto_integral_abs_of_tendsto_integral_sq (.of_forall fun N =>
    ((memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le (ρ N) (hU N) (hB N)).1.const_mul
      _).sub (memLp_const _))
    (tendsto_integral_sq_isingPatternFreeEnergy_sub_of_abs_le hU hB hM hP)

end Convergence

/-! ### The number of patterns -/

/-- **One more pattern changes the free energy by at most `sup |U|`.** -/
theorem abs_isingPatternFreeEnergy_succ_sub_le {C : ℝ} (hC : ∀ σ y, |U σ y| ≤ C) {n : ℕ}
    (x : Fin (n + 1) → 𝒳) : |isingPatternFreeEnergy U x -
      isingPatternFreeEnergy U (fun a : Fin n => x a.castSucc)| ≤ C := by
  simp only [isingPatternFreeEnergy_eq_log_sum_exp, Fin.sum_univ_castSucc]
  have := abs_log_sum_exp_sub_le_of_forall
    (fun σ : Fin N → ℤˣ => -Real.log (2 ^ N) + ∑ a : Fin n,
      U σ (x a.castSucc))
    (fun σ => U σ (x (Fin.last n)))
    (fun _ => 0) (fun σ => by simpa using hC _ _)
  convert this using 6
  · ring
  · rw [zero_add]

section PoissonNumberOfPatterns

open scoped NNReal

variable {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSpace 𝒳]

omit [MeasurableSpace Ξ] [MeasurableSpace 𝒳] in
/-- The free energy of the first `n` patterns of a sequence, with the sum over the patterns written
over `range n`. This is the form of the general results on a Poisson number of terms in
`PoissonCloudLogPartition.lean`, with the base energy `-log 2^N`. -/
theorem isingPatternFreeEnergy_eq_log_sum_exp_sum_range (U : (Fin N → ℤˣ) → 𝒳 → ℝ) (n : ℕ)
    (x : ℕ → Ξ → 𝒳) (ξ : Ξ) :
    isingPatternFreeEnergy U (fun a : Fin n => x a ξ) = Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (-Real.log (2 ^ N) + ∑ j ∈ Finset.range n, U σ (x j ξ))) := by
  rw [isingPatternFreeEnergy_eq_log_sum_exp]
  refine congrArg Real.log (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Fin.sum_univ_eq_sum_range (fun j => U σ (x j ξ)) n]

variable (P : Measure Ξ) [IsProbabilityMeasure P] {x : ℕ → Ξ → 𝒳}

/-- **A Poisson number of patterns, for general weights of the spins** (OpenAI, Section 5.2). For
positive weights `m₀` of the spin configurations, patterns `x j` with any joint law and `|U| ≤ C`,
the mean of `log ∑ σ, m₀ σ exp (∑ a, U σ (x a))` with a Poisson number of patterns with mean `r` is
within `C (√r + |r - m|)` of its value with `m` patterns. With `r = α N` and `m = ⌊α N⌋`, the
pressures differ by `O(N^{-1/2})`. The free energy of the paper has the weights `2⁻ᴺ`. -/
theorem abs_integral_poissonMeasure_log_sum_mul_exp_sub_le {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : ∀ σ, 0 < m₀ σ) (hU : ∀ σ, Measurable (U σ)) {C : ℝ≥0} (hC : ∀ σ y, |U σ y| ≤ C)
    (hx : ∀ j, Measurable (x j)) (r : ℝ≥0) (m : ℕ) :
    |∫ n, ∫ ξ, Real.log (∑ σ, m₀ σ * Real.exp (∑ a : Fin n, U σ (x a ξ))) ∂P ∂poissonMeasure r -
        ∫ ξ, Real.log (∑ σ, m₀ σ * Real.exp (∑ a : Fin m, U σ (x a ξ))) ∂P| ≤
      C * (√r + |(r : ℝ) - m|) := by
  have heq (n : ℕ) (ξ : Ξ) (σ : Fin N → ℤˣ) : m₀ σ * Real.exp (∑ a : Fin n, U σ (x a ξ)) =
      Real.exp (Real.log (m₀ σ) + ∑ j ∈ Finset.range n, U σ (x j ξ)) := by
    rw [Real.exp_add, Real.exp_log (hm₀ σ), Fin.sum_univ_eq_sum_range fun j => U σ (x j ξ)]
  simp only [heq]
  exact abs_integral_poissonMeasure_log_sum_exp_add_sum_range_sub_le P
    (B := fun _ σ => Real.log (m₀ σ))
    (fun _ => aemeasurable_const) (fun j σ => ((hU σ).comp (hx j)).aemeasurable)
      (integrable_const _) (fun _ _ _ => hC _ _)
    r m

/-- **The Poissonization error per spin** (OpenAI, proof of Proposition 5.1), for general positive
weights `m₀` of the spin configurations. With `N > 0` spins, replacing the `M` patterns by a Poisson
number of patterns of mean `N α` changes the mean free energy per spin by at most
`C (√α / √N + |α - M / N|)`. -/
theorem abs_inv_mul_integral_poissonMeasure_log_sum_mul_exp_sub_le (hN : N ≠ 0)
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ σ, 0 < m₀ σ) (hU : ∀ σ, Measurable (U σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |U σ y| ≤ C) (hx : ∀ j, Measurable (x j)) (hα : 0 ≤ α) (M : ℕ) :
    |(N : ℝ)⁻¹ * (∫ ξ, Real.log (∑ σ, m₀ σ * Real.exp (∑ a : Fin M, U σ (x a ξ))) ∂P -
        ∫ n, ∫ ξ, Real.log (∑ σ, m₀ σ * Real.exp (∑ a : Fin n, U σ (x a ξ))) ∂P
          ∂poissonMeasure ((N : ℝ) * α).toNNReal)| ≤
      C * (√α / √N + |α - (M : ℝ) / N|) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hcp := abs_integral_poissonMeasure_log_sum_mul_exp_sub_le P hm₀ hU hC hx
    ((N : ℝ) * α).toNNReal M
  have hsub : (N : ℝ) * α - M = N * (α - M / N) := by field_simp
  rw [Real.coe_toNNReal _ (by positivity), abs_sub_comm, hsub] at hcp
  rw [abs_mul, abs_of_pos hNpos, Real.sqrt_mul hNpos.le] at hcp
  have hinv : (N : ℝ)⁻¹ * √N = (√N)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [mul_assoc, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne'])
  rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
  calc _ ≤ (N : ℝ)⁻¹ * (C * (√N * √α + N * |α - M / N|)) := by gcongr
    _ = C * ((N : ℝ)⁻¹ * √N * √α + (N : ℝ)⁻¹ * N * |α - M / N|) := by ring
    _ = C * (√α / √N + |α - (M : ℝ) / N|) := by
      rw [hinv, inv_mul_cancel₀ hNpos.ne', div_eq_inv_mul]; ring

/-- **The derivative in the mean number of patterns** (OpenAI, Lemma 5.3, Eq. (5.8)). With a
Poisson number of patterns with mean `t > 0`, the derivative of the mean free energy in `t` is the
mean increment from one more pattern. For patterns with any joint law and bounded `U`. -/
theorem hasDerivAt_integral_poissonMeasure_isingPatternFreeEnergy (hU : ∀ σ, Measurable (U σ))
    {C : ℝ≥0} (hC : ∀ σ y, |U σ y| ≤ C) (hx : ∀ j, Measurable (x j)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ =>
        ∫ n, ∫ ξ, isingPatternFreeEnergy U (fun a : Fin n => x a ξ) ∂P ∂poissonMeasure s.toNNReal)
      (∫ n, ∫ ξ, (isingPatternFreeEnergy U (fun a : Fin (n + 1) => x a ξ) -
        isingPatternFreeEnergy U (fun a : Fin n => x a ξ)) ∂P ∂poissonMeasure t.toNNReal) t := by
  simp only [isingPatternFreeEnergy_eq_log_sum_exp_sum_range]
  exact hasDerivAt_integral_poissonMeasure_log_sum_exp_add_sum_range P
    (fun _ => aemeasurable_const) (fun j σ => ((hU σ).comp (hx j)).aemeasurable)
      (integrable_const _) (fun _ _ _ => hC _ _)
    ht

end PoissonNumberOfPatterns

/-- **The value of the variational formula depends on the function only through `V`:** if the
values `V(q)` of `f` and `g` differ by at most `ε` for all step paths, then the values `𝒫(α)` differ
by at most `α ε`. -/
theorem abs_perceptronParisiValue_sub_le (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hg : Measurable g) (hgO : g =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (h : ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      |stepPathRecursion f 1 k ζ q - stepPathRecursion g 1 k ζ q| ≤ ε) :
    |perceptronParisiValue f α - perceptronParisiValue g α| ≤ α * ε := by
  obtain ⟨h1, h2⟩ := integrable_and_integrable_exp_of_isBigO hf hfO
  obtain ⟨h3, h4⟩ := integrable_and_integrable_exp_of_isBigO hg hgO
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (perceptronParisiValue_le_add_of_integrable hf h1 h2
      hg h3 h4 hα fun k ζ q hq hq1 => by linarith [(abs_le.1 (h k ζ q hq hq1)).2]),
    sub_le_iff_le_add'.2 (perceptronParisiValue_le_add_of_integrable hg h3 h4 hf h1 h2 hα
      fun k ζ q hq hq1 => by linarith [(abs_le.1 (h k ζ q hq hq1)).1])⟩

/-- **Smooth activation functions with compact support are enough** (the paper, Lemma 8.1). For
every measurable `f` of linear growth and every `ε > 0` there is one `C^∞` function `g` with compact
support such that, for all `N ≥ 1` and all `M`, the mean free energies of `f` and `g` with `M`
patterns differ by at most `ε M`, and such that the values `𝒫(α)` of the variational formula differ
by at most `α ε` for all `α ≥ 0`. -/
theorem exists_contDiff_forall_abs_perceptronFreeEnergy_sub_le (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ (N M : ℕ), N ≠ 0 → |∫ x, perceptronFreeEnergy g x ∂patternLaw[M, N] -
        ∫ x, perceptronFreeEnergy f x ∂patternLaw[M, N]| ≤ ε * M) ∧
      ∀ α, 0 ≤ α → |perceptronParisiValue g α - perceptronParisiValue f α| ≤ α * ε := by
  obtain ⟨g, C, hg, hgc, hgC, hlim⟩ := exists_seq_contDiff_tendsto_ae_of_isBigO hf hfO
  have hgO : ∀ n, g n =O[⊤] fun x => 1 + |x| := fun n =>
    isBigO_one_add_abs_of_forall_abs_le_mul (hgC n)
  have hB : ∀ t, Integrable (fun x => Real.exp (t * (C * (1 + |x|)))) (gaussianReal 0 1) :=
    fun t => by
      simpa only [zero_add, one_mul] using integrable_exp_mul_comp_gaussianReal_of_isBigO
        (U := fun x => C * (1 + |x|)) (by fun_prop) ((isBigO_refl _ _).const_mul_left C) t 0 1
  have hlim' := (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero).ae_le hlim
  have h1 := eventually_forall_abs_integral_log_sum_exp_sub_le (J := {p : ℕ × ℕ // p.1 ≠ 0})
    (S := fun p => Fin p.val.1 → ℤˣ) (ι := fun p => Fin p.val.2) (X := fun p => Fin p.val.1 → ℝ)
    (μ := fun p => Measure.pi fun _ : Fin p.val.1 => gaussianReal 0 1)
    (φ := fun p σ x => patternField[p.val.1, σ, x])
    (fun p σ => measurePreserving_patternField p.property σ) (fun p _ => -Real.log (2 ^ p.val.1)) hf
    (fun n => (hg n).continuous.measurable) (fun n => ae_of_all _ (hgC n)) hB hlim' hε
  have h2 := eventually_forall_abs_stepPathRecursion_sub_lt hf hfO
    (fun n => (hg n).continuous.measurable) hgC zero_le_one (by rwa [Real.toNNReal_one]) hε
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  refine ⟨g n, hg n, hgc n, fun N M hN => ?_, fun α hα => ?_⟩
  · simpa only [← perceptronFreeEnergy_eq_log_sum_exp, Fintype.card_fin] using hn1 ⟨(N, M), hN⟩
  · exact abs_perceptronParisiValue_sub_le (hg n).continuous.measurable (hgO n) hf hfO hα
      fun k ζ q hq hq1 => (hn2 k ζ q hq hq1).le

/-- The energy of a configuration in the perturbed perceptron is a measurable function of the
patterns and of the perturbation. Every pattern `a` has its own function `f a`. -/
theorem measurable_perturbedPerceptron_energy {κ : Type*} [Fintype κ] {f : κ → ℝ → ℝ}
    (hf : ∀ a, Measurable (f a)) (s : ℝ) (y : ℕ → ℝ) (σ : Fin N → ℤˣ) :
    Measurable fun z : (κ → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
        ∑ a, f a patternField[N, σ, z.1 a] + perturbation[N, s, y, σ, z.2] :=
  (Finset.measurable_fun_sum _ fun a _ => (hf a).comp (by fun_prop)).add
    ((measurable_tsum_dotProduct _).comp measurable_snd)

/-- The law of the overlap array obtained by sampling from the perturbed perceptron Gibbs
measure and averaging over the disorder. -/
scoped notation "perturbedPerceptronOverlapLaw[" N ", " M ", " f ", " s ", " y "]" =>
  (Measure.map (fun σ k k' => overlap[N, σ k, σ k'])
    (Measure.bind (Measure.prod patternLaw[M, N] tensorField[N]) fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ a, f patternField[N, σ, (Prod.fst z) a] + perturbation[N, s, y, σ, Prod.snd z]))

/-- **Overlap identities on uniform good parameter sets, with one activation for each pattern**
(OpenAI Lemma 6.1). Consider perceptrons with `N i` spins, the finite set `κ i` of patterns and a
perturbation of scale `s i`, with `s i → ∞` and `card (κ i) / (s i)⁴ → 0`. The pattern `a` has the
activation `f i a`, and `𝔼 exp |f i a (G)| ≤ C`. There exist measurable sets `S i ⊆ [1, 2]^ℕ` whose
product uniform probability tends to `1` such that for *every* sequence `y i` eventually lying in
`S i`, every weak limit of the overlap arrays is a Ghirlanda–Guerra overlap law. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_patterns {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} (hN : ∀ᶠ i in l, N i ≠ 0) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {f : ∀ i, κ i → ℝ → ℝ} (hf : ∀ i a, Measurable (f i a))
    (hfe : ∀ i a, Integrable (fun y => Real.exp |f i a y|) (gaussianReal 0 1)) {C : ℝ}
    (hC : ∀ i a, ∫ y, Real.exp |f i a y| ∂gaussianReal 0 1 ≤ C) {s : ι → ℝ}
    (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => Fintype.card (κ i) / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
          (∀ i, (Λ i).toMeasure =
            (Measure.map (fun σ k k' => overlap[N i, σ k, σ k'])
            (((Measure.pi fun _ : κ i => Measure.pi fun _ : Fin (N i) => gaussianReal 0 1).prod
              tensorField[N i]).bind fun z =>
                Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
                  ∑ a, f i a patternField[N i, σ, z.1 a] + perturbation[N i, s i, y i, σ, z.2]))) →
          IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  have hK : ∀ᶠ i in l, ∀ σ : Fin (N i) → ℤˣ, overlap[N i, σ, σ] = 1 := hN.mono fun i hi σ =>
    inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hi) σ
  have h := exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms (l := l)
    (α := fun i => Fin (N i) → ℤˣ) (κ := κ) (X := fun i _ => Fin (N i) → ℝ)
    (μ := fun i _ => Measure.pi fun _ => gaussianReal 0 1)
    (g := fun i a σ x => f i a patternField[N i, σ, x]) (fun i a σ => (hf i a).comp (by fun_prop))
    (hN.mono fun i hi a => integrable_comp_patternField hi (hfe i a)) (C := fun _ _ => C)
    (hN.mono fun i hi a σ => (integral_comp_patternField hi
      (hfe i a).aestronglyMeasurable σ).trans_le (hC i a)) (fun _ _ => 0) hst
    (by simpa [mul_div_right_comm] using hMs.mul_const C) (fun i => tensor_dotProduct_tensor) hK
    (G := fun i y z => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
      ∑ a, f i a patternField[N i, σ, z.1 a] + perturbation[N i, s i, y, σ, z.2])
    (fun i y z => by simp only [zero_add])
  exact h

/-- **Overlap identities on uniform good parameter sets for the perturbed perceptron** (OpenAI Lemma
6.1). For perceptrons with `N i` spins, `M i` patterns, and perturbation scale `s i` with `s i → ∞`
and `M i / (s i)⁴ → 0` (for example `s N = N^{3/8}` and `M N = ⌊α N⌋ - 2`), there exist measurable
sets `S i ⊆ [1, 2]^ℕ` whose product uniform probability tends to `1` such that for *every* sequence
`y i` eventually lying in `S i`, every weak limit of the overlap arrays is a Ghirlanda–Guerra
overlap law. This is the case of equal activations of
`exists_good_parameters_forall_ghirlandaGuerra_patterns`, for every measurable `f` with `𝔼 exp
|f(G)| < ∞`. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_perceptron {ι : Type*}
    {l : Filter ι} {N M : ι → ℕ} (hN : ∀ᶠ i in l, N i ≠ 0) (hf : Measurable f)
    (hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1)) {s : ι → ℝ}
    (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
          (∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) →
          IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) :=
  exists_good_parameters_forall_ghirlandaGuerra_patterns hN (κ := fun i => Fin (M i))
    (fun _ _ => hf) (fun _ _ => hfe) (fun _ _ => le_rfl) hst (by simpa using hMs)

/-- **The perturbed perceptron satisfies the Ghirlanda–Guerra identities in the limit** (the paper,
Section 4, after Panchenko, Section 3.2). Consider perceptrons with `N i` spins and `M i` patterns,
and add to the energy the perturbation with the weight `s i`, where `s i → ∞` and
`M i / (s i)⁴ → 0`. Then there are parameters in `[1, 2]` such that every weak limit of the laws of
the array of the overlaps of infinitely many replicas is the law of a Gram array with the diagonal
`1` that is invariant under permutations and satisfies the Ghirlanda–Guerra identities. The
activation function is only measurable, with `𝔼 exp |f(G)| < ∞`. The parameters are chosen in the
sets of `exists_good_parameters_forall_ghirlandaGuerra_perceptron`. -/
theorem exists_parameters_forall_isGhirlandaGuerraOverlapLaw_perceptron {ι : Type*}
    {l : Filter ι} {N M : ι → ℕ} (hN : ∀ᶠ i in l, N i ≠ 0) (hf : Measurable f)
    (hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1)) {s : ι → ℝ}
    (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ y : ι → ℕ → ℝ, (∀ i p, y i p ∈ Set.Icc 1 2) ∧
      ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
        {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
        (∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) →
        IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨S, hSm, -, hSlim, hGG⟩ :=
    exists_good_parameters_forall_ghirlandaGuerra_perceptron hN hf hfe hst hMs
  obtain ⟨y, δ, -, hy, hyS⟩ := exists_eventually_mem_of_tendsto_measureReal_one
    (A := fun _ _ => (0 : ℝ)) (fun _ => integrable_const _) (m := 0)
    (fun _ => ae_of_all _ fun _ => le_rfl) (M := 0) (fun _ => by simp) hSm hSlim
    (p := fun _ y => ∀ p, y p ∈ Set.Icc 1 2) fun _ =>
      Measure.ae_forall_infinitePi fun _ => ae_restrict_mem measurableSet_Icc
  exact ⟨y, fun i => (hy i).1, fun hl hlim hΛ => hGG y hyS hl hlim hΛ⟩

/-- A single sequence of good parameter sets works for a finite family of pattern
counts. For Proposition 6.2 the family consists of the full and omitted counts. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_perceptron_finset {ι J : Type*}
    {l : Filter ι} {N : ι → ℕ} {M : J → ι → ℕ} (A : Finset J)
    (hN : ∀ᶠ i in l, N i ≠ 0) (hf : Measurable f)
    (hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1)) {s : ι → ℝ}
    (hst : Tendsto s l atTop)
    (hM : ∀ j ∈ A, Tendsto (fun i => M j i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) →
        ∀ j ∈ A, ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Γ) →
          (∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M j i, f, s i, y i]) →
          IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) := by
  choose S hS hbox hlim hGG using fun j hj =>
    exists_good_parameters_forall_ghirlandaGuerra_perceptron hN hf hfe hst (hM j hj)
  have hμ : Tendsto (fun _ : ι => uniformParameters[ℕ].real Set.univ) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)))
  have hB : MeasurableSet {y : ℕ → ℝ | ∀ p, y p ∈ Set.Icc 1 2} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p => measurable_pi_apply p measurableSet_Icc
  have hB1 : uniformParameters[ℕ].real {y : ℕ → ℝ | ∀ p, y p ∈ Set.Icc 1 2} = 1 := by
    have h : ∀ᵐ y ∂uniformParameters[ℕ], ∀ p, y p ∈ Set.Icc (1 : ℝ) 2 :=
      Measure.ae_forall_infinitePi fun _ => ae_restrict_mem measurableSet_Icc
    rw [measureReal_congr (eventuallyEqSet_univ.2 h), probReal_univ]
  refine ⟨fun i => (⋂ j ∈ A.attach, S j j.property i) ∩ {y | ∀ p, y p ∈ Set.Icc 1 2},
    fun i => (A.attach.measurableSet_biInter fun j _ => hS j j.property i).inter hB,
    fun i y hy => hy.2, tendsto_measureReal_inter_of_tendsto_univ hμ (fun _ => hB)
      (tendsto_measureReal_biInter_finset_of_tendsto_univ A.attach
        (S := fun j : A => S j j.property) hμ (fun j _ => hS j j.property)
        fun j _ => hlim j j.property) (tendsto_const_nhds.congr fun _ => hB1.symm), ?_⟩
  intro y hy j hj l' _ Λ Γ hl hΛ heq
  exact hGG j hj y (hy.mono fun _ h => Set.mem_iInter₂.1 h.1 ⟨j, hj⟩ (A.mem_attach _)) hl hΛ heq

end SpinGlasses
