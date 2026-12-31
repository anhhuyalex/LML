/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.CoordinateScaling
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
public import Mathlib.Algebra.Group.Units.Hom
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.DiagonalVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainResponse
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RecursionBounds
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LinearEnergy
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Algebra.Ring.Int.Units

/-!
# Spin systems whose energy is a combination of characters

The energy of an Ising model or of a spin glass is a linear combination `∑ a, ψ a σ * x a` of
products of spins. A product of spins is a character with the values `±1` of the group of the
configurations. We study such energies for any group and any finite family of characters. We bound
the change of the free energy when small Gaussian fields are added at the levels of a recursion of
Parisi type.

## Main definitions

* `ProbabilityTheory.characterEnergy ψ σ`: the energy as a linear form in the coefficients.

## Main results

* `ProbabilityTheory.fderiv_fderiv_log_integral_exp_characterEnergy_single_mem_Icc`: the second
  derivative of the logarithm of the partition function in one coefficient lies in `[0, 1]`.
* `ProbabilityTheory.recursion_characterEnergy_mem_Icc`: the cost of additional Gaussian fields.
* `ProbabilityTheory.integral_recursion_sub_mem_Icc`: the mean cost for Gaussian coefficients.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, arXiv:2612.39737], for the energy of a spin glass.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

section Energy

variable {I : Type*} [Fintype I] {𝒢 : Type*} [Group 𝒢]

/-- The energy `∑ a, ψ a σ * x a`, for characters `ψ a` with values `±1`, as a linear form in the
coefficients `x`. -/
noncomputable def characterEnergy (ψ : I → 𝒢 →* ℤˣ) (σ : 𝒢) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ a, ((ψ a σ : ℤ) : ℝ) • ContinuousLinearMap.proj a

theorem characterEnergy_def (ψ : I → 𝒢 →* ℤˣ) (σ : 𝒢) :
    characterEnergy ψ σ = ∑ a, ((ψ a σ : ℤ) : ℝ) • ContinuousLinearMap.proj a := rfl

theorem characterEnergy_apply (ψ : I → 𝒢 →* ℤˣ) (σ : 𝒢) (x : I → ℝ) :
    characterEnergy ψ σ x = ∑ a, ((ψ a σ : ℤ) : ℝ) * x a := by
  simp [characterEnergy_def, _root_.sum_apply]

@[simp]
theorem characterEnergy_single [DecidableEq I] (ψ : I → 𝒢 →* ℤˣ) (σ : 𝒢) (a : I) :
    characterEnergy ψ σ (Pi.single a 1) = ((ψ a σ : ℤ) : ℝ) := by
  simp [characterEnergy_apply, Pi.single_apply]

/-- The norm of the energy is at most the number of characters, for the supremum norm of the
coefficients. -/
theorem norm_characterEnergy_le (ψ : I → 𝒢 →* ℤˣ) (σ : 𝒢) :
    ‖characterEnergy ψ σ‖ ≤ (Fintype.card I : ℝ≥0) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [characterEnergy_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖x‖ fun a _ => ?_).trans_eq (by simp)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_unit_intCast _).le).trans (norm_le_pi_norm x a)

/-- **A translation of the configuration** by `τ` multiplies the coefficients by the signs `ψ a τ`.
-/
theorem characterEnergy_mul (ψ : I → 𝒢 →* ℤˣ) (τ σ : 𝒢) (x : I → ℝ) :
    characterEnergy ψ (τ * σ) x = characterEnergy ψ σ fun a => ((ψ a τ : ℤ) : ℝ) * x a := by
  simp only [characterEnergy_apply, map_mul, Units.val_mul, Int.cast_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The energy is measurable in the configuration if the characters are measurable. -/
theorem stronglyMeasurable_characterEnergy [MeasurableSpace 𝒢] {ψ : I → 𝒢 →* ℤˣ}
    (hψ : ∀ a, Measurable fun σ => ((ψ a σ : ℤ) : ℝ)) : StronglyMeasurable (characterEnergy ψ) :=
  Finset.stronglyMeasurable_fun_sum _ fun a _ => (hψ a).stronglyMeasurable.smul_const _

end Energy

variable {I : Type*} [Fintype I] {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] {ρ : Measure 𝒢}
  [IsProbabilityMeasure ρ] {ψ : I → 𝒢 →* ℤˣ} (hψ : ∀ a, Measurable fun σ => ((ψ a σ : ℤ) : ℝ))

/-- The logarithm of the partition function as a function of the coefficients. -/
local notation "Φ" => fun x => Real.log (∫ σ, Real.exp (characterEnergy ψ σ x) ∂ρ)

local notation "γ" => stdGaussian (EuclideanSpace ℝ I)

include hψ in
/-- The logarithm of the partition function has a bounded first derivative and a bounded and
Lipschitz second derivative. -/
theorem exists_hasLipschitzHessian_log_integral_exp_characterEnergy :
    ∃ D₂ K, HasLipschitzHessian (Fintype.card I) D₂ K Φ :=
  exists_hasLipschitzHessian_log_integral_exp_clm
    (stronglyMeasurable_characterEnergy hψ).aestronglyMeasurable (norm_characterEnergy_le ψ)

include hψ in
/-- The second derivative of the logarithm of the partition function in one coefficient is the Gibbs
variance of a sign. So it lies in `[0, 1]`. -/
theorem fderiv_fderiv_log_integral_exp_characterEnergy_single_mem_Icc [DecidableEq I] (x : I → ℝ)
    (a : I) : fderiv ℝ (fderiv ℝ Φ) x (Pi.single a 1) (Pi.single a 1) ∈ Set.Icc 0 1 := by
  have hm := (stronglyMeasurable_characterEnergy hψ).aestronglyMeasurable (μ := ρ)
  refine ⟨fderiv_fderiv_log_integral_exp_clm_self_nonneg hm (norm_characterEnergy_le ψ) _ _, ?_⟩
  have := isProbabilityMeasure_tilted (integrable_exp_clm_apply hm (norm_characterEnergy_le ψ) x)
  rw [fderiv_fderiv_log_integral_exp_clm hm (norm_characterEnergy_le ψ), ← pow_two]
  have h (σ : 𝒢) : characterEnergy ψ σ (Pi.single a 1) * characterEnergy ψ σ (Pi.single a 1) =
      1 := by
    rw [characterEnergy_single, Int.cast_units_mul_self]
  simp only [h, integral_const, probReal_univ, one_smul]
  exact sub_le_self _ (sq_nonneg _)

omit [MeasurableSpace 𝒢] in
/-- The exponential moment of the energy of a Gaussian field with the standard deviations `|c a|` is
the same for every configuration. -/
theorem integral_exp_characterEnergy_diagonalScaling (c : I → ℝ) (σ : 𝒢) :
    ∫ z, Real.exp (characterEnergy ψ σ (diagonalScaling c z)) ∂γ =
      Real.exp ((∑ a, c a ^ 2) / 2) := by
  have h := integral_exp_inner_stdGaussian
    (WithLp.toLp 2 fun a => ((ψ a σ : ℤ) : ℝ) * c a : EuclideanSpace ℝ I)
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, mul_pow, Int.cast_units_sq,
    one_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z => congrArg Real.exp ?_)
  simp only [characterEnergy_apply, diagonalScaling_apply]
  exact Finset.sum_congr rfl fun a _ => by ring

variable {n : ℕ} {U : ℕ → (I → ℝ) → ℝ} {ζ : ℕ → ℝ} {c : I → ℝ}
  (hUn : ∀ x, U n x = Real.log (∫ σ, Real.exp (characterEnergy ψ σ x) ∂ρ))
  (hU : ∀ (i : Fin n) x, U i x = logMeanExp (fun z : EuclideanSpace ℝ I =>
    U (i + 1) (x + diagonalScaling c z)) (stdGaussian (EuclideanSpace ℝ I)) (ζ i))
  (hζ : ∀ i < n, ζ i ∈ Set.Icc 0 1)

include hψ hUn hU hζ

/-- **The cost of additional Gaussian fields.** Let `U` be the functions of a recursion of Parisi
type with weights in `[0, 1]`, whose steps are Gaussian fields with the standard deviations `|c a|`,
and let the last function be the logarithm of the partition function `Φ`. Then
`Φ ≤ U j ≤ Φ + (n - j) (∑ a, c a ^ 2) / 2`. -/
theorem recursion_characterEnergy_mem_Icc {j : ℕ} (hj : j ≤ n) (x : I → ℝ) :
    U j x ∈ Set.Icc (Φ x) (Φ x + (n - j) * ((∑ a, c a ^ 2) / 2)) := by
  have h := recursion_mem_Icc_of_integral_exp_le (D := Fintype.card I) (ν := fun _ : Fin n => γ)
    (A := fun _ z => diagonalScaling c z) (fun _ => (diagonalScaling c).continuous.measurable)
    (fun _ => integrable_exp_mul_norm_clm_stdGaussian (diagonalScaling c)) hU
    (stronglyMeasurable_characterEnergy hψ) (norm_characterEnergy_le ψ) hUn hζ
    (s := fun _ => (∑ a, c a ^ 2) / 2) (fun _ _ => integral_diagonalScaling_eq_zero c)
    (fun _ _ σ => (integral_exp_characterEnergy_diagonalScaling c σ).le) (Nat.zero_le j) hj x
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hj] at h
  simpa only [hUn] using h

/-- **The mean cost of additional Gaussian fields.** Let the coefficients be independent centred
Gaussian variables with the variances `w a`. If one step of the recursion is added to these
variances and the other `n - 1` steps are kept, the mean of the logarithm of the partition function
increases by a number between `0` and `n (∑ a, c a ^ 2) / 2`. -/
theorem integral_recursion_sub_mem_Icc (hn : 0 < n) {w : I → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∫ z, U 1 (fun a => √(w a + c a ^ 2) * z a) ∂(Measure.pi fun _ : I => gaussianReal 0 1) -
      ∫ z, Φ (fun a => √(w a) * z a) ∂(Measure.pi fun _ : I => gaussianReal 0 1) ∈
        Set.Icc 0 (n * ((∑ a, c a ^ 2) / 2)) := by
  classical
  set S := (∑ a, c a ^ 2) / 2
  obtain ⟨D₂, K, hΦ⟩ := exists_hasLipschitzHessian_log_integral_exp_characterEnergy (ρ := ρ) hψ
  obtain ⟨D₂', K', h1⟩ := exists_hasLipschitzHessian_of_recursion (j := 1)
    (A := fun _ z => diagonalScaling c z) (fun _ => (diagonalScaling c).continuous.measurable)
    (fun _ => integrable_exp_mul_norm_clm_stdGaussian (diagonalScaling c)) hU
    (D := Fintype.card I) ⟨D₂, K, by rw [funext hUn]; exact hΦ⟩ hn
  have hi {W : (I → ℝ) → ℝ} {D₂ K : ℝ≥0} (h : HasLipschitzHessian (Fintype.card I) D₂ K W)
      (d : I → ℝ) : Integrable (fun z => W fun a => d a * z a)
        (Measure.pi fun _ : I => gaussianReal 0 1) :=
    h.lipschitzWith_self.integrable_comp (Integrable.of_eval fun a =>
      (integrable_comp_eval (μ := fun _ : I => gaussianReal 0 1) (i := a) (f := fun x : ℝ => x)
        ((memLp_id_gaussianReal 1).integrable le_rfl)).const_mul _)
  have e1 (x : I → ℝ) : Φ x ≤ U 1 x ∧ U 1 x ≤ Φ x + (n - 1) * S := by
    simpa using recursion_characterEnergy_mem_Icc hψ hUn hU hζ (Nat.succ_le_of_lt hn) x
  obtain ⟨t, -, ht⟩ := hΦ.exists_integral_sqrt_mul_sub_eq hw
    (fun a => add_nonneg (hw a) (sq_nonneg (c a)))
  have hB (a : I) : ∫ z, fderiv ℝ (fderiv ℝ Φ) (fun b => √(w b + t * (w b + c b ^ 2 - w b)) * z b)
      (Pi.single a 1) (Pi.single a 1) ∂Measure.pi (fun _ : I => gaussianReal 0 1) ∈
        Set.Icc 0 1 := by
    refine ⟨integral_nonneg fun z =>
      (fderiv_fderiv_log_integral_exp_characterEnergy_single_mem_Icc hψ _ a).1, ?_⟩
    refine (integral_mono_of_nonneg (ae_of_all _ fun z =>
      (fderiv_fderiv_log_integral_exp_characterEnergy_single_mem_Icc hψ _ a).1)
      (integrable_const 1) (ae_of_all _ fun z =>
      (fderiv_fderiv_log_integral_exp_characterEnergy_single_mem_Icc hψ _ a).2)).trans_eq (by simp)
  have h2 : 2⁻¹ * ∑ a, c a ^ 2 * ∫ z, fderiv ℝ (fderiv ℝ Φ)
      (fun b => √(w b + t * (w b + c b ^ 2 - w b)) * z b) (Pi.single a 1) (Pi.single a 1)
        ∂Measure.pi (fun _ : I => gaussianReal 0 1) ∈ Set.Icc 0 S := by
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (sq_nonneg _) (hB a).1), ?_⟩
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
      mul_le_of_le_one_right (sq_nonneg _) (hB a).2) two_pos.le
  simp only [add_sub_cancel_left] at ht h2
  have h3 := integral_mono (hi hΦ fun a => √(w a + c a ^ 2)) (hi h1 _) fun z => (e1 _).1
  have h4 := integral_mono (hi h1 fun a => √(w a + c a ^ 2))
    ((hi hΦ _).add (integrable_const ((n - 1) * S))) fun z => (e1 _).2
  simp only [Pi.add_apply] at h4
  rw [integral_add (hi hΦ _) (integrable_const _), integral_const, probReal_univ, one_smul] at h4
  rw [← ht] at h2
  constructor
  · linarith [h2.1]
  · linarith [h2.2]

end ProbabilityTheory
