/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import Mathlib.Analysis.CStarAlgebra.Matrix
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNormMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.OrthogonalCombination
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Truncation of a quadratic activation function

For the activation `f y = b y² / 2` with `b ≥ 1` the exponential `exp f` is not integrable for the
standard Gaussian law. So the usual replacement of `f` by a bounded function, pattern by pattern,
fails. For Gaussian patterns there is another argument. The energy of a configuration depends only
on the sum of the squares of its `M` fields. This sum does not change under orthogonal combinations
of the patterns, and these preserve the law of the patterns. So the fields share the sum equally:
under the Gibbs measure, the mean sum of the fourth powers is `3 / (M + 2)` times the mean of the
square of the sum of the squares. The latter is at most the fourth moment of the operator norm of
the matrix of the patterns.

## Main results

* `SpinGlasses.integrable_and_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_le`: the error of a
  truncation, for all `N`, `M` and `b`.
* `SpinGlasses.integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq`,
  `SpinGlasses.integrable_perceptronFreeEnergy_half_mul_sq`: the free energy is integrable for every
  `b`, for independent entries with finite second moments and for Gaussian entries.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618. No source was found for this truncation.
-/

public section

open MeasureTheory Matrix ProbabilityTheory

namespace SpinGlasses

open scoped IsingPerturbation Matrix.Norms.L2Operator

variable {N M : ℕ} {b D : ℝ} {g : ℝ → ℝ}

/-- The sum of the squares of the fields of one configuration is at most the square of the operator
norm of the matrix of the patterns. -/
theorem sum_sq_patternField_le (x : Fin M → Fin N → ℝ) (σ : Fin N → ℤˣ) :
    ∑ a, patternField[N, σ, x a] ^ 2 ≤ ‖Matrix.of x‖ ^ 2 := by
  set v : Fin N → ℝ := fun i => (√((N : ℕ) : ℝ))⁻¹ * ((σ i : ℤ) : ℝ) with hv
  have h1 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    have (i : Fin N) : ‖v i‖ ^ 2 = (N : ℝ)⁻¹ := by
      rw [Real.norm_eq_abs, sq_abs, hv]
      simp only [mul_pow, inv_pow, Real.sq_sqrt N.cast_nonneg]
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ⟨zero_le_one, by simpa using mul_inv_le_one⟩
  have h2 := (Matrix.of x).l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h3 : ∑ a, (v ⬝ᵥ x a) ^ 2 = ‖(WithLp.toLp 2 (Matrix.of x *ᵥ v) :
      EuclideanSpace ℝ (Fin M))‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, mulVec, dotProduct_comm]
  rw [h3]
  exact pow_le_pow_left₀ (norm_nonneg _) (h2.trans (mul_le_of_le_one_right (norm_nonneg _) h1)) 2

/-- **Truncation of the energy of the Hopfield model with Gaussian patterns, with an error that is
uniform in the system size.** Let `f y = b y² / 2` with any real `b`, and let `g ≤ f` be a
measurable function with `f y - g y ≤ D y⁴`. The free energies of `N` spins and `M` patterns differ
in mean by at most `D` times a number of the order `(N + M)² / M`. So for `M ~ α N` with `α > 0` the
error per spin is `O(D)`. The function `exp f` need not be integrable. -/
theorem integrable_and_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_le (hD : 0 ≤ D)
    (hg : Measurable g) (hgu : ∀ y, g y ≤ b / 2 * y ^ 2)
    (hgl : ∀ y, b / 2 * y ^ 2 - D * y ^ 4 ≤ g y) :
    Integrable (fun x => perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - perceptronFreeEnergy g x)
      patternLaw[M, N] ∧
    ∫ x, |perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - perceptronFreeEnergy g x|
      ∂patternLaw[M, N] ≤
      D * (49152 * (4 + (1 + 2 * ((N : ℝ) + M)) ^ 2) / (M + 2)) := by
  let L (σ : Fin N → ℤˣ) : StrongDual ℝ (Fin N → ℝ) :=
    ∑ i, ((√((N : ℕ) : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) • ContinuousLinearMap.proj i
  have hL (σ) (y : Fin N → ℝ) : L σ y = patternField[N, σ, y] := by simp [L, dotProduct]
  have h0 : (Measure.pi fun _ : Fin N => gaussianReal 0 1)[id] = 0 :=
    (integral_id_pi fun _ => IsGaussian.integrable_id).trans (funext fun _ => by simp)
  obtain ⟨hi, hm⟩ := integral_l2_opNorm_sq_pow_gaussian_le (ι := Fin N) (κ := Fin M) 2
  have hB (x : Fin M → Fin N → ℝ) : (‖Matrix.of x‖ ^ 2) ^ 2 =
      4096 * (1 / 64 * ‖Matrix.of x‖ ^ 2) ^ 2 := by ring
  obtain ⟨h1, h2⟩ := IsGaussian.card_add_two_mul_integral_gibbs_sum_pow_four_le h0 (κ := Fin M) L
    (u := fun _ s => -Real.log (2 ^ N) + b / 2 * s) (fun _ => by fun_prop)
    (B := fun x => ‖Matrix.of x‖ ^ 2)
    (fun σ x => by simpa only [hL] using sum_sq_patternField_le x σ)
    (by simpa only [hB] using hi.const_mul 4096)
  simp only [hB, integral_const_mul, hL, Fintype.card_fin] at h1 h2
  have key (x : Fin M → Fin N → ℝ) : |perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x -
      perceptronFreeEnergy g x| ≤ D * ∑ σ : Fin N → ℤˣ, Real.exp (-Real.log (2 ^ N) + b / 2 *
        ∑ a, patternField[N, σ, x a] ^ 2) / (∑ τ : Fin N → ℤˣ, Real.exp (-Real.log (2 ^ N) + b / 2 *
          ∑ a, patternField[N, τ, x a] ^ 2)) * ∑ a, patternField[N, σ, x a] ^ 4 := by
    have hle : perceptronFreeEnergy g x ≤ perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x := by
      simp only [perceptronFreeEnergy_eq_isingPatternFreeEnergy]
      exact isingPatternFreeEnergy_mono fun σ a => hgu _
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    have h := sum_exp_div_mul_le_log_sum_exp_add_sub (fun σ : Fin N → ℤˣ => -Real.log (2 ^ N) +
      b / 2 * ∑ a, patternField[N, σ, x a] ^ 2) fun σ => -(D * ∑ a, patternField[N, σ, x a] ^ 4)
    have h' : Real.log (∑ σ : Fin N → ℤˣ, Real.exp (-Real.log (2 ^ N) + b / 2 *
        ∑ a, patternField[N, σ, x a] ^ 2 + -(D * ∑ a, patternField[N, σ, x a] ^ 4))) ≤
          perceptronFreeEnergy g x := by
      rw [perceptronFreeEnergy_eq_log_sum_exp]
      refine Finset.log_sum_exp_mono fun σ _ => ?_
      rw [add_assoc, ← sub_eq_add_neg]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact add_le_add_right (Finset.sum_le_sum fun a _ => hgl _) _
    have e : perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x = Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (-Real.log (2 ^ N) + b / 2 * ∑ a, patternField[N, σ, x a] ^ 2)) := by
      simp only [perceptronFreeEnergy_eq_log_sum_exp, Finset.mul_sum]
    simp only [mul_neg, Finset.sum_neg_distrib, mul_left_comm _ D, ← Finset.mul_sum] at h
    linarith
  have hI : Integrable (fun x => perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x -
      perceptronFreeEnergy g x) patternLaw[M, N] :=
    (h1.const_mul D).mono' ((measurable_perceptronFreeEnergy (by fun_prop)).sub
      (measurable_perceptronFreeEnergy hg)).aestronglyMeasurable (.of_forall key)
  refine ⟨hI, (integral_mono hI.abs (h1.const_mul D) key).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [le_div_iff₀ (by positivity)]
  norm_num at hm
  linarith

/-- **The free energy of the Hopfield model is integrable** for every real `b`, if the entries of
the patterns are independent with finite second moments. The laws of the entries may differ. -/
theorem integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq {N m : ℕ}
    {μ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (μ a i)]
    (h2 : ∀ a i, Integrable (fun y => y ^ 2) (μ a i)) (b : ℝ) :
    Integrable (fun x => perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x)
      (Measure.pi fun a => Measure.pi (μ a)) := by
  have hi : Integrable (fun x : Fin m → Fin N → ℝ => ∑ a, ∑ i, x a i ^ 2)
      (Measure.pi fun a => Measure.pi (μ a)) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
      ((measurePreserving_eval (μ a) i).comp
        (measurePreserving_eval _ a)).integrable_comp_of_integrable (h2 a i)
  refine (hi.const_mul (|b| / 2)).mono'
    (measurable_perceptronFreeEnergy (by fun_prop)).aestronglyMeasurable (.of_forall fun x => ?_)
  have h := abs_log_inv_card_mul_sum_exp_le (M := |b| / 2 * ∑ a, ∑ i, x a i ^ 2)
    (fun σ : Fin N → ℤˣ => ∑ a, b / 2 * patternField[N, σ, x a] ^ 2) fun σ => by
      have h1 (a : Fin m) : patternField[N, σ, x a] ^ 2 ≤ ∑ i, x a i ^ 2 := by
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
          (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_)
        have e (i : Fin N) : (((σ i : ℤˣ) : ℤ) : ℝ) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
        simp only [mul_pow, inv_pow, Real.sq_sqrt N.cast_nonneg, e, mul_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_le_one
      have h0 : 0 ≤ ∑ a, patternField[N, σ, x a] ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      simp only [← Finset.mul_sum, abs_mul, abs_div, abs_two, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h1 a) (by positivity)
  simpa [perceptronFreeEnergy_def, Fintype.card_units_int] using h

/-- **The free energy of the Hopfield model with Gaussian patterns is integrable** for every real
`b`, also if `exp (b y² / 2)` is not integrable for the Gaussian law. -/
theorem integrable_perceptronFreeEnergy_half_mul_sq (b : ℝ) :
    Integrable (perceptronFreeEnergy fun y => b / 2 * y ^ 2) patternLaw[M, N] :=
  integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq
    (fun _ _ => TauCeti.integrable_pow_gaussianReal 0 1 2) b

end SpinGlasses
