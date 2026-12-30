/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.UniformField
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Hopfield model with Gaussian patterns in a uniform external field

The energy of the configuration `σ` is `N e(R) + ∑ₐ b (N^{-1/2} σ · xₐ)² / 2`. The patterns `xₐ` are
independent standard Gaussian vectors, `R` is the overlap of `σ` with a fixed configuration `τ`, and
`e` is continuous on `[-1, 1]`. For `τ = (1, …, 1)` and `e r = h r` this is the Hopfield model in
the uniform external field `h`. This file proves that the free energy per spin converges, for every
real `b` and every positive limit `α` of the number of patterns per spin.

For `b < 1` this is a case of the formula in `UniformField.lean`. For `b ≥ 1` the function
`exp (b y² / 2)` is not integrable for the Gaussian law. The activation is then replaced by
`min (b y² / 2) K`. The error per spin is `O(1 / K)`, uniformly in `N` and in the field, by
`SpinGlasses.exists_forall_eventually_integral_abs_min_half_mul_sq_sub_le`. So the limit is the
limit as `K → ∞` of the suprema over the mean spin for the truncated functions.

## Main results

* `SpinGlasses.exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub`: the limit with
  an energy `N e(R)` of the overlap.
* `SpinGlasses.exists_tendsto_integral_abs_log_sum_exp_add_uniform_field_half_mul_sq_sub`: the limit
  in a uniform field.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306. No source was found for the form of the limit in this file.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {α : ℝ} {e : ℝ → ℝ}

/-- **One activation function, with an energy of the overlap.** If `f(G)` and `exp f(G)` are
integrable, then the free energy per spin with the additional energy `N e(R)` converges in `L¹` to
the supremum over `s ∈ (-1, 1)` of the variational value at the overlap `s` plus `e s`. -/
theorem tendsto_integral_abs_log_sum_exp_add_overlap_sub_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (hie : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (he : ContinuousOn e (Icc (-1) 1))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * e overlap[N, τ N, σ] + ∑ a, f patternField[N, σ, x a])) -
      ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ()) (fun _ _ => f) α s + e s)|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  refine ((isIntegrableActivation_const (ν := Measure.dirac ()) hf hi hie
    ).tendsto_integral_abs_log_sum_exp_add_overlap_sub hα hM he τ).congr fun N => ?_
  exact (measurePreserving_snd_pi_prod fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    ).integral_comp_of_aestronglyMeasurable (g := fun x : Fin (M N) → Fin N → ℝ =>
      |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * e overlap[N, τ N, σ] + ∑ a, f patternField[N, σ, x a])) -
      ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ()) (fun _ _ => f) α s + e s)|)
    (Measurable.aestronglyMeasurable (by fun_prop))

/-- The limit for one sequence of numbers of patterns and one sequence of configurations. -/
private theorem exists_tendsto_iSup_and_tendsto_integral_abs (b : ℝ) (hα : 0 < α)
    (he : ContinuousOn e (Icc (-1) 1)) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ) :
    ∃ P : ℝ, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
        (fun _ _ y => min (b / 2 * y ^ 2) K) α s + e s)) atTop (𝓝 P) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
          Real.exp (N * e overlap[N, τ N, σ] + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) - P|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  have hi (K : ℝ) : Integrable (fun y => min (b / 2 * y ^ 2) K) (gaussianReal 0 1) :=
    ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _).inf (integrable_const K)
  have hie (K : ℝ) : Integrable (fun y => Real.exp (min (b / 2 * y ^ 2) K)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) (Real.exp K) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (min_le_right _ _))
  obtain ⟨C, -, hC⟩ := exists_forall_eventually_integral_abs_min_half_mul_sq_sub_le hα hM b
  -- the truncation levels are positive: take `max K 1`
  have hC0 : Tendsto (fun K : ℝ => C / max K 1) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun K => le_max_left K 1) tendsto_id))
  obtain ⟨P, hP, h⟩ := exists_tendsto_integral_norm_sub_of_forall (E := ℝ) (l := atTop)
    (P := fun N : ℕ => patternLaw[M N, N]) hC0
    (fun K => tendsto_integral_abs_log_sum_exp_add_overlap_sub_of_integrable (by fun_prop)
      (hi (max K 1)) (hie (max K 1)) hα hM he τ)
    (X := fun N x => (N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (N * e overlap[N, τ N, σ] + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)))
    fun K => by
      filter_upwards [hC (fun N σ => N * e overlap[N, τ N, σ]) (max K 1) (by positivity),
        eventually_ne_atTop 0] with N hN hN0
      refine ⟨Integrable.const_mul ?_ _, hN⟩
      simp only [log_inv_two_pow_mul_sum_exp]
      refine integrable_log_sum_exp fun σ => (integrable_const _).add ((integrable_const _).add
        (integrable_finsetSum _ fun a _ => ?_))
      exact (measurePreserving_eval (fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) a).integrable_comp_of_integrable
          (integrable_comp_patternField hN0 (hi (max K 1)) σ)
  refine ⟨P, hP.congr' ?_, h⟩
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [max_eq_left hK]

/-- **The Hopfield model with Gaussian patterns and an energy of the overlap.** Let `b` be any real
number, let `α > 0`, and let `e` be continuous on `[-1, 1]`. For the activations `min (b y² / 2) K`
the suprema over `s ∈ (-1, 1)` of the variational value at `s` plus `e s` converge as `K → ∞`. Let
`P` be the limit. If `M N / N → α`, then the free energy per spin of the Hopfield model with the
additional energy `N e(R)` converges to `P` in `L¹`, for all configurations `τ N`. -/
theorem exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub (b : ℝ) (hα : 0 < α)
    (he : ContinuousOn e (Icc (-1) 1)) :
    ∃ P : ℝ, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
        (fun _ _ y => min (b / 2 * y ^ 2) K) α s + e s)) atTop (𝓝 P) ∧
      ∀ (M : ℕ → ℕ) (τ : ∀ N, Fin N → ℤˣ), Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
            Real.exp (N * e overlap[N, τ N, σ] + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) - P|
          ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨P, hP, -⟩ := exists_tendsto_iSup_and_tendsto_integral_abs b hα he
    (tendsto_natFloor_mul_natCast_div hα.le) fun _ => 1
  refine ⟨P, hP, fun M τ hM => ?_⟩
  obtain ⟨Q, hQ, h⟩ := exists_tendsto_iSup_and_tendsto_integral_abs b hα he hM τ
  exact tendsto_nhds_unique hP hQ ▸ h

/-- **The Hopfield model with Gaussian patterns in a uniform external field** `h`, for every real
`b` and `α > 0`. Let `P` be the limit as `K → ∞` of the suprema over `s ∈ (-1, 1)` of the
variational value at the mean spin `s` for the activation `min (b y² / 2) K`, plus `h s`. The limit
exists. If `M N / N → α`, then the free energy per spin for the energy
`h ∑ᵢ σᵢ + ∑ₐ b (N^{-1/2} σ · xₐ)² / 2` converges to `P` in `L¹`. -/
theorem exists_tendsto_integral_abs_log_sum_exp_add_uniform_field_half_mul_sq_sub (b h : ℝ)
    (hα : 0 < α) :
    ∃ P : ℝ, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
        (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 P) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
            Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ) + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) - P|
          ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨P, hP, hlim⟩ := exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
    (e := fun s => h * s) b hα (by fun_prop)
  refine ⟨P, hP, fun M hM => (hlim M (fun _ => 1) hM).congr' ?_⟩
  filter_upwards [eventually_ne_atTop 0] with N hN
  simp only [natCast_mul_mul_overlap_one hN]

end SpinGlasses
