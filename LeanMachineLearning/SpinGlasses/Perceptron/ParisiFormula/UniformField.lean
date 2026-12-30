/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula

/-!
# The Ising perceptron in a uniform external field

The energy of a configuration `σ` for the pattern `(θ, y)` is `u θ (N^{-1/2} σ · y)`. There is no
teacher. The additional energy is `N g(R)`, where `R` is the overlap of `σ` with a fixed
configuration `τ` and `g` is continuous on `[-1, 1]`. For `τ = (1, …, 1)` the overlap is the mean
spin, and `g r = h r` is the uniform external field `h ∑ᵢ σᵢ`.

This is the model with a teacher `τ` for the function `f θ z y = u θ y`, which does not use the
field `z` of the teacher. The limit of the free energy is the supremum over `s ∈ (-1, 1)` of the
variational value at the overlap `s` plus `g s`. In contrast to the general model with a teacher,
the two configurations `± τ` need no separate treatment: without a teacher the mean energy does not
depend on the overlap, so their values are limits of lower bounds for the variational values.

## Main results

* `SpinGlasses.integral_integral_comp_mul_add_sqrt_mul_eq`: the mean energy at every overlap.
* `SpinGlasses.tendsto_integral_log_sum_exp_add_overlap_of_no_teacher`: the limit of the free
  energy with an additional energy `N g(R)`.
* `SpinGlasses.tendsto_integral_log_sum_exp_add_uniform_field`: the case of a uniform field.

## References

* No source is known for the formula with a field. OpenAI, *The free energy of the Ising random
  perceptron*, 2026, Theorem 2.3, is the case `g = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open Function (uncurry)
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {u : Θ → ℝ → ℝ} {C : ℝ≥0}

/-- Without a teacher the mean energy does not depend on the overlap. -/
theorem integral_integral_comp_mul_add_sqrt_mul_eq (hu : Measurable (uncurry u))
    (hC : ∀ θ y, |u θ y| ≤ C) {s : ℝ} (hs : s ^ 2 ≤ 1) :
    ∫ θ, ∫ y, u θ.1 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) =
      ∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν := by
  have hv : Measurable (uncurry fun (θ : Θ × ℝ) y => u θ.1 (s * θ.2 + √(1 - s ^ 2) * y)) :=
    hu.comp (by fun_prop : Measurable fun p : (Θ × ℝ) × ℝ =>
      (p.1.1, s * p.1.2 + √(1 - s ^ 2) * p.2))
  have hi : Integrable (fun θ : Θ × ℝ => ∫ y, u θ.1 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1)
      (ν.prod (gaussianReal 0 1)) :=
    .of_bound hv.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C
      (ae_of_all _ fun θ => norm_integral_le_of_ae_norm_le (ae_of_all _ fun y => hC _ _))
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simpa using (integrable_and_integral_comp_add_mul_prod_gaussianReal (x := 0) (a := s)
    (b := √(1 - s ^ 2)) (c := 1) hu.of_uncurry_left (by rw [Real.sq_sqrt (sub_nonneg.2 hs)]; ring)
      (.of_bound (hu.of_uncurry_left.comp (by fun_prop)).aestronglyMeasurable C
        (ae_of_all _ fun _ => hC θ _))).2

/-- **The Parisi formula with an energy of the mean spin.** The energy of `σ` for the pattern
`(θ, y)` is `u θ (N^{-1/2} σ · y)`, where `u` is bounded and measurable, and `M N / N → α > 0`. The
additional energy is `N g(R)`, where `R` is the overlap of `σ` with the configuration `τ N`, and `g`
is continuous on `[-1, 1]`. Then the mean free energy per spin converges to the supremum over
`s ∈ (-1, 1)` of the variational value at the overlap `s` plus `g s`. -/
theorem tendsto_integral_log_sum_exp_add_overlap_of_no_teacher (hu : Measurable (uncurry u))
    (hC : ∀ θ y, |u θ y| ≤ C) {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g overlap[N, τ N, σ] + ∑ i, u (x i).1 patternField[N, σ, (x i).2]))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
      (𝓝 (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν (fun θ _ => u θ) α s + g s))) := by
  have hf : Measurable fun x : Θ × ℝ × ℝ => u x.1 x.2.2 :=
    hu.comp (measurable_fst.prodMk measurable_snd.snd)
  have h := tendsto_integral_log_sum_exp_add_overlap (ν := ν) (f := fun θ _ => u θ) hf
    (fun θ _ => hC θ) hα hM hg τ
  have hbdd := bddAbove_range_teacherParisiValue_add (ν := ν) hf (fun θ _ => hC θ) hg α
  have hend (t : ℝ) (ht : t ^ 2 = 1) :
      α * ∫ θ, u θ.1 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g t ≤
        ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν (fun θ _ => u θ) α s + g s) := by
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht.le)
    have := mem_closure_iff_nhdsWithin_neBot.1 (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1) ▸ ht1)
    refine le_of_tendsto (((hg t ht1).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)).const_add
      (α * ∫ θ, u θ.1 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := integral_integral_comp_mul_add_sqrt_mul_eq (ν := ν) hu hC ht.le
    simp only [ht, sub_self, Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ,
      one_smul] at h1
    have h2 :=
      mul_meanEnergy_sub_log_two_le_teacherParisiValue (ν := ν) hf (fun θ _ => hC θ) hs hα.le
    rw [integral_integral_comp_mul_add_sqrt_mul_eq hu hC
      ((sq_le_one_iff_abs_le_one s).2 (abs_le.2 (Ioo_subset_Icc_self hs))), ← h1] at h2
    exact (add_le_add_left h2 _).trans (le_ciSup hbdd ⟨s, hs⟩)
  rwa [max_eq_left (max_le (by simpa using hend 1 (one_pow 2))
    (by simpa using hend (-1) (by norm_num)))] at h

/-- **The Parisi formula for the Ising perceptron in a uniform external field** `h`. The energy of
`σ` is `h ∑ᵢ σᵢ + ∑ₐ u θₐ (N^{-1/2} σ · yₐ)`, where `u` is bounded and measurable, and
`M N / N → α > 0`. Then the mean free energy per spin converges to the supremum over the mean spins
`s ∈ (-1, 1)` of the variational value at `s` plus `h s`. -/
theorem tendsto_integral_log_sum_exp_add_uniform_field (hu : Measurable (uncurry u))
    (hC : ∀ θ y, |u θ y| ≤ C) {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (h : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ) + ∑ a, u (x a).1 patternField[N, σ, (x a).2]))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
      (𝓝 (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν (fun θ _ => u θ) α s + h * s))) := by
  refine (tendsto_integral_log_sum_exp_add_overlap_of_no_teacher (ν := ν) hu hC hα hM
    (g := fun s => h * s) (by fun_prop) 1).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hr (σ : Fin N → ℤˣ) : N * (h * overlap[N, (1 : Fin N → ℤˣ), σ]) =
      h * ∑ i, ((σ i : ℤ) : ℝ) := by
    simp only [dotProduct, Pi.one_apply, Units.val_one, Int.cast_one, one_mul]
    field_simp
  refine congrArg _ (integral_congr_ae (.of_forall fun x => congrArg Real.log (congrArg _
    (Finset.sum_congr rfl fun σ _ => congrArg Real.exp (congrArg (· + _) (hr σ))))))

end SpinGlasses
