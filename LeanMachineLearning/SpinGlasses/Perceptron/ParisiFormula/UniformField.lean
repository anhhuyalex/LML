/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula

/-!
# The Ising perceptron in a uniform external field

The energy of a configuration `σ` for the pattern `(θ, y)` is `u θ (N^{-1/2} σ · y)`, where `u`
satisfies the integrability conditions for random activation functions. There is no teacher. The
additional energy is `N g(R)`, where `R` is the overlap of `σ` with a fixed configuration `τ` and
`g` is continuous on `[-1, 1]`. For `τ = (1, …, 1)` the overlap is the mean spin, and `g r = h r` is
the uniform external field `h ∑ᵢ σᵢ`.

This is the model with a teacher `τ` for the function `f θ z y = u θ y`, which does not use the
field `z` of the teacher. The limit of the free energy is the supremum over `s ∈ (-1, 1)` of the
variational value at the overlap `s` plus `g s`. In contrast to the general model with a teacher,
the two configurations `± τ` need no separate treatment, also if `u` is not continuous: without a
teacher the mean energy does not depend on the overlap, so their values are limits of lower bounds
for the variational values.

## Main results

* `SpinGlasses.integral_integral_comp_mul_add_sqrt_mul_eq`: the mean energy at every overlap.
* `SpinGlasses.IsIntegrableActivation.tendsto_integral_abs_log_sum_exp_add_overlap_sub`: the limit
  of the free energy with an additional energy `N g(R)`, in `L¹`.
* `SpinGlasses.IsIntegrableActivation.tendsto_integral_abs_log_sum_exp_add_uniform_field_sub`: the
  case of a uniform field.

## References

* No source is known for the formula with a field. OpenAI, *The free energy of the Ising random
  perceptron*, 2026, Theorems 2.3 and 8.3, is the case `g = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open Function (uncurry)
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {u : Θ → ℝ → ℝ}

/-- **A uniform field as an energy of the overlap** with the configuration `(1, …, 1)`. -/
theorem natCast_mul_mul_overlap_one {N : ℕ} (hN : N ≠ 0) (h : ℝ) (σ : Fin N → ℤˣ) :
    N * (h * overlap[N, (1 : Fin N → ℤˣ), σ]) = h * ∑ i, ((σ i : ℤ) : ℝ) := by
  simp only [dotProduct, Pi.one_apply, Units.val_one, Int.cast_one, one_mul]
  field_simp

/-- Without a teacher the mean energy does not depend on the overlap. -/
theorem integral_integral_comp_mul_add_sqrt_mul_eq [SFinite ν]
    (hu : Integrable (uncurry u) (ν.prod (gaussianReal 0 1))) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    ∫ θ, ∫ y, u θ.1 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) =
      ∫ θ, ∫ y, u θ y ∂gaussianReal 0 1 ∂ν := by
  have hT := IsTeacherActivation.measurePreserving_type_field (ν := ν) hs
  exact (integral_prod _ (hT.integrable_comp_of_integrable hu)).symm.trans
    ((hT.integral_comp_of_aestronglyMeasurable hu.aestronglyMeasurable).trans (integral_prod _ hu))

namespace IsIntegrableActivation

variable [IsProbabilityMeasure ν]

/-- **The Parisi formula with an energy of the mean spin.** The energy of `σ` for the pattern
`(θ, y)` is `u θ (N^{-1/2} σ · y)`, where `u` satisfies the integrability conditions for random
activation functions, and `M N / N → α > 0`. The additional energy is `N g(R)`, where `R` is the
overlap of `σ` with the configuration `τ N`, and `g` is continuous on `[-1, 1]`. Then the free
energy per spin converges in `L¹` to the supremum over `s ∈ (-1, 1)` of the variational value at the
overlap `s` plus `g s`. -/
theorem tendsto_integral_abs_log_sum_exp_add_overlap_sub (hu : IsIntegrableActivation ν u) {α : ℝ}
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g overlap[N, τ N, σ] + ∑ i, u (x i).1 patternField[N, σ, (x i).2])) -
      ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν (fun θ _ => u θ) α s + g s)|
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine (IsTeacherActivation.of_isIntegrableActivation hu
    ).tendsto_integral_abs_log_sum_exp_add_overlap_sub_iSup hα hM hg τ fun t ht => ?_
  have h := integral_integral_comp_mul_add_sqrt_mul_eq hu.integrable
    (abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht.le))
  simp only [ht, sub_self, Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ,
    one_smul] at h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h.trans (integral_integral_comp_mul_add_sqrt_mul_eq hu.integrable
    (Ioo_subset_Icc_self hs)).symm

/-- **The Parisi formula for the Ising perceptron in a uniform external field** `h`. The energy of
`σ` is `h ∑ᵢ σᵢ + ∑ₐ u θₐ (N^{-1/2} σ · yₐ)`, where `u` satisfies the integrability conditions for
random activation functions, and `M N / N → α > 0`. Then the free energy per spin converges in `L¹`
to the supremum over the mean spins `s ∈ (-1, 1)` of the variational value at `s` plus `h s`. -/
theorem tendsto_integral_abs_log_sum_exp_add_uniform_field_sub (hu : IsIntegrableActivation ν u)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (h : ℝ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ) + ∑ a, u (x a).1 patternField[N, σ, (x a).2])) -
      ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν (fun θ _ => u θ) α s + h * s)|
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine (hu.tendsto_integral_abs_log_sum_exp_add_overlap_sub hα hM (g := fun s => h * s)
    (by fun_prop) fun _ => 1).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  simp only [natCast_mul_mul_overlap_one hN]

end IsIntegrableActivation

end SpinGlasses
