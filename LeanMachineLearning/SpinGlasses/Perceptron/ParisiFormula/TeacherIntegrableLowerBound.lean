/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLocalIntegrability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherValueSemicontinuity
import Mathlib.Topology.Baire.CompleteMetrizable
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula

/-!
# The lower bound of the formula with a teacher without uniform integrability

Let `f` be a measurable activation function such that `f` and `exp f` are integrable at every single
overlap with the teacher, after an integrable function of the type and the field of the teacher is
subtracted. Then the supremum over the overlaps `s ∈ (-1, 1)` of the variational values is a lower
bound for the limit inferior of the mean free energy per spin.

By Baire's theorem this holds for the values at the overlaps in a dense set
(`SpinGlasses.eventually_residual_eventually_le_integral_freeEnergy`). The variational value is
lower semicontinuous in the overlap, so the supremum over a dense set is the supremum over all
overlaps. The free energy of the configurations with an overlap near one given `s` can have a
different limit, see `TeacherLocalIntegrability.lean`.

## Main results

* `SpinGlasses.isIntegrableActivation_atOverlap`: the integrability conditions at one overlap.
* `SpinGlasses.lowerSemicontinuousOn_teacherParisiValue_of_integrable`: the variational value is
  lower semicontinuous on `(-1, 1)`.
* `SpinGlasses.eventually_iSup_teacherParisiValue_sub_le_integral_freeEnergy`: the lower bound.

## References

* No source is known for these statements.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f h : Θ → ℝ → ℝ → ℝ} {a : Θ × ℝ → ℝ} {α s : ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-- **The integrability conditions at one overlap** `s`: it is enough that `h = f - a` and `exp h`
are integrable at `s`, where `a θ z` is integrable. No exponential moment of `a` is needed. -/
theorem isIntegrableActivation_atOverlap
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν]) :
    IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s] := by
  have h1 : Measurable (uncurry atOverlap[h, s]) := by
    simp only [hh, uncurry_def]
    fun_prop
  simpa only [hh, Prod.mk.eta, sub_add_cancel] using
    (IsIntegrableActivation.of_integrable_exp h1 hi he).add_const hm ha

/-- **The variational value is lower semicontinuous on** `(-1, 1)` if `f` is integrable at every
single overlap in the sense of `isIntegrableActivation_atOverlap`. -/
theorem lowerSemicontinuousOn_teacherParisiValue_of_integrable
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ s ∈ Ioo (-1 : ℝ) 1, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ s ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν]) (hα : 0 ≤ α) :
    LowerSemicontinuousOn (teacherParisiValue ν f α) (Ioo (-1) 1) :=
  lowerSemicontinuousOn_iff.2 fun s hs => (lowerSemicontinuousWithinAt_teacherParisiValue hf
    (isIntegrableActivation_atOverlap hf hm ha hh (hi s hs) (he s hs)) hs hα).mono fun t ht =>
      isIntegrableActivation_atOverlap hf hm ha hh (hi t ht) (he t ht)

/-- **The lower bound of the formula with a teacher** for activation functions that are integrable
at every single overlap. Let `a θ z` be integrable, and let `h = f - a` and `exp h` be integrable at
every overlap `s ∈ [-1, 1]`; no uniformity in `s` is assumed. Let `M N / N → α > 0`. Then the
supremum over `s ∈ (-1, 1)` of the variational values is a lower bound for the limit inferior of the
mean free energy per spin, for all teachers `τ N`. -/
theorem eventually_iSup_teacherParisiValue_sub_le_integral_freeEnergy
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ s ∈ Icc (-1 : ℝ) 1,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν]) (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s) - ε ≤
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ N] x
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) := by
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num, one_pos⟩⟩
  obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ s : Ioo (-1 : ℝ) 1,
    teacherParisiValue ν f α s) (half_pos hε))
  -- an overlap in the dense set with almost the same value
  have h1 := (lowerSemicontinuousOn_iff.1 (lowerSemicontinuousOn_teacherParisiValue_of_integrable
    hf hm ha hh (fun s hs => hi s (Ioo_subset_Icc_self hs))
      (fun s hs => he s (Ioo_subset_Icc_self hs)) hα.le) s s.property)
  have h2 : ∀ᶠ t : Ioo (-1 : ℝ) 1 in 𝓝 s,
      (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s) - ε / 2 < teacherParisiValue ν f α t := by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact (lowerSemicontinuousWithinAt_iff.1 h1 _ hs).comap _
  have : BaireSpace (Ioo (-1 : ℝ) 1) := isOpen_Ioo.baireSpace
  obtain ⟨t, h3, ht⟩ := (h2.and_frequently (mem_closure_iff_frequently.1 (dense_of_mem_residual
    (eventually_residual_eventually_le_integral_freeEnergy hf hm ha hh hi he hα hM τ) s))).exists
  filter_upwards [ht (ε / 2) (half_pos hε)] with N hN
  linarith

end SpinGlasses
