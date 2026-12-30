/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinLowerBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConjugateAboveLevel
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLowerBound
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldPathExtension
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLabels
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperBound

/-!
# The Parisi formula for the Ising perceptron with a teacher

The energy of a configuration `σ` for the pattern `(θ, y)` is
`f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher. This file proves that the upper
bound of `TeacherUpperBound.lean` and the lower bound of `TeacherLowerBound.lean` agree.

* The lower bound is an infimum over all monotone paths with values in `[0, 1]`. The upper bound
  needs a step path on the partition of a cascade with values in `[s², 1)`. Step paths with values
  less than `1` are enough, because the energy is continuous along monotone paths and the conjugate
  is nondecreasing. A path `q` can be replaced by `max q s²`, because this changes neither the
  energy nor the conjugate (`ConjugateAboveLevel.lean`).
* The overlaps `1` and `-1` belong only to the configurations `τ` and `-τ`. The free energy is at
  least the mean energy of one configuration, minus `log 2` per spin.

## Main declarations

* `SpinGlasses.teacherParisiValue`: the variational value at the overlap `s` with the teacher.
* `SpinGlasses.mul_integral_sub_log_two_add_le_iSup_of_tendsto`: the two configurations `± τ` need
  no separate term in the limit if the mean energy is continuous at the overlaps `± 1`.
* `SpinGlasses.tendsto_integral_log_sum_exp_add_overlap`: the limit of the free energy with an
  additional energy `N g(R)`, where `g` is a continuous function of the overlap `R`.
* `SpinGlasses.tendsto_integral_isingPatternFreeEnergy_teacher`: the limit of the free energy, for
  bounded measurable activation functions and all teachers.
* `SpinGlasses.tendsto_integral_isingPatternFreeEnergy_teacher_of_continuousAt`: for activation
  functions that are continuous at the two points `± z`, the limit is the supremum over `(-1, 1)`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3, is the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open Function (Injective comp_def injective_of_subsingleton uncurry)
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f : Θ → ℝ → ℝ → ℝ} {C : ℝ≥0} {α s : ℝ}

/-- **The mean value of the recursion at the overlap** `s` **with the teacher,** for the path `q`:
the pattern has the type `θ` and the field `z` of the teacher, and the residual overlaps are
`(q - s²)⁺ / (1 - s²)`. -/
local notation "teacherEnergyValue[" ν ", " f ", " s ", " q "]" =>
  ∫ θ, monotonePathRecursion (fun y => f (Prod.fst θ) (Prod.snd θ)
    (s * Prod.snd θ + √(1 - s ^ 2) * y)) 1 (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0)
      ∂Measure.prod ν (gaussianReal 0 1)

/-- The conjugate of the field functional at the magnetization `s`. -/
local notation "conj[" s "]" =>
  stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h s)

/-- **The variational value at the overlap `s` with the teacher:** the infimum over the monotone
paths `q` with values in `[0, 1]` of `α 𝔼 V_{θ, z}((q - s²)⁺ / (1 - s²)) + S^s(q)`. Here
`V_{θ, z}` is the value of the recursion for the function `y ↦ f θ z (s z + √(1 - s²) y)`, and `S^s`
is the conjugate of the field functional at the magnetization `s`. -/
noncomputable def teacherParisiValue (ν : Measure Θ) (f : Θ → ℝ → ℝ → ℝ) (α s : ℝ) : ℝ :=
  (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q), ((α * ∫ θ, monotonePathRecursion
    (fun y => f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) 1
      (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0) ∂ν.prod (gaussianReal 0 1) : ℝ) : EReal) +
        stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h s) q).toReal

theorem teacherParisiValue_def (ν : Measure Θ) (f : Θ → ℝ → ℝ → ℝ) (α s : ℝ) :
    teacherParisiValue ν f α s = (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
      ((α * teacherEnergyValue[ν, f, s, q] : ℝ) : EReal) + conj[s] q).toReal := rfl

variable [IsProbabilityMeasure ν]

/-- The mean value of the recursion is bounded by the bound of the energy. -/
private theorem abs_teacherEnergyValue_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hs : s ^ 2 < 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
    |teacherEnergyValue[ν, f, s, q]| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν.prod (gaussianReal 0 1)) (C := (C : ℝ))
    (f := fun θ => monotonePathRecursion (fun y => f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) 1
      fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0) (ae_of_all _ fun θ =>
        abs_monotonePathRecursion_le
      (measurable_uncurry_overlap hf s).of_uncurry_left (fun y => hC θ.1 θ.2 _) (hq.max_sub_div hs))

/-- The conjugate at a magnetization in `(-1, 1)` is at least `-log 2`, by the zero path. -/
private theorem neg_log_two_le_stepPathConjugate_magnetization (hs : s ∈ Ioo (-1) 1) (q : ℝ → ℝ) :
    ((-Real.log 2 : ℝ) : EReal) ≤ conj[s] q := by
  refine (EReal.coe_le_coe_iff.2 ?_).trans (le_stepPathConjugate _ q isStepPath_zero)
  set e := magnetizationField 1 (fun p => p) (fun _ => 0) s with he
  have h1 := abs_sub_le_isingFieldFunctionalWithField isStepPath_zero e
  have h2 := (le_abs_self _).trans ((abs_mul e s).trans_le
    (mul_le_of_le_one_right (abs_nonneg _) (abs_lt.2 hs).le))
  rw [magnetizationFieldFunctional_eq _ _ _ hs, ← he, stepPath_const_zero]
  simp only [zero_mul, intervalIntegral.integral_zero, zero_div, sub_zero, add_zero] at h1 ⊢
  linarith

omit [IsProbabilityMeasure ν] in
/-- **The variational value at an overlap in `(-1, 1)` is finite** if the mean value of the
recursion is bounded by a constant `C` for all paths. It is the infimum in `[-∞, ∞]`, and it lies
between `-α C - log 2` and `α C`. -/
theorem coe_teacherParisiValue_and_mem_Icc_of_forall_abs_le {C : ℝ} (hs : s ∈ Ioo (-1) 1)
    (hC : ∀ q, IsMonotonePath 1 q → |teacherEnergyValue[ν, f, s, q]| ≤ C) :
    (teacherParisiValue ν f α s : EReal) = (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
      ((α * teacherEnergyValue[ν, f, s, q] : ℝ) : EReal) + conj[s] q) ∧
        teacherParisiValue ν f α s ∈ Icc (-(|α| * C) - Real.log 2) (|α| * C) := by
  have hV {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) : |α * teacherEnergyValue[ν, f, s, q]| ≤ |α| * C :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC q hq) (abs_nonneg α))
  have hzero := isStepPath_zero.isMonotonePath (zero_le_one (α := ℝ))
  have hup : conj[s] (stepPath 1 (fun p => p) fun _ => 0) ≤ 0 := by
    refine iSup₂_le fun k ζ => iSup₂_le fun h hh => EReal.coe_nonpos.2 ?_
    have h1 := magnetizationFieldFunctional_le k ζ h hs 0
    rw [isingFieldFunctionalWithField_zero hh] at h1
    have := isingFieldFunctional_nonpos hh
    simp only [stepPath_const_zero, mul_zero, intervalIntegral.integral_zero, zero_div]
    linarith
  set I : EReal := ⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
    ((α * teacherEnergyValue[ν, f, s, q] : ℝ) : EReal) + conj[s] q with hI
  have h1 : ((-(|α| * C) - Real.log 2 : ℝ) : EReal) ≤ I := le_iInf₂ fun q hq => by
    rw [sub_eq_add_neg, EReal.coe_add]
    exact add_le_add (EReal.coe_le_coe_iff.2 (neg_le_of_abs_le (hV hq)))
      (neg_log_two_le_stepPathConjugate_magnetization hs q)
  have h2 : I ≤ ((|α| * C : ℝ) : EReal) := (iInf₂_le _ hzero).trans
    ((add_le_add (EReal.coe_le_coe_iff.2 (le_of_abs_le (hV hzero))) hup).trans_eq (add_zero _))
  have h3 : (teacherParisiValue ν f α s : EReal) = I :=
    EReal.coe_toReal (h2.trans_lt (EReal.coe_lt_top _)).ne ((EReal.bot_lt_coe _).trans_le h1).ne'
  exact ⟨h3, EReal.coe_le_coe_iff.1 (h1.trans_eq h3.symm),
    EReal.coe_le_coe_iff.1 (h3.trans_le h2)⟩

/-- **The variational value at an overlap in `(-1, 1)` is finite** for bounded activation functions.
It is the infimum in `[-∞, ∞]`, and it lies between `-α C - log 2` and `α C`. -/
theorem coe_teacherParisiValue_and_mem_Icc
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hs : s ∈ Ioo (-1) 1) :
    (teacherParisiValue ν f α s : EReal) = (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
      ((α * teacherEnergyValue[ν, f, s, q] : ℝ) : EReal) + conj[s] q) ∧
        teacherParisiValue ν f α s ∈ Icc (-(|α| * C) - Real.log 2) (|α| * C) :=
  coe_teacherParisiValue_and_mem_Icc_of_forall_abs_le hs fun _ hq =>
    abs_teacherEnergyValue_le hf hC ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)) hq

omit [IsProbabilityMeasure ν] in
/-- **The variational value is nondecreasing in the first term.** If the first term for `f` is at
most the first term for `g` plus `d` for all paths, then the same holds for the variational values.
The bounds `C` and `C'` are only used to know that the values are finite. -/
theorem teacherParisiValue_le_add_of_forall_le {g : Θ → ℝ → ℝ → ℝ} {C C' d : ℝ}
    (hs : s ∈ Ioo (-1) 1) (hC : ∀ q, IsMonotonePath 1 q → |teacherEnergyValue[ν, f, s, q]| ≤ C)
    (hC' : ∀ q, IsMonotonePath 1 q → |teacherEnergyValue[ν, g, s, q]| ≤ C')
    (h : ∀ q, IsMonotonePath 1 q →
      α * teacherEnergyValue[ν, f, s, q] ≤ α * teacherEnergyValue[ν, g, s, q] + d) :
    teacherParisiValue ν f α s ≤ teacherParisiValue ν g α s + d := by
  refine sub_le_iff_le_add.1 (EReal.coe_le_coe_iff.1 ?_)
  rw [EReal.coe_sub, (coe_teacherParisiValue_and_mem_Icc_of_forall_abs_le hs hC).1,
    (coe_teacherParisiValue_and_mem_Icc_of_forall_abs_le hs hC').1]
  refine le_iInf₂ fun q hq => (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).2 ((iInf₂_le q hq).trans ?_)
  rw [add_right_comm, ← EReal.coe_add]
  exact add_le_add_left (EReal.coe_le_coe_iff.2 (h q hq)) _

omit [IsProbabilityMeasure ν] in
/-- **The variational value depends continuously on the first term.** If the first terms for `f` and
`g` differ by at most `d` for all paths, then the variational values differ by at most `d`. The
bounds `C` and `C'` are only used to know that the values are finite. -/
theorem abs_teacherParisiValue_sub_le_of_forall_abs_le {g : Θ → ℝ → ℝ → ℝ} {C C' d : ℝ}
    (hs : s ∈ Ioo (-1) 1) (hC : ∀ q, IsMonotonePath 1 q → |teacherEnergyValue[ν, f, s, q]| ≤ C)
    (hC' : ∀ q, IsMonotonePath 1 q → |teacherEnergyValue[ν, g, s, q]| ≤ C')
    (h : ∀ q, IsMonotonePath 1 q →
      |α * teacherEnergyValue[ν, f, s, q] - α * teacherEnergyValue[ν, g, s, q]| ≤ d) :
    |teacherParisiValue ν f α s - teacherParisiValue ν g α s| ≤ d := by
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (teacherParisiValue_le_add_of_forall_le hs hC hC'
      fun q hq => by linarith [(abs_le.1 (h q hq)).2]),
    sub_le_iff_le_add'.2 (teacherParisiValue_le_add_of_forall_le hs hC' hC
      fun q hq => by linarith [(abs_le.1 (h q hq)).1])⟩

/-- The variational values at the overlaps in `(-1, 1)` have a common upper bound. -/
theorem bddAbove_range_teacherParisiValue
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (α : ℝ) : BddAbove (range fun s : Ioo (-1 : ℝ) 1 => teacherParisiValue ν f α s) :=
  ⟨|α| * C, forall_mem_range.2 fun s => (coe_teacherParisiValue_and_mem_Icc hf hC s.property).2.2⟩

/-- The sums of the variational values and a continuous function of the overlap have a common upper
bound. -/
theorem bddAbove_range_teacherParisiValue_add
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) (α : ℝ) :
    BddAbove (range fun s : Ioo (-1 : ℝ) 1 => teacherParisiValue ν f α s + g s) := by
  obtain ⟨b, hb⟩ := bddAbove_range_teacherParisiValue (ν := ν) hf hC α
  obtain ⟨b', hb'⟩ := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  refine ⟨b + b', ?_⟩
  rintro _ ⟨s, rfl⟩
  exact add_le_add (hb ⟨s, rfl⟩) (hb' ⟨s, Ioo_subset_Icc_self s.property, rfl⟩)

/-- **The variational value is at least the value of one configuration** with the overlap `s`: it is
at least `α m(s) - log 2`, where `m(s)` is the mean energy of a pattern. The function `f` satisfies
the integrability conditions at the overlap `s`. -/
theorem mul_meanEnergy_sub_log_two_le_teacherParisiValue
    (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) fun θ y =>
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) (hs : s ∈ Ioo (-1) 1) (hα : 0 ≤ α) :
    α * ∫ θ, ∫ y, f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1
      ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤ teacherParisiValue ν f α s := by
  have hs2 : s ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)
  rw [← EReal.coe_le_coe_iff, (coe_teacherParisiValue_and_mem_Icc_of_forall_abs_le hs fun q hq =>
    hf.abs_integral_monotonePathRecursion_le (hq.max_sub_div hs2)).1, sub_eq_add_neg, EReal.coe_add]
  refine le_iInf₂ fun q hq => add_le_add (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left ?_ hα))
    (neg_log_two_le_stepPathConjugate_magnetization hs q)
  exact integral_mono_ae hf.integrable.integral_prod_left
    (hf.integrable_monotonePathRecursion (hq.max_sub_div hs2))
    (hf.ae_monotonePathRecursion_mem_Icc.mono fun θ hθ => (hθ _ (hq.max_sub_div hs2)).1)

/-- **The end conditions.** Let `t = ± 1`, let `f` satisfy the integrability conditions at every
overlap in `(-1, 1)`, and let the mean energy at the overlap `s` converge to `𝔼 f θ z (t z)` as
`s → t`. Let `e` be continuous at `t` from the inside, and let `teacherParisiValue ν f α s + e s` be
bounded above. Then the value `α 𝔼 f θ z (t z) - log 2 + e t` of the configuration `t τ` is at most
the supremum of `teacherParisiValue ν f α s + e s` over `s ∈ (-1, 1)`. -/
theorem mul_integral_sub_log_two_add_le_iSup_of_tendsto (hfi : ∀ s ∈ Ioo (-1 : ℝ) 1,
      IsIntegrableActivation (ν.prod (gaussianReal 0 1)) fun θ y =>
        f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) (hα : 0 ≤ α) {e : ℝ → ℝ}
    (hb : BddAbove (range fun s : Ioo (-1 : ℝ) 1 => teacherParisiValue ν f α s + e s)) {t : ℝ}
    (ht : t ^ 2 = 1) (he : ContinuousWithinAt e (Ioo (-1) 1) t)
    (hlim : Tendsto (fun s => ∫ θ, ∫ y, f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1
      ∂ν.prod (gaussianReal 0 1)) (𝓝[Ioo (-1) 1] t)
        (𝓝 (∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1)))) :
    α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e t ≤
      ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + e s) := by
  have ht1 : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht.le)
  have := mem_closure_iff_nhdsWithin_neBot.1 (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1) ▸ ht1)
  refine le_of_tendsto (((hlim.const_mul α).sub_const _).add he) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (add_le_add_left
    (mul_meanEnergy_sub_log_two_le_teacherParisiValue (hfi s hs) hs hα) _).trans
      (le_ciSup hb ⟨s, hs⟩)

/-- The residual path `(q - c) / (1 - c)` of a path `q` with values in `[c, 1)` on the partition of
a cascade is a step path. If `q` is the maximum of `p` and `c`, then it is `(p - c)⁺ / (1 - c)`. -/
private theorem residual_stepPath {r : ℕ} {ζ : ℕ → ℝ} {q : Fin (r + 1) → ℝ} {c : ℝ} {p : ℝ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hq0 : c ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    (hpath : stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q)
      =ᵐ[volume.restrict (Ioo 0 1)] fun u => max (p u) c) :
    IsStepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath fun i => (q i - c) / (1 - c)) ∧
      extendFieldPath (fun i => (q i - c) / (1 - c)) (r + 1) ≤ 1 ∧
      stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath fun i => (q i - c) / (1 - c))
        =ᵐ[volume.restrict (Ioo 0 1)] fun u => max ((p u - c) / (1 - c)) 0 := by
  have hc : 0 < 1 - c := sub_pos.2 hc1
  have hst := isStepPath_extendFieldPath hζ0 hζ1 hmono (h := fun i => (q i - c) / (1 - c))
    (div_nonneg (sub_nonneg.2 hq0) hc.le)
    fun a b hab => div_le_div_of_nonneg_right (sub_le_sub_right (hqm hab) _) hc.le
  refine ⟨hst, (extendFieldPath_succ _ (Fin.last r)).trans_le ((div_le_one hc).2
    (sub_le_sub_right hql.le _)), ?_⟩
  filter_upwards [hpath, ae_restrict_mem measurableSet_Ioo] with u hu hu'
  obtain ⟨i, hi, hui⟩ := hst.exists_mem_Ico ⟨hu'.1.le, hu'.2⟩
  rw [(isStepPath_extendFieldPath hζ0 hζ1 hmono (hc0.trans hq0) hqm).stepPath_of_mem_Ico hi hui,
    extendFieldPath_succ q ⟨i, hi⟩] at hu
  calc _ = (q ⟨i, hi⟩ - c) / (1 - c) :=
        (hst.stepPath_of_mem_Ico hi hui).trans (extendFieldPath_succ _ ⟨i, hi⟩)
    _ = max (p u - c) 0 / (1 - c) := by rw [hu, ← max_sub_sub_right, sub_self]
    _ = _ := by rw [← max_div_div_right hc.le, zero_div]

/-- **The variational value is attained up to `ε` by the paths of the upper bound:** step paths on
the partition of a cascade with values in `[s², 1)`. -/
theorem exists_cascadePartition_add_le_teacherParisiValue
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hs : s ^ 2 < 1) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (ζ : ℕ → ℝ) (q : Fin (r + 1) → ℝ) (S : ℝ),
      (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧ StrictMonoOn ζ (Set.Iio r) ∧ s ^ 2 ≤ q 0 ∧
      Monotone q ∧ q (Fin.last r) < 1 ∧
      (∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
        magnetizationFieldFunctional (r + 1) cascadePartition[r, ζ] (extendFieldPath h) s +
          (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S) ∧
      α * ∫ θ, stepPathRecursion (fun y => f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) 1 (r + 1)
          cascadePartition[r, ζ] (extendFieldPath fun i => (q i - s ^ 2) / (1 - s ^ 2))
            ∂ν.prod (gaussianReal 0 1) + S ≤ teacherParisiValue ν f α s + ε := by
  have hs1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one s).1 hs)
  have hFm := measurable_uncurry_overlap hf s
  have hlt := (coe_teacherParisiValue_and_mem_Icc (ν := ν) (α := α) hf hC hs1).1.symm.trans_lt
    (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε))
  obtain ⟨q₀, h⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hq₀, h⟩ := iInf_lt_iff.1 h
  have hV : IsPathContinuous 1 fun q => α * teacherEnergyValue[ν, f, s, q] := by
    refine .const_mul (V := fun q => teacherEnergyValue[ν, f, s, q]) (fun q p hq hp hlim => ?_) α
    exact isPathContinuous_integral_monotonePathRecursion (ν := ν.prod (gaussianReal 0 1)) hFm
      (fun θ y => hC θ.1 θ.2 _) (fun n => (hq n).max_sub_div hs) (hp.max_sub_div hs)
        (hlim.mono fun u hu => ((hu.sub_const _).div_const _).max tendsto_const_nhds)
  obtain ⟨k, ξ, p, hp, hp1, h⟩ := hV.exists_isStepPath_lt_one_add_lt _ hq₀ h
  obtain ⟨r, ζ, q, hζ0, hζ1, hmono, hq0, hqm, hql, hpath⟩ :=
    hp.exists_cascadePartition_max hp1 (sq_nonneg s) hs
  have hconj : conj[s] (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q)) =
      conj[s] (stepPath k ξ p) := (stepPathConjugate_congr_ae _ hpath).trans
    (stepPathConjugate_magnetizationFieldFunctional_max_sq hs1 (hp.isMonotonePath le_rfl))
  have htop : conj[s] (stepPath k ξ p) ≠ ⊤ := fun ht => by
    rw [ht, EReal.coe_add_top] at h
    exact not_top_lt h
  lift conj[s] (stepPath k ξ p) to ℝ using ⟨htop, stepPathConjugate_ne_bot _ _⟩ with S hS
  refine ⟨r, ζ, q, S, hζ0, hζ1, hmono, hq0, hqm, hql, fun g hg0 hgm => ?_, ?_⟩
  · have h1 := le_stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h s)
      (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))
        (isStepPath_extendFieldPath hζ0 hζ1 hmono hg0 hgm)
    rw [hconj, EReal.coe_le_coe_iff, integral_stepPath_extendFieldPath_mul hζ0 hζ1 hmono hg0 hgm
      ((sq_nonneg s).trans hq0) hqm, div_eq_inv_mul] at h1
    simpa using h1
  · obtain ⟨hst, hst1, he⟩ := residual_stepPath hζ0 hζ1 hmono (sq_nonneg s) hs hq0 hqm hql hpath
    have hrec (θ : Θ × ℝ) := (monotonePathRecursion_stepPath (hFm.of_uncurry_left (x := θ))
      (isBigO_one_add_abs_of_forall_abs_le fun y => hC θ.1 θ.2 _) hst hst1).symm.trans
        (monotonePathRecursion_congr_ae hFm.of_uncurry_left
          (isBigO_one_add_abs_of_forall_abs_le fun y => hC θ.1 θ.2 _) (hst.isMonotonePath hst1)
            ((hp.isMonotonePath hp1.le).max_sub_div hs) he)
    simp only [hrec]
    exact (EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_add])).le

/-- The configurations `± τ` have the overlaps `± 1` with `τ`. -/
theorem exists_overlap_eq_of_sq_eq_one {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) {t : ℝ}
    (ht : t ^ 2 = 1) : ∃ σ : Fin N → ℤˣ, overlap[N, τ, σ] = t := by
  have hself := inv_mul_units_dotProduct_self (c := (N : ℝ)) (by simp) (Nat.cast_ne_zero.2 hN) τ
  rcases eq_or_eq_neg_of_sq_eq_sq t 1 (by rw [ht, one_pow]) with rfl | rfl
  · exact ⟨τ, hself⟩
  · refine ⟨fun i => -τ i, ?_⟩
    rw [← hself, ← mul_neg, ← dotProduct_neg]
    congr 2
    funext i
    simp

/-- **The mean energy of a configuration.** If `f` is integrable at the overlap `t` of `σ` and the
teacher `τ`, then the energy of `σ` for `M` patterns is integrable, and its mean is `M` times the
mean of `f θ z (t z + √(1 - t²) y)`. -/
theorem integrable_and_integral_sum_teacherEnergy
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ σ : Fin N → ℤˣ) (h : Integrable (uncurry fun (θ : Θ × ℝ) y => f θ.1 θ.2
      (overlap[N, τ, σ] * θ.2 + √(1 - overlap[N, τ, σ] ^ 2) * y))
        ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1))) :
    Integrable (fun x : Fin M → Θ × (Fin N → ℝ) => ∑ i, teacherEnergy[N, f, τ] σ (x i))
      (Measure.pi fun _ => typedPatternLaw[ν, N]) ∧
    ∫ x, ∑ i, teacherEnergy[N, f, τ] σ (x i) ∂Measure.pi (fun _ : Fin M => typedPatternLaw[ν, N]) =
      M * ∫ θ, ∫ y, f θ.1 θ.2 (overlap[N, τ, σ] * θ.2 + √(1 - overlap[N, τ, σ] ^ 2) * y)
        ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) := by
  obtain ⟨T, hT, hTr⟩ := exists_measurePreserving_teacherEnergy_resampled ν hN τ M
  have hm : Measurable fun x : Fin M → Θ × (Fin N → ℝ) => ∑ i, teacherEnergy[N, f, τ] σ (x i) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_teacherEnergy hf τ σ).comp (measurable_pi_apply i)
  have hid := identDistrib_resampledEnergy (ν := ν) hf hN τ σ
  have h1 := hid.integrable_iff.2 h
  constructor
  · refine (hT.integrable_comp hm.aestronglyMeasurable).1 ?_
    simp only [comp_def, hTr]
    exact integrable_sum_comp_eval fun _ => h1
  · rw [← hT.integral_comp_of_aestronglyMeasurable hm.aestronglyMeasurable]
    simp only [hTr]
    refine (integral_pi_sum_eval_eq_card_smul _ _ h1).trans ?_
    rw [hid.integral_eq, Fintype.card_fin, smul_eq_mul]
    exact congrArg _ (integral_prod _ h)

/-- **The free energy is integrable** if `f` is integrable at every overlap in `[-1, 1]`. -/
theorem integrable_isingPatternFreeEnergy_teacher
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry fun (θ : Θ × ℝ) y =>
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)))
    {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ) :
    Integrable (fun x => isingPatternFreeEnergy teacherEnergy[N, f, τ] x)
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  simp only [isingPatternFreeEnergy_eq_log_sum_exp]
  exact integrable_log_sum_exp fun σ => (integrable_const _).add
    (integrable_and_integral_sum_teacherEnergy hf hN M τ σ (hi _ (abs_le.1
      (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp) τ σ)))).1

/-- **A union bound for the energies of one configuration.** The probability that the energy of the
configuration `σ` is in the measurable set `S` for at least one of `M` patterns is at most `M` times
the probability that `f θ z (s z + √(1 - s²) y)` is in `S`, where `s` is the overlap of `σ` and the
teacher `τ`. -/
theorem measureReal_exists_teacherEnergy_mem_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ σ : Fin N → ℤˣ) {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).real
        {x | ∃ i, teacherEnergy[N, f, τ] σ (x i) ∈ S} ≤
      M * ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)).real {y | f y.1.1 y.1.2
        (overlap[N, τ, σ] * y.1.2 + √(1 - overlap[N, τ, σ] ^ 2) * y.2) ∈ S} := by
  obtain ⟨T, hT, hTr⟩ := exists_measurePreserving_teacherEnergy_resampled ν hN τ M
  have hE (i : Fin M) : MeasurableSet {x : Fin M → Θ × (Fin N → ℝ) |
      teacherEnergy[N, f, τ] σ (x i) ∈ S} :=
    ((measurable_teacherEnergy hf τ σ).comp (measurable_pi_apply i)) hS
  refine (measureReal_le_card_mul_of_forall_exists Finset.univ
    (s := {x : Fin M → Θ × (Fin N → ℝ) | ∃ i, teacherEnergy[N, f, τ] σ (x i) ∈ S})
    (t := fun i => {x | teacherEnergy[N, f, τ] σ (x i) ∈ S}) (fun x hx =>
      hx.imp fun i hi => ⟨Finset.mem_univ i, hi⟩) fun i _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin])
  have h1 := (measurePreserving_eval
    (fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) i).measureReal_preimage
      ((measurable_resampledEnergy hf τ σ) hS).nullMeasurableSet
  have h2 := (identDistrib_resampledEnergy (ν := ν) hf hN τ σ).measure_mem_eq hS
  rw [← hT.measureReal_preimage (hE i).nullMeasurableSet]
  simp only [preimage_ofPred_eq, hTr]
  exact (h1.trans (congrArg ENNReal.toReal h2)).le

/-- **The free energy is probably at least `-log 2`** if the energy of a pattern at one
configuration `σ` is probably zero: the free energy per spin is less than `-log 2` with a
probability of at most `M` times the probability that `f θ z (s z + √(1 - s²) y)` is not zero, where
`s` is the overlap of `σ` and the teacher `τ`. -/
theorem measureReal_freeEnergy_lt_neg_log_two_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ σ : Fin N → ℤˣ) :
    (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).real
        {x | (N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ] x < -Real.log 2} ≤
      M * ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)).real {y | f y.1.1 y.1.2
        (overlap[N, τ, σ] * y.1.2 + √(1 - overlap[N, τ, σ] ^ 2) * y.2) ∈ ({0} : Set ℝ)ᶜ} := by
  refine (measureReal_mono fun x hx => ?_).trans
    (measureReal_exists_teacherEnergy_mem_le hf hN M τ σ (measurableSet_singleton (0 : ℝ)).compl)
  by_contra hn
  have h1 (i : Fin M) : teacherEnergy[N, f, τ] σ (x i) = 0 := not_not.1 fun hi => hn ⟨i, hi⟩
  have h2 := sum_sub_mul_log_two_le_isingPatternFreeEnergy teacherEnergy[N, f, τ] x σ
  simp only [h1, Finset.sum_const_zero, zero_sub] at h2
  refine (mem_ofPred_eq ▸ hx).not_ge ?_
  calc -Real.log 2 = (N : ℝ)⁻¹ * -(N * Real.log 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The energy of a configuration for `M` patterns is integrable if `f` is integrable at every
overlap in `[-1, 1]`. -/
private theorem integrable_sum_teacherEnergy_of_integrable
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry fun (θ : Θ × ℝ) y =>
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)))
    {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ σ : Fin N → ℤˣ) :
    Integrable (fun x : Fin M → Θ × (Fin N → ℝ) => ∑ i, teacherEnergy[N, f, τ] σ (x i))
      (Measure.pi fun _ => typedPatternLaw[ν, N]) :=
  (integrable_and_integral_sum_teacherEnergy hf hN M τ σ (hi _ (abs_le.1
    (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp) τ σ)))).1

/-- **A lower bound by some of the configurations.** Let `f` be integrable at every overlap in
`[-1, 1]`, let `ι` be an injective family of configurations, and let `g (R) ≥ c` for the overlap `R`
of each of them with the teacher `τ`. Then the free energy per spin with the additional energy
`N g(R)` is at least `c - log 2` plus the free energy per spin of these configurations. -/
theorem sub_log_two_add_le_integral_log_sum_exp_add_overlap
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry fun (θ : Θ × ℝ) y =>
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)))
    {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ) {T : Type*} [Fintype T] [Nonempty T]
    {ι : T → Fin N → ℤˣ} (hι : Injective ι) {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ t, c ≤ g overlap[N, τ, ι t]) :
    c - Real.log 2 + (N : ℝ)⁻¹ * ∫ x, Real.log (∑ t,
        Real.exp (∑ i, teacherEnergy[N, f, τ] (ι t) (x i)))
          ∂Measure.pi (fun _ : Fin M => typedPatternLaw[ν, N]) ≤
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (N * g overlap[N, τ, σ] +
        ∑ i, teacherEnergy[N, f, τ] σ (x i)))
          ∂Measure.pi (fun _ : Fin M => typedPatternLaw[ν, N]) := by
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hE (σ : Fin N → ℤˣ) := integrable_sum_teacherEnergy_of_integrable (ν := ν) hf hi hN M τ σ
  have h := integral_log_sum_exp_le_add_of_injective
    (ν := Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])
    (E := fun x t => ∑ i, teacherEnergy[N, f, τ] (ι t) (x i))
    (H := fun x σ => -Real.log (2 ^ N) +
      (N * g overlap[N, τ, σ] + ∑ i, teacherEnergy[N, f, τ] σ (x i)))
    (fun t => hE (ι t)) (fun σ => (integrable_const _).add ((integrable_const _).add (hE σ))) hι
    (k := N * Real.log 2 - N * c) fun x t => by
      beta_reduce
      rw [Real.log_pow]
      linarith only [mul_le_mul_of_nonneg_left (hg t) hN1.le]
  simp only [log_inv_two_pow_mul_sum_exp]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 h)
    (inv_pos.2 hN1).le)
  field_simp
  ring

/-- **The free energy is at least the value of one configuration** `σ`, which has the overlap `t`
with the teacher `τ`. The function `f` is integrable at every overlap in `[-1, 1]`, and there is an
additional energy `N g(R)` of the overlap `R`. -/
theorem sub_log_two_add_apply_le_integral_log_sum_exp_add_overlap
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry fun (θ : Θ × ℝ) y =>
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)))
    {N : ℕ} (hN : N ≠ 0) (M : ℕ) (g : ℝ → ℝ) (τ σ : Fin N → ℤˣ) {t : ℝ}
    (ht : (N : ℝ)⁻¹ * ((fun i => ((τ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ)) = t) :
    (M : ℝ) / N * ∫ θ, ∫ y, f θ.1 θ.2 (t * θ.2 + √(1 - t ^ 2) * y) ∂gaussianReal 0 1
        ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g t ≤
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (N * g overlap[N, τ, σ] +
        ∑ i, teacherEnergy[N, f, τ] σ (x i)))
          ∂Measure.pi (fun _ : Fin M => typedPatternLaw[ν, N]) := by
  subst ht
  have h := sub_log_two_add_le_integral_log_sum_exp_add_overlap (ν := ν) hf hi hN M τ
    (ι := fun _ : Unit => σ) (injective_of_subsingleton _) (g := g) fun _ => le_rfl
  simp only [Finset.univ_unique, Finset.sum_singleton, Real.log_exp] at h
  rw [(integrable_and_integral_sum_teacherEnergy (ν := ν) hf hN M τ σ (hi _ (abs_le.1
    (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp) τ σ)))).2] at h
  refine (le_of_eq ?_).trans h
  ring

/-- The free energy is at least the value of one configuration: the case without an additional
energy of the overlap. -/
theorem sub_log_two_le_integral_isingPatternFreeEnergy_teacher
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry fun (θ : Θ × ℝ) y =>
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)))
    {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ σ : Fin N → ℤˣ) {t : ℝ}
    (ht : (N : ℝ)⁻¹ * ((fun i => ((τ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ)) = t) :
    (M : ℝ) / N * ∫ θ, ∫ y, f θ.1 θ.2 (t * θ.2 + √(1 - t ^ 2) * y) ∂gaussianReal 0 1
        ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ] x
        ∂Measure.pi (fun _ : Fin M => typedPatternLaw[ν, N]) := by
  simpa only [isingPatternFreeEnergy_def, mul_zero, zero_add, add_zero] using
    sub_log_two_add_apply_le_integral_log_sum_exp_add_overlap (ν := ν) hf hi hN M (fun _ => 0) τ σ
      ht

/-- A bounded measurable function is integrable at every overlap. -/
private theorem integrable_uncurry_overlap
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C) (s : ℝ) :
    Integrable (uncurry fun (θ : Θ × ℝ) y => f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y))
      ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) :=
  .of_bound (measurable_uncurry_overlap hf s).aestronglyMeasurable C (ae_of_all _ fun _ => hC _ _ _)

/-- **The lower bound at an overlap in `(-1, 1)`,** with an additional energy `N g(R)`. If
`a < teacherParisiValue ν f α s + g s`, then eventually `a` is less than the free energy per
spin. -/
private theorem eventually_lt_integral_log_sum_exp_add_overlap {Θ : Type} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hC : ∀ θ z y, |f θ z y| ≤ C) {a : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ)
    (ha : a < teacherParisiValue ν f α s + g s) :
    ∀ᶠ N : ℕ in atTop, a < (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (N * g overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) := by
  have hε : 0 < (teacherParisiValue ν f α s + g s - a) / 2 := half_pos (sub_pos.2 ha)
  have hs1 := Ioo_subset_Icc_self hs
  obtain ⟨ρ, hρ, hgρ⟩ := Metric.mem_nhdsWithin_iff.1
    ((hg s hs1).tendsto.eventually (lt_mem_nhds (sub_lt_self (g s) hε)))
  have h := eventually_le_integral_log_sum_exp_slice (ν := ν) (α := α)
    (c := Real.log 2 + teacherParisiValue ν f α s) hf hC (abs_lt.2 hs) (fun q hq => ?_)
      (half_pos hε)
  · have hlim : Tendsto (fun N : ℕ => (N, M N)) atTop
        (comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α)) :=
      tendsto_comap_iff.2 (tendsto_id.prodMk hM)
    filter_upwards [hlim.eventually h, eventually_ne_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually (gt_mem_nhds hρ)] with N hN hN0 hNρ
    obtain ⟨σ₀, hσ₀⟩ := exists_overlap_mem_Icc hN0 (τ N) hs1
    have : Nonempty overlapSlice[N, τ N, s, s + 2 / N] := ⟨⟨σ₀, hσ₀⟩⟩
    have h1 := sub_log_two_add_le_integral_log_sum_exp_add_overlap (ν := ν) hf
      (fun t _ => integrable_uncurry_overlap hf hC t) hN0 (M N) (τ N)
      (ι := fun σ : overlapSlice[N, τ N, s, s + 2 / N] => σ.val) Subtype.val_injective (g := g)
      (c := g s - (teacherParisiValue ν f α s + g s - a) / 2) fun σ => (hgρ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 σ.property.1)]
        linarith [σ.property.2], abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) (τ N)
          σ.val)⟩ : g s - _ < g _).le
    linarith [hN (τ N)]
  · rw [add_sub_add_left_eq_sub, EReal.coe_sub]
    refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 ?_
    rw [(coe_teacherParisiValue_and_mem_Icc (ν := ν) (α := α) hf hC hs).1, add_comm]
    exact iInf₂_le q hq

/-- The Parisi formula with a teacher and an additional energy of the overlap, if the types of the
patterns are in a space in `Type`. The general case follows from
`Measurable.exists_eq_measurable_comp_prodMap`. -/
private theorem tendsto_integral_log_sum_exp_add_overlap_type_zero {Θ : Type}
    [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hC : ∀ θ z y, |f θ z y| ≤ C) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
      (𝓝 (max (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + g s))
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g 1)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g (-1))))) := by
  have hbdd := bddAbove_range_teacherParisiValue_add (ν := ν) hf hC hg α
  -- the weight `2 ^ (-N)` as a part of the energy, and an independent field of the teacher
  have hform (N : ℕ) (hN : N ≠ 0) : ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) =
      ∫ x, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (-Real.log (2 ^ N) +
        N * g overlap[N, (1 : Fin N → ℤˣ), σ] +
          ∑ a, resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x a)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) := by
    simp only [log_inv_two_pow_mul_sum_exp, ← add_assoc]
    exact integral_log_sum_exp_add_overlap_eq hf hN (M N) (τ N) fun r =>
      -Real.log (2 ^ N) + N * g r
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hone (t : ℝ) (ht : t ^ 2 = 1)
        (hat : a < α * ∫ θ, ∫ y, f θ.1 θ.2 (t * θ.2 + √(1 - t ^ 2) * y) ∂gaussianReal 0 1
          ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g t) :
        ∀ᶠ N : ℕ in atTop, a < (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
          Real.exp (N * g overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i)))
            ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) := by
      filter_upwards [(((hM.mul_const _).sub_const _).add_const _).eventually (lt_mem_nhds hat),
        eventually_ne_atTop 0] with N hN hN0
      obtain ⟨σ, hσ⟩ := exists_overlap_eq_of_sq_eq_one hN0 (τ N) ht
      exact hN.trans_le (sub_log_two_add_apply_le_integral_log_sum_exp_add_overlap hf
        (fun t _ => integrable_uncurry_overlap hf hC t) hN0 (M N) g (τ N) σ hσ)
    rcases lt_max_iff.1 ha with ha | ha
    · have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
      obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup ha
      exact eventually_lt_integral_log_sum_exp_add_overlap hf hC s.property hM hg τ hs
    · rcases lt_max_iff.1 ha with ha | ha
      · exact hone 1 (one_pow 2) (by simpa using ha)
      · exact hone (-1) (by norm_num) (by simpa using ha)
  · have h := eventually_integral_log_sum_exp_add_overlap_resampled_le (ν := ν)
      (B := max (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + g s)) _) hf hC hM hg
      (fun s hs t ht hlim ε hε => ?_) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) (half_pos (sub_pos.2 ha))
    · filter_upwards [h, eventually_ne_atTop 0] with N hN hN0
      rw [hform N hN0]
      linarith
    · have hsup := (le_ciSup hbdd ⟨s, abs_lt.1 ((sq_lt_one_iff_abs_lt_one s).1 hs)⟩).trans
        (le_max_left _ (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g 1)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g (-1))))
      obtain ⟨r, ζ, q, S, hζ0, hζ1, hmono, q0, hqm, hql, hS, hle⟩ :=
        exists_cascadePartition_add_le_teacherParisiValue (ν := ν) hf hC hs α (half_pos hε)
      filter_upwards [eventually_integral_log_sum_overlap_one_le_cascade_stepPath (ν := ν) hζ0 hζ1
        hmono hs hlim ht q0 hqm hql hf hC hS hα hM (half_pos hε)] with N hN
      rw [integral_log_sum_overlap_one_eq_sliceMean hf] at hN
      linarith

omit [IsProbabilityMeasure ν] in
/-- **The variational value depends only on the law of the activation function:** it does not change
if the type `θ` is replaced by a label `t θ`, and the activation function depends only on the
label. -/
theorem teacherParisiValue_map [IsProbabilityMeasure ν] {T : Type*} [MeasurableSpace T] {t : Θ → T}
    (ht : Measurable t) {g : T → ℝ → ℝ → ℝ}
    (hg : Measurable fun x : T × ℝ × ℝ => g x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |g θ z y| ≤ C) (α : ℝ)
    (hs : s ∈ Ioo (-1) 1) :
    teacherParisiValue (ν.map t) g α s = teacherParisiValue ν (fun θ => g (t θ)) α s := by
  have := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 ‹IsProbabilityMeasure ν›
  have hs2 : s ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)
  have h (q : ℝ → ℝ) (hq : IsMonotonePath 1 q) : teacherEnergyValue[ν.map t, g, s, q] =
      teacherEnergyValue[ν, fun θ => g (t θ), s, q] :=
    (((ht.measurePreserving ν).prod
      (.id (gaussianReal 0 1))).integral_comp_of_aestronglyMeasurable
        (integrable_monotonePathRecursion_left (measurable_uncurry_overlap hg s)
          (fun θ y => hC θ.1 θ.2 _) (hq.max_sub_div hs2)).aestronglyMeasurable).symm
  rw [teacherParisiValue_def, teacherParisiValue_def]
  exact congrArg EReal.toReal (iInf_congr fun q => iInf_congr fun hq => by rw [h q hq])

omit [IsProbabilityMeasure ν] in
/-- **The type of a pattern can be replaced by a sequence of bits:** a bounded measurable activation
function depends on the type only through a measurable sequence of bits. -/
theorem exists_eq_comp_bool_sequence (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hC : ∀ θ z y, |f θ z y| ≤ C) :
    ∃ (t : Θ → ℕ → Bool) (g : (ℕ → Bool) → ℝ → ℝ → ℝ), Measurable t ∧
      (Measurable fun x : (ℕ → Bool) × ℝ × ℝ => g x.1 x.2.1 x.2.2) ∧ (∀ b z y, |g b z y| ≤ C) ∧
        f = fun θ => g (t θ) := by
  obtain ⟨t, r, F, ht, hr, hF, he⟩ := hf.exists_eq_measurable_comp_prodMap
  refine ⟨t, fun b z y => max (min (F (b, r (z, y))) C) (-C), ht,
    ((hF.comp (by fun_prop)).min measurable_const).max measurable_const, fun b z y =>
      abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (neg_le_self C.coe_nonneg)⟩, ?_⟩
  funext θ z y
  have h := abs_le.1 (hC θ z y)
  have h' : F (t θ, r (z, y)) = f θ z y := (congrFun he (θ, z, y)).symm
  simp only [h', min_eq_left h.2, max_eq_left h.1]

/-- **The Parisi formula with a teacher and an additional energy of the overlap.** The energy of `σ`
for the pattern `(θ, y)` is `f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher, `f`
is bounded and measurable, and `M N / N → α > 0`. The additional energy is `N g(R)`, where `R` is
the overlap of `σ` and `τ`, and `g` is continuous on `[-1, 1]`. Then the mean free energy per spin
converges to the largest of three numbers: the supremum over the overlaps `s ∈ (-1, 1)` of
`teacherParisiValue ν f α s + g s`, and the values `α 𝔼 f θ z z - log 2 + g 1` and
`α 𝔼 f θ z (-z) - log 2 + g (-1)` of the configurations `τ` and `-τ`. The teachers `τ N` are
arbitrary. -/
theorem tendsto_integral_log_sum_exp_add_overlap
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hC : ∀ θ z y, |f θ z y| ≤ C) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
      (𝓝 (max (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + g s))
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g 1)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + g (-1))))) := by
  obtain ⟨t, k, ht, hgm, hgC, hfg⟩ := exists_eq_comp_bool_sequence hf hC
  subst hfg
  have := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 ‹IsProbabilityMeasure ν›
  have hend (u : ℝ) : ∫ b, k b.1 b.2 (u * b.2) ∂(ν.map t).prod (gaussianReal 0 1) =
      ∫ θ, k (t θ.1) θ.2 (u * θ.2) ∂ν.prod (gaussianReal 0 1) :=
    (((ht.measurePreserving ν).prod
      (.id (gaussianReal 0 1))).integral_comp_of_aestronglyMeasurable (hgm.comp (by fun_prop :
        Measurable fun b : (ℕ → Bool) × ℝ => (b.1, b.2, u * b.2))).aestronglyMeasurable).symm
  have h := tendsto_integral_log_sum_exp_add_overlap_type_zero (ν := ν.map t) hgm hgC hα hM hg τ
  have h1 := hend 1
  have h2 := hend (-1)
  simp only [one_mul, neg_mul] at h1 h2
  rw [h1, h2, iSup_congr fun s : Ioo (-1 : ℝ) 1 =>
    congrArg (· + g s) (teacherParisiValue_map (ν := ν) ht hgm hgC α s.property)] at h
  refine h.congr fun N => congrArg _ ?_
  exact ((measurePreserving_pi _ (fun _ : Fin (M N) => typedPatternLaw[ν.map t, N]) fun _ =>
    (ht.measurePreserving ν).prod (.id (Measure.pi fun _ : Fin N =>
      gaussianReal 0 1))).integral_comp_of_aestronglyMeasurable
        ((Finset.measurable_sum _ fun σ _ => ((Finset.measurable_sum _ fun a _ =>
          (measurable_teacherEnergy hgm (τ N) σ).comp (measurable_pi_apply a)).const_add
            _).exp).const_mul _).log.aestronglyMeasurable).symm

/-- **The Parisi formula for the Ising perceptron with labels given by a teacher.** The energy of
`σ` for the pattern `(θ, y)` is `f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher,
`f` is bounded and measurable, and `M N / N → α > 0`. Then the mean free energy per spin converges
to the largest of three numbers: the supremum over the overlaps `s ∈ (-1, 1)` of the variational
value `teacherParisiValue ν f α s`, and the values `α 𝔼 f θ z z - log 2` and
`α 𝔼 f θ z (-z) - log 2` of the configurations `τ` and `-τ`. The teachers `τ N` are arbitrary. -/
theorem tendsto_integral_isingPatternFreeEnergy_teacher
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ N] x
      ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
        (𝓝 (max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
          (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
            (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2)))) := by
  simpa only [isingPatternFreeEnergy_def, mul_zero, zero_add, add_zero] using
    tendsto_integral_log_sum_exp_add_overlap (ν := ν) hf hC hα hM (g := fun _ => 0)
      continuousOn_const τ

/-- **The end conditions for a continuous activation function.** If `f θ z` is continuous at `s₀ z`
for almost all `(θ, z)`, where `s₀ = ± 1`, then the value `α 𝔼 f θ z (s₀ z) - log 2` of the
configuration `s₀ τ` is at most the supremum of the variational values. -/
theorem mul_integral_sub_log_two_le_iSup_teacherParisiValue
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 ≤ α) {s₀ : ℝ} (hs₀ : s₀ ^ 2 = 1)
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (s₀ * θ.2)) :
    α * ∫ θ, f θ.1 θ.2 (s₀ * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤
      ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s := by
  simpa using mul_integral_sub_log_two_add_le_iSup_of_tendsto (ν := ν) (e := fun _ => 0)
    (fun s _ => .of_abs_le (measurable_uncurry_overlap hf s) fun _ _ => hC _ _ _) hα
    (by simpa using bddAbove_range_teacherParisiValue hf hC α) hs₀ continuousWithinAt_const
    (tendsto_meanEnergy_of_continuousAt hf hC hs₀ (tendsto_id'.2 nhdsWithin_le_nhds) hc)

/-- **The Parisi formula with a teacher for continuous activation functions.** If `f θ z` is
continuous at `z` and at `-z` for almost all `(θ, z)`, then the mean free energy per spin converges
to the supremum over the overlaps `s ∈ (-1, 1)` of the variational value. -/
theorem tendsto_integral_isingPatternFreeEnergy_teacher_of_continuousAt
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ)
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) θ.2 ∧
      ContinuousAt (f θ.1 θ.2) (-θ.2)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ N] x
      ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
        (𝓝 (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)) := by
  have h1 := mul_integral_sub_log_two_le_iSup_teacherParisiValue (ν := ν) hf hC hα.le (one_pow 2)
    (hc.mono fun θ h => by simpa using h.1)
  have h2 := mul_integral_sub_log_two_le_iSup_teacherParisiValue (ν := ν) hf hC hα.le
    (s₀ := -1) (by norm_num) (hc.mono fun θ h => by simpa using h.2)
  simp only [one_mul, neg_mul] at h1 h2
  simpa only [max_eq_left (max_le h1 h2)] using
    tendsto_integral_isingPatternFreeEnergy_teacher (ν := ν) hf hC hα hM τ

end SpinGlasses
