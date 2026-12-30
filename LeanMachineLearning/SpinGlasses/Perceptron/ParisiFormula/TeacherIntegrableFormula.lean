/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationReplacement
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapSlice
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExpTruncation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperBound
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The Parisi formula with a teacher for unbounded activation functions

The energy of a configuration `σ` for the pattern `(θ, y)` is
`f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher. `TeacherParisiFormula.lean` finds
the limit of the free energy per spin for bounded measurable `f`. Here `f` may be unbounded.

* A configuration with the overlap `s` with the teacher has the energy `f θ z (s z + √(1 - s²) y)`
  with independent `θ` and standard Gaussian `z` and `y`. So the pair `(θ, z)` is a random type, and
  `y ↦ f θ z (s z + √(1 - s²) y)` is a random activation function without a teacher.
* If `f` is replaced by a bounded function `g`, and the error is at most `δ` in mean at every
  overlap `s ∈ [-1, 1]`, then the free energies of `M` patterns differ in mean by at most `M δ`, and
  the limits for `f` and `g` differ by at most `α δ`.
* The predicate `IsTeacherActivation ν f` says that such functions `g` exist for every `δ > 0`. It
  holds if, after an integrable function of `(θ, z)` is subtracted from `f`, the negative part and
  the exponential are uniformly integrable over all overlaps. The function of `(θ, z)` needs no
  exponential moment, because it adds the same number to the energies of all configurations.
* An example is `-(c θ z + d θ y) ≤ f θ z y ≤ a θ z + b θ y`, where `a`, `c`, `d` and `exp b` are
  integrable. The bounds separate the two fields, and each field has the standard Gaussian law for
  every overlap.
* Without a teacher, `f θ y` satisfies the integrability conditions of `RandomActivationValue.lean`
  only if it is a sum `a θ + b θ y` of this kind, by `IsIntegrableActivation.exists_eq_add`. So the
  conditions here contain the conditions without a teacher.

## Main definition

* `SpinGlasses.IsTeacherActivation`: `f` can be approximated by bounded functions, uniformly over
  the overlaps with the teacher.

## Main results

* `SpinGlasses.integrable_and_integral_abs_log_sum_exp_add_teacher_sub_le`: the error of the free
  energy. `SpinGlasses.integrable_and_integral_abs_log_sum_exp_add_mem_teacher_sub_le` is the
  version for the configurations with an overlap in a set.
* `SpinGlasses.tendsto_integral_abs_teacher_of_forall_exists_replacement`: the formula for every `f`
  that can be replaced by bounded functions.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_abs_log_sum_exp_add_overlap_sub`: the formula
  with an additional energy `N e(R)` of the overlap `R`, where `e` is continuous.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_abs_log_sum_exp_add_overlap_sub_iSup`: if the
  mean energy is continuous at the overlaps `± 1`, the limit is a supremum over `(-1, 1)`.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_abs_freeEnergy_sub`: the formula for `e = 0`.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_abs_freeEnergy_sub_iSup`: if `f θ z` is also
  continuous at `± z`, the limit is the supremum over the overlaps in `(-1, 1)`.
* `SpinGlasses.IsTeacherActivation.of_uniform_truncation`,
  `SpinGlasses.IsTeacherActivation.of_le_add`,
  `SpinGlasses.IsTeacherActivation.of_linear_growth`,
  `SpinGlasses.IsTeacherActivation.of_isIntegrableActivation`: sufficient conditions.
* `SpinGlasses.IsTeacherActivation.max_add_of_uniform_upper_tails`: a lower truncation satisfies the
  conditions if only the upper tails are uniformly small.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 8, treats unbounded
  activation functions without a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f g φ : Θ → ℝ → ℝ → ℝ} {α δ s : ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-! ### Replacement of the activation function -/

/-- **The error of the free energy of the configurations with an overlap in a set.** Let `g` be a
replacement of `f` with the error function `φ` at every overlap in a set `U` that contains some
`s₀ ∈ (-1, 1)`, and let the mean error be at most `δ`. Then the free energies of the configurations
with an overlap in `I ∩ U` differ in mean by at most `M δ`, for `M` patterns and every teacher. The
condition `hI` says that all overlaps in `I` are in `U`. An additional energy `e σ` that does not
depend on the patterns is allowed; it does not change the bound. -/
theorem integrable_and_integral_abs_log_sum_exp_add_mem_teacher_sub_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hg : Measurable fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2)
    (hφ : Measurable fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) {U : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ U)
    (hs₀' : s₀ ∈ Ioo (-1) 1)
    (h : ∀ s ∈ U, IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
        ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ)
    {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) (M : ℕ) {I : Set ℝ} [DecidablePred (· ∈ I)]
    (hI : ∀ σ : Fin N → ℤˣ, overlap[N, τ, σ] ∈ I → overlap[N, τ, σ] ∈ U)
    (e : (Fin N → ℤˣ) → ℝ) :
    Integrable (fun x => Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (e σ.val + ∑ i, teacherEnergy[N, g, τ] σ.val (x i))) -
      Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (e σ.val + ∑ i, teacherEnergy[N, f, τ] σ.val (x i))))
          (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ∧
      ∫ x, |Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
          Real.exp (e σ.val + ∑ i, teacherEnergy[N, g, τ] σ.val (x i))) -
        Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
          Real.exp (e σ.val + ∑ i, teacherEnergy[N, f, τ] σ.val (x i)))|
            ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤ M * δ := by
  obtain ⟨T, hT, hTr⟩ := exists_measurePreserving_teacherEnergy_resampled ν hN τ M
  have hlaw (σ : Fin N → ℤˣ) := identDistrib_resampledEnergy (ν := ν) hφ hN τ σ
  have h0 := (h s₀ hs₀).1
  have hr : √(1 - s₀ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one s₀).2
    (abs_lt.2 hs₀')))).ne'
  -- every field is a field at the overlap `s₀`
  have hfield (z w : ℝ) : s₀ * z + √(1 - s₀ ^ 2) * ((w - s₀ * z) / √(1 - s₀ ^ 2)) = w := by
    rw [mul_div_cancel₀ _ hr, add_sub_cancel]
  have hφ0 (θ : Θ) (z w : ℝ) : 0 ≤ φ θ z w := by
    have h1 := h0.nonneg (θ, z) ((w - s₀ * z) / √(1 - s₀ ^ 2))
    dsimp only at h1
    rwa [hfield] at h1
  rcases isEmpty_or_nonempty {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I} with hne | hne
  · have hδ : 0 ≤ δ := (integral_nonneg fun z => hφ0 _ _ _).trans (h s₀ hs₀).2
    simpa using mul_nonneg M.cast_nonneg hδ
  have hrep (θ : Θ) (z : ℝ) (u : (Fin N → ℤˣ) → ℝ)
      (P : Measure {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I}) [IsProbabilityMeasure P] :
      |Real.log (∫ σ, Real.exp (g θ z (u σ.val)) ∂P) -
        Real.log (∫ σ, Real.exp (f θ z (u σ.val)) ∂P)| ≤ ∫ σ, φ θ z (u σ.val) ∂P := by
    have := (Measure.isProbabilityMeasure_map_iff
      (measurable_subtypeVal.aemeasurable (μ := P))).2 ‹_›
    have h1 := h0.abs_log_integral_exp_sub_le (θ, z)
      (fun σ => (u σ - s₀ * z) / √(1 - s₀ ^ 2)) (P.map Subtype.val)
    dsimp only at h1
    simpa only [hfield, integral_map measurable_subtypeVal.aemeasurable
      (Measurable.of_discrete (α := Fin N → ℤˣ)).aestronglyMeasurable] using h1
  have key := integrable_and_integral_abs_log_sum_exp_sub_le
    (S := {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I})
    (μ := fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N])
    (g := fun _ σ => resampledEnergy[N, f, τ] σ.val)
    (g' := fun _ σ => resampledEnergy[N, g, τ] σ.val)
    (φ := fun _ σ => resampledEnergy[N, φ, τ] σ.val) (δ := fun _ => δ)
    (fun _ σ => measurable_resampledEnergy hf τ σ.val)
    (fun _ σ => measurable_resampledEnergy hg τ σ.val) (fun _ σ x => hφ0 _ _ _)
    (fun _ σ => (hlaw σ.val).integrable_iff.2 (h _ (hI _ σ.property)).1.integrable)
    (fun _ σ => (hlaw σ.val).integral_eq.trans_le (h _ (hI _ σ.property)).2)
    (fun _ x P _ => hrep x.1.1 x.1.2 (fun σ => overlap[N, τ, σ] * x.1.2 +
      (patternField[N, σ, x.2] - overlap[N, τ, σ] * patternField[N, τ, x.2])) P) fun σ => e σ.val
  have hm := (measurable_log_sum_exp_add_mem (M := M) hg τ I e).sub
    (measurable_log_sum_exp_add_mem hf τ I e)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← hTr] at key
  exact ⟨(hT.integrable_comp hm.aestronglyMeasurable).1 key.1,
    (hT.integral_comp_of_aestronglyMeasurable hm.norm.aestronglyMeasurable).symm.trans_le key.2⟩

/-- **The error of the mean free energy per spin** of the configurations with an overlap in a set
`I`, for a bounded replacement `g` of `f`: it is at most `(M / N) δ`. The conditions are those of
`integrable_and_integral_abs_log_sum_exp_add_mem_teacher_sub_le`, without an additional energy. -/
theorem abs_inv_mul_integral_log_sum_exp_mem_teacher_sub_le {C : ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hg : Measurable fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |g θ z y| ≤ C)
    (hφ : Measurable fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) {U : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ U)
    (hs₀' : s₀ ∈ Ioo (-1) 1)
    (h : ∀ s ∈ U, IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
        ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ)
    {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) (M : ℕ) {I : Set ℝ} [DecidablePred (· ∈ I)]
    (hI : ∀ σ : Fin N → ℤˣ, overlap[N, τ, σ] ∈ I → overlap[N, τ, σ] ∈ U) :
    |(N : ℝ)⁻¹ * (∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, g, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) -
      (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])| ≤ M / N * δ := by
  obtain ⟨h2, h3⟩ := integrable_and_integral_abs_log_sum_exp_add_mem_teacher_sub_le hf hg hφ hs₀
    hs₀' h hN τ M hI fun _ => 0
  simp only [zero_add] at h2 h3
  have hG : Integrable (fun x => Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
      Real.exp (∑ i, teacherEnergy[N, g, τ] σ.val (x i))))
        (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
    rcases isEmpty_or_nonempty {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I} with hne | hne
    · simp
    · exact integrable_log_sum_exp fun σ => integrable_sum_teacherEnergy hg hC M τ σ.val
  rw [← mul_sub, ← integral_sub hG ((hG.sub h2).congr (.of_forall fun _ => sub_sub_cancel _ _))]
  calc _ ≤ (N : ℝ)⁻¹ * (M * δ) := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.2 N.cast_nonneg)]
        exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans h3)
          (inv_nonneg.2 N.cast_nonneg)
    _ = M / N * δ := by ring

/-- **The error of the free energy with a teacher.** Let `g` be a replacement of `f` with the error
function `φ` at every overlap `s ∈ [-1, 1]`, and let the mean error be at most `δ`. Then the free
energies of `M` patterns differ in mean by at most `M δ`, for every teacher and every additional
energy `e σ` that does not depend on the patterns. -/
theorem integrable_and_integral_abs_log_sum_exp_add_teacher_sub_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hg : Measurable fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2)
    (hφ : Measurable fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2)
    (h : ∀ s ∈ Icc (-1 : ℝ) 1, IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
        ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ)
    {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) (M : ℕ) (e : (Fin N → ℤˣ) → ℝ) :
    Integrable (fun x =>
        Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ i, teacherEnergy[N, g, τ] σ (x i))) -
        Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ i, teacherEnergy[N, f, τ] σ (x i))))
          (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ∧
      ∫ x, |Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ i, teacherEnergy[N, g, τ] σ (x i))) -
        Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ i, teacherEnergy[N, f, τ] σ (x i)))|
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤ M * δ := by
  have he (f : Θ → ℝ → ℝ → ℝ) (x : Fin M → Θ × (Fin N → ℝ)) :
      Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ i, teacherEnergy[N, f, τ] σ (x i))) =
        Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ (univ : Set ℝ)},
          Real.exp (-Real.log (2 ^ N) + e σ.val + ∑ i, teacherEnergy[N, f, τ] σ.val (x i))) := by
    simp only [log_inv_two_pow_mul_sum_exp, add_assoc]
    exact congrArg Real.log (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => mem_univ _) _ _
      fun _ => rfl).symm
  simp only [he]
  exact integrable_and_integral_abs_log_sum_exp_add_mem_teacher_sub_le hf hg hφ (s₀ := 0)
    (by norm_num) (by norm_num) h hN τ M (fun σ _ =>
      abs_le.1 (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp) τ σ))
        fun σ => -Real.log (2 ^ N) + e σ

/-- **The error of the variational value** at the overlap `s ∈ (-1, 1)` is at most `α δ`, if `g` is
a replacement of `f` at this overlap and the mean error is at most `δ`. -/
theorem abs_teacherParisiValue_sub_le
    (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hg : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s])
    (h : IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s])
    (hδ : ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ) (hs : s ∈ Ioo (-1) 1) (hα : 0 ≤ α) :
    |teacherParisiValue ν g α s - teacherParisiValue ν f α s| ≤ α * δ := by
  have hs2 : s ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)
  refine abs_teacherParisiValue_sub_le_of_forall_abs_le hs
    (fun q hq => hg.abs_integral_monotonePathRecursion_le (hq.max_sub_div hs2))
    (fun q hq => hf.abs_integral_monotonePathRecursion_le (hq.max_sub_div hs2)) fun q hq => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left
    ((h.abs_integral_monotonePathRecursion_sub_le hf hg (hq.max_sub_div hs2)).trans hδ) hα

omit [IsProbabilityMeasure ν] in
/-- **The error of the mean energy** at one overlap is at most `δ`. -/
theorem abs_integral_integral_sub_le [SFinite ν]
    (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hg : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s])
    (h : IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s])
    (hδ : ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ) :
    |∫ θ, ∫ y, g θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) -
      ∫ θ, ∫ y, f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1)|
        ≤ δ := by
  have e {k : Θ → ℝ → ℝ → ℝ} (hk : Integrable (uncurry atOverlap[k, s]) teacherLaw[ν]) :=
    integral_prod _ hk
  simp only [uncurry] at e
  rw [← e hf.integrable, ← e hg.integrable]
  exact (congrArg _ (integral_sub hg.integrable hf.integrable).symm).trans_le
    (abs_integral_le_integral_abs.trans ((integral_mono (hg.integrable.sub hf.integrable).abs
      h.integrable fun z => h.abs_sub_le z.1 z.2).trans hδ))

omit [IsProbabilityMeasure ν] in
/-- The error of the mean energy of the configurations `± τ` is at most `δ`: it is the mean energy
at the overlap `t = ± 1`. -/
theorem abs_integral_mul_field_sub_le [SFinite ν] {t : ℝ} (ht : t ^ 2 = 1)
    (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t])
    (hg : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, t])
    (h : IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, t] atOverlap[g, t] atOverlap[φ, t])
    (hδ : ∫ z, uncurry atOverlap[φ, t] z ∂teacherLaw[ν] ≤ δ) :
    |∫ θ, g θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) -
      ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1)| ≤ δ := by
  simpa only [ht, sub_self, Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ,
    one_smul] using abs_integral_integral_sub_le hf hg h hδ

/-- **The error of the limit.** Let the bounded function `g` replace `f` at every overlap with a
mean error of at most `δ`, and let `α δ ≤ ε`. Then the limits of the free energy per spin in the
Parisi formula for `f` and for `g` differ by at most `ε`, for every energy `e` of the overlap. -/
theorem abs_max_iSup_sub_le {C : ℝ≥0} {ε : ℝ}
    (hfi : ∀ s ∈ Icc (-1 : ℝ) 1,
      IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hg : Measurable fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |g θ z y| ≤ C)
    (hr : ∀ s ∈ Icc (-1 : ℝ) 1, IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
        ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ)
    (hα : 0 ≤ α) (hαε : α * δ ≤ ε) (e : ℝ → ℝ) :
    |max (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν g α s + e s))
        (max (α * ∫ θ, g θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e 1)
          (α * ∫ θ, g θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e (-1))) -
      max (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + e s))
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e 1)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e (-1)))| ≤ ε := by
  have hgi (s : ℝ) : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s] :=
    .of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _
  have hend (t : ℝ) (ht : t ^ 2 = 1) (ht1 : t ∈ Icc (-1 : ℝ) 1) :
      |(α * ∫ θ, g θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e t) -
        (α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e t)| ≤ ε := by
    simp only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
      abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left (abs_integral_mul_field_sub_le ht (hfi t ht1) (hgi t)
      (hr t ht1).1 (hr t ht1).2) hα).trans hαε
  have h1 := hend 1 (one_pow 2) (by norm_num)
  have h2 := hend (-1) (by norm_num) (by norm_num)
  simp only [one_mul, neg_mul] at h1 h2
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (abs_iSup_sub_iSup_le fun s => ?_)
    ((abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)))
  have hs := Ioo_subset_Icc_self s.property
  rw [add_sub_add_right_eq_sub]
  exact (abs_teacherParisiValue_sub_le (hfi s hs) (hgi s) (hr s hs).1 (hr s hs).2 s.property
    hα).trans hαε

/-- For bounded activation functions the free energy per spin with an additional energy of the
overlap converges in `L¹`. -/
private theorem tendsto_integral_abs_log_sum_exp_add_overlap_of_abs_le {C : ℝ≥0}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * e overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i))) -
      max (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + e s))
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e 1)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e (-1)))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have h := tendsto_integral_log_sum_exp_add_overlap (ν := ν) hf hC hα hM he τ
  have hr := hM.mul tendsto_inv_atTop_nhds_zero_nat
  rw [mul_zero] at hr
  simp only [log_inv_two_pow_mul_sum_exp, ← add_assoc] at h ⊢
  exact tendsto_integral_abs_mul_log_sum_exp_sub_of_abs_le (S := fun N => Fin N → ℤˣ)
    (ι := fun N => Fin (M N)) (g := fun N _ => teacherEnergy[N, f, τ N])
    (fun N _ => measurable_teacherEnergy hf (τ N)) (fun N _ σ y => hC _ _ _) _
    (hr.congr fun N => by rw [Fintype.card_fin]; ring) h

/-- **The Parisi formula with a teacher for activation functions that can be replaced by bounded
functions.** Let `f` satisfy the integrability conditions at every overlap `s ∈ [-1, 1]`. For every
`δ > 0` let there be a bounded measurable `g` which replaces `f` at every overlap, with a mean error
of at most `δ`. Let `e` be continuous on `[-1, 1]`, and let `N e(R)` be an additional energy of the
overlap `R` with the teacher. If `M N / N → α > 0`, then the free energy per spin converges in `L¹`
to the same value as for bounded activation functions, for all teachers `τ N`. -/
theorem tendsto_integral_abs_teacher_of_forall_exists_replacement
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hfi : ∀ s ∈ Icc (-1 : ℝ) 1,
      IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (h : ∀ δ > 0, ∃ (g φ : Θ → ℝ → ℝ → ℝ) (C : ℝ≥0),
      Measurable (fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2) ∧ (∀ θ z y, |g θ z y| ≤ C) ∧
      Measurable (fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsActivationReplacement (ν.prod (gaussianReal 0 1))
        atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
          ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * e overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i))) -
      max (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + e s))
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e 1)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e (-1)))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine tendsto_integral_norm_sub_of_forall_exists (E := ℝ)
    (P := fun N : ℕ => Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) fun ε hε => ?_
  have hα1 : 0 < α + 1 := by positivity
  obtain ⟨g, φ, C, hg, hC, hφ, hr⟩ := h (ε / (α + 1)) (by positivity)
  refine ⟨_, _, abs_max_iSup_sub_le hfi hg hC hr hα.le
    ((mul_le_mul_of_nonneg_right (lt_add_one α).le (by positivity)).trans_eq
      (mul_div_cancel₀ ε hα1.ne')) e,
    tendsto_integral_abs_log_sum_exp_add_overlap_of_abs_le hg hC hα hM he τ, ?_⟩
  filter_upwards [eventually_ne_atTop 0, hM.eventually_le_const (lt_add_one α)] with N hN hN1
  have hN0 : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  obtain ⟨h3, h4⟩ := integrable_and_integral_abs_log_sum_exp_add_teacher_sub_le hf hg hφ hr
    hN (τ N) (M N) fun σ => N * e overlap[N, τ N, σ]
  refine ⟨?_, ((h3.neg.congr (.of_forall fun x => neg_sub _ _)).const_mul (N : ℝ)⁻¹).congr
    (.of_forall fun x => mul_sub _ _ _), ?_⟩
  · simp only [log_inv_two_pow_mul_sum_exp, ← add_assoc]
    exact ((memLp_two_log_sum_exp_add_sum_of_abs_le (g := fun _ => teacherEnergy[N, g, τ N])
      (fun _ => measurable_teacherEnergy hg (τ N)) (fun _ σ y => hC _ _ _) _).integrable
        one_le_two).const_mul _
  · simp only [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos hN0, integral_const_mul]
    calc _ ≤ (N : ℝ)⁻¹ * (M N * (ε / (α + 1))) := mul_le_mul_of_nonneg_left
          ((integral_congr_ae (.of_forall fun x => abs_sub_comm _ _)).trans_le h4) hN0.le
      _ = M N / N * (ε / (α + 1)) := by ring
      _ ≤ (α + 1) * (ε / (α + 1)) := mul_le_mul_of_nonneg_right hN1 (by positivity)
      _ = ε := mul_div_cancel₀ ε hα1.ne'

/-! ### Activation functions that are uniformly approximable at all overlaps -/

/-- **An activation function for a perceptron with a teacher.** Let `l` be a filter on the overlaps
with the teacher. The measurable function `f` satisfies the integrability conditions at every
overlap `s` in a set of `l`. For every `δ > 0` it can be replaced by a bounded measurable function
`g`, with an error of at most `δ` in mean at every overlap in a set of `l`, which may depend on `δ`.
If `l` is not given, the conditions hold at all overlaps `s ∈ [-1, 1]`. For `l = 𝓝 s` they are
conditions near one overlap. The function `g` is continuous in the field of the student wherever `f`
is. Sufficient conditions are `IsTeacherActivation.of_uniform_truncation`,
`IsTeacherActivation.of_le_add`, `IsTeacherActivation.of_linear_growth` and
`IsTeacherActivation.of_abs_le`. -/
structure IsTeacherActivation (ν : Measure Θ) (f : Θ → ℝ → ℝ → ℝ)
    (l : Filter ℝ := 𝓟 (Icc (-1) 1)) : Prop where
  /-- The function is measurable in all variables together. -/
  measurable : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2
  /-- The integrability conditions hold at the overlaps. -/
  eventually_isIntegrableActivation : ∀ᶠ s in l,
    IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s]
  /-- A bounded function approximates `f` at all overlaps in a set of `l` at the same time. -/
  exists_replacement : ∀ δ > 0, ∃ (g φ : Θ → ℝ → ℝ → ℝ) (C : ℝ≥0),
    (∀ θ z y, ContinuousAt (f θ z) y → ContinuousAt (g θ z) y) ∧
    Measurable (fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2) ∧ (∀ θ z y, |g θ z y| ≤ C) ∧
    Measurable (fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) ∧
    ∀ᶠ s in l, IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
        ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ

namespace IsTeacherActivation

omit [IsProbabilityMeasure ν] in
/-- The condition for a finer filter, for example for a smaller set of overlaps. -/
theorem mono {l l' : Filter ℝ} (hf : IsTeacherActivation ν f l) (h : l' ≤ l) :
    IsTeacherActivation ν f l' where
  measurable := hf.measurable
  eventually_isIntegrableActivation := hf.eventually_isIntegrableActivation.filter_mono h
  exists_replacement δ hδ := by
    obtain ⟨g, φ, C, h1, h2, h3, h4, h5⟩ := hf.exists_replacement δ hδ
    exact ⟨g, φ, C, h1, h2, h3, h4, h5.filter_mono h⟩

omit [IsProbabilityMeasure ν] in
/-- The integrability conditions hold at every overlap `s ∈ [-1, 1]`. -/
theorem isIntegrableActivation (hf : IsTeacherActivation ν f) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s] :=
  eventually_principal.1 hf.eventually_isIntegrableActivation s hs

/-- **The Parisi formula with a teacher and an energy of the overlap, for unbounded activation
functions.** The energy of `σ` for the pattern `(θ, y)` is
`f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher. The additional energy is
`N e(R)`, where `R` is the overlap of `σ` and `τ`, and `e` is continuous on `[-1, 1]`. If
`M N / N → α > 0`, then the free energy per spin converges in `L¹` to the largest of three numbers:
the supremum over `s ∈ (-1, 1)` of `teacherParisiValue ν f α s + e s`, and the values
`α 𝔼 f θ z z - log 2 + e 1` and `α 𝔼 f θ z (-z) - log 2 + e (-1)` of `τ` and `-τ`. -/
theorem tendsto_integral_abs_log_sum_exp_add_overlap_sub (hf : IsTeacherActivation ν f)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * e overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i))) -
      max (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + e s))
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e 1)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 + e (-1)))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) :=
  tendsto_integral_abs_teacher_of_forall_exists_replacement hf.measurable hf.isIntegrableActivation
    (fun δ hδ => let ⟨g, φ, C, _, h⟩ := hf.exists_replacement δ hδ; ⟨g, φ, C, h.1, h.2.1, h.2.2.1,
      eventually_principal.1 h.2.2.2⟩) hα hM he τ

/-- **The Parisi formula with a teacher for unbounded activation functions.** The energy of `σ` for
the pattern `(θ, y)` is `f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher. If
`M N / N → α > 0`, then the free energy per spin converges in `L¹` to the largest of three numbers:
the supremum over the overlaps `s ∈ (-1, 1)` of `teacherParisiValue ν f α s`, and the values
`α 𝔼 f θ z z - log 2` and `α 𝔼 f θ z (-z) - log 2` of the configurations `τ` and `-τ`. -/
theorem tendsto_integral_abs_freeEnergy_sub (hf : IsTeacherActivation ν f) (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
      max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  simpa only [isingPatternFreeEnergy_def, mul_zero, zero_add, add_zero] using
    hf.tendsto_integral_abs_log_sum_exp_add_overlap_sub hα hM (e := fun _ => 0) continuousOn_const τ

/-- The free energy is integrable. -/
theorem integrable_freeEnergy (hf : IsTeacherActivation ν f) {N : ℕ} (hN : N ≠ 0)
    (τ : Fin N → ℤˣ) (M : ℕ) : Integrable (fun x => isingPatternFreeEnergy teacherEnergy[N, f, τ] x)
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) :=
  integrable_isingPatternFreeEnergy_teacher hf.measurable
    (fun s hs => (hf.isIntegrableActivation s hs).integrable) hN M τ

/-- The variational values at the overlaps in `(-1, 1)` have a common upper bound. -/
theorem bddAbove_range_teacherParisiValue (hf : IsTeacherActivation ν f) (hα : 0 ≤ α) :
    BddAbove (range fun s : Ioo (-1 : ℝ) 1 => teacherParisiValue ν f α s) := by
  obtain ⟨g, φ, C, -, hg, hC, -, hr⟩ := hf.exists_replacement 1 one_pos
  rw [eventually_principal] at hr
  refine ⟨|α| * C + α * 1, forall_mem_range.2 fun s => ?_⟩
  have hs := Ioo_subset_Icc_self s.property
  linarith [(abs_le.1 (abs_teacherParisiValue_sub_le (hf.isIntegrableActivation s hs)
    (.of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _) (hr s hs).1 (hr s hs).2
      s.property hα)).1,
    (coe_teacherParisiValue_and_mem_Icc (ν := ν) (α := α) hg hC s.property).2.2]

/-- The sums of the variational values and a continuous function of the overlap have a common upper
bound. -/
theorem bddAbove_range_teacherParisiValue_add (hf : IsTeacherActivation ν f) (hα : 0 ≤ α)
    {e : ℝ → ℝ} (he : ContinuousOn e (Icc (-1) 1)) :
    BddAbove (range fun s : Ioo (-1 : ℝ) 1 => teacherParisiValue ν f α s + e s) := by
  obtain ⟨b, hb⟩ := hf.bddAbove_range_teacherParisiValue hα
  obtain ⟨b', hb'⟩ := (isCompact_Icc.image_of_continuousOn he).bddAbove
  refine ⟨b + b', forall_mem_range.2 fun s => ?_⟩
  exact add_le_add (hb ⟨s, rfl⟩) (hb' ⟨s, Ioo_subset_Icc_self s.property, rfl⟩)

/-- **The mean energy at overlaps that converge to** `t = ± 1`. If `f θ z` is continuous at `t z`
for almost all `(θ, z)`, then the mean energy at the overlap `s` converges to `𝔼 f θ z (t z)`. -/
theorem tendsto_meanEnergy_of_continuousAt (hf : IsTeacherActivation ν f) {t : ℝ} (ht : t ^ 2 = 1)
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (t * θ.2)) :
    Tendsto (fun s => ∫ θ, ∫ y, f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1
      ∂ν.prod (gaussianReal 0 1)) (𝓝[Icc (-1) 1] t)
        (𝓝 (∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1))) := by
  have ht1 : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht.le)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, φ, C, hgc, hg, hC, -, hr⟩ := hf.exists_replacement (ε / 4) (by positivity)
  rw [eventually_principal] at hr
  have hgi (s : ℝ) : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s] :=
    .of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _
  have h1 := abs_integral_mul_field_sub_le ht (hf.isIntegrableActivation t ht1) (hgi t)
    (hr t ht1).1 (hr t ht1).2
  filter_upwards [Metric.tendsto_nhds.1 (SpinGlasses.tendsto_meanEnergy_of_continuousAt hg hC ht
    (tendsto_id'.2 nhdsWithin_le_nhds) (hc.mono fun θ h => hgc _ _ _ h)) (ε / 4) (by positivity),
    self_mem_nhdsWithin] with s h2 hs
  have h3 := abs_integral_integral_sub_le (hf.isIntegrableActivation s hs) (hgi s) (hr s hs).1
    (hr s hs).2
  rw [Real.dist_eq, abs_lt] at h2 ⊢
  rw [abs_le] at h1 h3
  simp only [id_eq] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The Parisi formula with a teacher as a supremum over the overlaps in** `(-1, 1)`. Suppose that
the mean energy is continuous at the overlaps `± 1`. This holds without a teacher, where it is
constant, and for continuous activation functions. Then the free energy per spin with the
additional energy `N e(R)` of the overlap `R` converges in `L¹` to the supremum of
`teacherParisiValue ν f α s + e s` over `s ∈ (-1, 1)`. -/
theorem tendsto_integral_abs_log_sum_exp_add_overlap_sub_iSup (hf : IsTeacherActivation ν f)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc (-1) 1)) (τ : ∀ N, Fin N → ℤˣ)
    (hend : ∀ t : ℝ, t ^ 2 = 1 → Tendsto (fun s => ∫ θ, ∫ y, f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)
      ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1)) (𝓝[Ioo (-1) 1] t)
        (𝓝 (∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1)))) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * e overlap[N, τ N, σ] + ∑ i, teacherEnergy[N, f, τ N] σ (x i))) -
      ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue ν f α s + e s)|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have h (t : ℝ) (ht : t ^ 2 = 1) := mul_integral_sub_log_two_add_le_iSup_of_tendsto
    (fun s hs => hf.isIntegrableActivation s (Ioo_subset_Icc_self hs)) hα.le
    (hf.bddAbove_range_teacherParisiValue_add hα.le he) ht ((he t (abs_le.1
      ((sq_le_one_iff_abs_le_one t).1 ht.le))).mono Ioo_subset_Icc_self) (hend t ht)
  have h1 := h 1 (one_pow 2)
  have h2 := h (-1) (by norm_num)
  simp only [one_mul, neg_mul] at h1 h2
  simpa only [max_eq_left (max_le h1 h2)] using
    hf.tendsto_integral_abs_log_sum_exp_add_overlap_sub hα hM he τ

/-- **The end conditions for a continuous activation function.** If `f θ z` is continuous at `t z`
for almost all `(θ, z)`, where `t = ± 1`, then the value `α 𝔼 f θ z (t z) - log 2` of the
configuration `t τ` is at most the supremum of the variational values over the overlaps in
`(-1, 1)`. -/
theorem mul_integral_sub_log_two_le_iSup (hf : IsTeacherActivation ν f) (hα : 0 ≤ α) {t : ℝ}
    (ht : t ^ 2 = 1)
    (hcont : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (t * θ.2)) :
    α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤
      ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s := by
  simpa using mul_integral_sub_log_two_add_le_iSup_of_tendsto (e := fun _ => 0)
    (fun s hs => hf.isIntegrableActivation s (Ioo_subset_Icc_self hs)) hα
    (hf.bddAbove_range_teacherParisiValue_add hα continuousOn_const) ht continuousWithinAt_const
    ((hf.tendsto_meanEnergy_of_continuousAt ht hcont).mono_left
      (nhdsWithin_mono t Ioo_subset_Icc_self))

/-- **The Parisi formula with a teacher for unbounded continuous activation functions.** If `f θ z`
is continuous at `z` and at `-z` for almost all `(θ, z)`, then the limit is the supremum over the
overlaps `s ∈ (-1, 1)` of the variational values. -/
theorem tendsto_integral_abs_freeEnergy_sub_iSup (hf : IsTeacherActivation ν f) (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ)
    (hcont : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) θ.2 ∧
      ContinuousAt (f θ.1 θ.2) (-θ.2)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
      ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have h := hf.tendsto_integral_abs_log_sum_exp_add_overlap_sub_iSup hα hM (e := fun _ => 0)
    continuousOn_const τ fun t ht => by
      refine (hf.tendsto_meanEnergy_of_continuousAt ht (hcont.mono fun θ h => ?_)).mono_left
        (nhdsWithin_mono t Ioo_subset_Icc_self)
      rcases eq_or_eq_neg_of_sq_eq_sq t 1 (by rw [ht, one_pow]) with rfl | rfl <;>
        simp [h.1, h.2]
  simpa only [isingPatternFreeEnergy_def, mul_zero, zero_add, add_zero] using h

/-! ### Uniform integrability -/

/-- The increments of the function `x ↦ exp x` above the level `K` are monotone. -/
private theorem exp_sub_exp_min_le {x y : ℝ} (h : x ≤ y) (K : ℝ) :
    Real.exp x - Real.exp (min x K) ≤ Real.exp y - Real.exp (min y K) := by
  rcases le_total x K with hx | hx
  · rw [min_eq_left hx, sub_self]
    exact sub_nonneg.2 (Real.exp_le_exp.2 (min_le_left _ _))
  · rw [min_eq_right hx, min_eq_right (hx.trans h)]
    exact sub_le_sub_right (Real.exp_le_exp.2 h) _

/-- The error of the upper truncation after a lower truncation, for a larger upper level. -/
private theorem exp_max_sub_exp_min_le {t J K : ℝ} :
    Real.exp (max t (-J)) - Real.exp (min (max t (-J)) (max K (-J))) ≤
      Real.exp t - Real.exp (min t K) := by
  rcases le_total t (-J) with h | h
  · rw [max_eq_right h, min_eq_left (le_max_right _ _), sub_self]
    exact sub_nonneg.2 (Real.exp_le_exp.2 (min_le_left _ _))
  · rw [max_eq_left h]
    exact sub_le_sub_left (Real.exp_le_exp.2 (min_le_min_left _ (le_max_left _ _))) _

/-- The error of a lower truncation is at most the sum of a function of the first field and a
function of the second field, because `c + d ≤ max (2 c) (2 d)`. -/
private theorem max_neg_sub_le_of_neg_add_le {t c d J : ℝ} (h : -(c + d) ≤ t) :
    max (-J - t) 0 ≤ max (-J - -(2 * c)) 0 + max (-J - -(2 * d)) 0 := by
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rcases le_total c d with h | h
  · linarith [le_max_left (-J - -(2 * d)) 0, le_max_right (-J - -(2 * c)) 0]
  · linarith [le_max_left (-J - -(2 * c)) 0, le_max_right (-J - -(2 * d)) 0]

/-- Truncation at all overlaps in a set of a filter at the same time: the lower level is chosen
first. -/
private theorem exists_truncation {l : Filter ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hi : ∀ᶠ s in l, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν])
    (he : ∀ᶠ s in l,
      Integrable (fun z => Real.exp (uncurry atOverlap[f, s] z)) teacherLaw[ν])
    (hl : ∀ δ > 0, ∃ J, ∀ᶠ s in l,
      ∫ z, max (-J - uncurry atOverlap[f, s] z) 0 ∂teacherLaw[ν] ≤ δ)
    (hu : ∀ δ > 0, ∃ K, ∀ᶠ s in l, ∫ z, (Real.exp (uncurry atOverlap[f, s] z) -
      Real.exp (min (uncurry atOverlap[f, s] z) K)) ∂teacherLaw[ν] ≤ δ) (hδ : 0 < δ) :
    ∃ (J K : ℝ) (φ : Θ → ℝ → ℝ → ℝ), Measurable (fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) ∧
      ∀ᶠ s in l, IsActivationReplacement (ν.prod (gaussianReal 0 1)) atOverlap[f, s]
        (fun θ y => min (max (atOverlap[f, s] θ y) (-J)) K) atOverlap[φ, s] ∧
          ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ := by
  obtain ⟨J, hJ⟩ := hl (δ / 2) (half_pos hδ)
  obtain ⟨K, hK⟩ := hu (Real.exp (-J) * (δ / 2)) (by positivity)
  refine ⟨J, max K (-J), fun θ z y => max (-J - f θ z y) 0 + Real.exp J *
    (Real.exp (max (f θ z y) (-J)) - Real.exp (min (max (f θ z y) (-J)) (max K (-J)))),
    by fun_prop, ?_⟩
  filter_upwards [hi, he, hJ, hK] with s hi he hJ hK
  have hr := isActivationReplacement_truncation (.of_integrable_exp
    (measurable_uncurry_overlap hf s) hi he) he (le_max_right K (-J))
  have h1 : Integrable (fun z => max (-J - uncurry atOverlap[f, s] z) 0) teacherLaw[ν] :=
    ((integrable_const _).sub hi).sup (integrable_const 0)
  have h2 := (he.sub (integrable_exp_min
    (measurable_uncurry_overlap hf s).aemeasurable he K)).const_mul (Real.exp J)
  refine ⟨hr, (integral_mono hr.integrable (h1.add h2) fun z => add_le_add_right
    (mul_le_mul_of_nonneg_left exp_max_sub_exp_min_le (Real.exp_pos J).le) _).trans ?_⟩
  refine (integral_add h1 h2).trans_le ((add_le_add hJ ?_).trans_eq (add_halves δ))
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hK (Real.exp_pos J).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- **Uniform integrability is sufficient.** Let `l` be a filter on the overlaps, for example
the principal filter of `[-1, 1]` or `𝓝 s`. Let `a θ z` be integrable, and let `h = f - a`. Suppose
that for the overlaps `s` in a set of `l` the function `h` and its exponential are
integrable, and that the error of a truncation of `h` from below and the error of a truncation of
`exp h` from above are small, uniformly in `s`. Then `f` is an activation function for the
perceptron with a teacher. No exponential moment of `a` is needed, because `a` adds the same number
to the energies of all configurations. The approximation is
`min (max (f - a) (-J)) K + max (-T) (min a T)`. -/
theorem of_uniform_truncation {l : Filter ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    {a : Θ × ℝ → ℝ} (hm : Measurable a) (ha : Integrable a (ν.prod (gaussianReal 0 1)))
    {h : Θ → ℝ → ℝ → ℝ} (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ᶠ s in l, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ᶠ s in l,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hl : ∀ δ > 0, ∃ J, ∀ᶠ s in l,
      ∫ z, max (-J - uncurry atOverlap[h, s] z) 0 ∂teacherLaw[ν] ≤ δ)
    (hu : ∀ δ > 0, ∃ K, ∀ᶠ s in l, ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
      Real.exp (min (uncurry atOverlap[h, s] z) K)) ∂teacherLaw[ν] ≤ δ) :
    IsTeacherActivation ν f l := by
  obtain rfl : h = fun θ z y => f θ z y - a (θ, z) := by
    ext θ z y
    exact hh θ z y
  have hf' : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2 - a (x.1, x.2.1) := by fun_prop
  have hI := (hi.and he).mono fun s h => IsIntegrableActivation.of_integrable_exp
    (measurable_uncurry_overlap (f := fun θ z y => f θ z y - a (θ, z)) hf' s) h.1 h.2
  refine ⟨hf, hI.mono fun s hs => by
    simpa only [Prod.mk.eta, sub_add_cancel] using hs.add_const hm ha, fun δ hδ => ?_⟩
  obtain ⟨J, K, φ, hφ, hr⟩ :=
    exists_truncation (f := fun θ z y => f θ z y - a (θ, z)) hf' hi he hl hu (half_pos hδ)
  obtain ⟨T, hT, hT0⟩ := (((tendsto_integral_max_neg_sub_atTop
    ha.abs.neg).eventually_le_const (half_pos hδ)).and (eventually_ge_atTop 0)).exists
  let k (θ : Θ × ℝ) : ℝ := max (-T) (min (a θ) T)
  have hki : Integrable k (ν.prod (gaussianReal 0 1)) := .of_bound (by fun_prop) T
    (ae_of_all _ fun θ => abs_max_neg_min_right_le hT0 (a θ))
  have hki' : Integrable (fun θ => |k θ - a θ|) (ν.prod (gaussianReal 0 1)) := (hki.sub ha).abs
  have hk : ∫ θ, |k θ - a θ| ∂ν.prod (gaussianReal 0 1) ≤ δ / 2 :=
    (integral_mono hki' (((integrable_const _).sub ha.abs.neg).sup (integrable_const 0))
      fun θ => by
        rw [abs_sub_comm]
        exact abs_sub_max_neg_min_le hT0 (le_max_right _ _)
          ((by ring : |a θ| = T + (-T - -|a θ|)).trans_le
            (add_le_add_right (le_max_left _ _) T))).trans hT
  refine ⟨fun θ z y => min (max (f θ z y - a (θ, z)) (-J)) K + k (θ, z),
    fun θ z y => φ θ z y + |k (θ, z) - a (θ, z)|, ⟨max |J| |K| + T, by positivity⟩,
    fun θ z y h => (((h.sub continuousAt_const).max continuousAt_const).min
      continuousAt_const).add continuousAt_const, by fun_prop,
    fun θ z y => (abs_add_le _ _).trans (add_le_add (abs_min_max_neg_le _ J K)
      (abs_max_neg_min_right_le hT0 _)), by fun_prop, ?_⟩
  filter_upwards [hI, hr] with s hI ⟨h1, h2⟩
  have hg : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) fun θ y =>
      min (max (f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) - a (θ.1, θ.2)) (-J)) K :=
    .of_abs_le ((hI.measurable.max measurable_const).min measurable_const)
      fun _ _ => abs_min_max_neg_le _ J K
  refine ⟨by simpa only [Prod.mk.eta, sub_add_cancel] using h1.add_const hI hg ha hki, ?_⟩
  refine (integral_add h1.integrable (hki'.comp_fst _)).trans_le
    ((add_le_add h2 ?_).trans_eq (add_halves δ))
  exact (measurePreserving_fst.integral_comp_of_aestronglyMeasurable
    hki'.aestronglyMeasurable).trans_le hk

/-- **The lower truncation needs only uniform upper tails.** Let `l` be a filter on the overlaps,
let `a θ z` be integrable, and let `h = f - a`. Suppose that for the overlaps `s` in a set of `l`
the exponential of `h` is integrable, and that the error of a truncation of `exp h` from above is
small, uniformly in `s`. Then `max h (-J) + a` is an activation function for the perceptron with a
teacher, for every `J`. Nothing is assumed about the lower tails of `h`. -/
theorem max_add_of_uniform_upper_tails {l : Filter ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    {a : Θ × ℝ → ℝ} (hm : Measurable a) (ha : Integrable a (ν.prod (gaussianReal 0 1)))
    {h : Θ → ℝ → ℝ → ℝ} (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (he : ∀ᶠ s in l,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hu : ∀ δ > 0, ∃ K, ∀ᶠ s in l, ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
      Real.exp (min (uncurry atOverlap[h, s] z) K)) ∂teacherLaw[ν] ≤ δ) (J : ℝ) :
    IsTeacherActivation ν (fun θ z y => max (h θ z y) (-J) + a (θ, z)) l := by
  have hhm : Measurable fun x : Θ × ℝ × ℝ => h x.1 x.2.1 x.2.2 := by
    simp only [hh]
    fun_prop
  have he' : ∀ᶠ s in l, Integrable (fun z => Real.exp (max (uncurry atOverlap[h, s] z) (-J)))
      teacherLaw[ν] := he.mono fun s hs => by
    refine (hs.sup (integrable_const (Real.exp (-J)))).congr (.of_forall fun z => ?_)
    exact (Real.exp_monotone.map_max).symm
  refine of_uniform_truncation (by fun_prop) hm ha (h := fun θ z y => max (h θ z y) (-J))
    (fun θ z y => (add_sub_cancel_right _ _).symm) (he'.mono fun s hs => ?_) he'
    (fun δ hδ => ⟨J, .of_forall fun s => ?_⟩) fun δ hδ => ?_
  · refine integrable_of_le_of_le ((measurable_uncurry_overlap hhm s).max
      measurable_const).aestronglyMeasurable (.of_forall fun z => le_max_right _ _)
        (.of_forall fun z => ?_) (integrable_const (-J)) hs
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · refine (integral_eq_zero_of_ae (.of_forall fun z => ?_)).trans_le hδ.le
    exact max_eq_right (sub_nonpos.2 (le_max_right _ _))
  · obtain ⟨K, hK⟩ := hu δ hδ
    refine ⟨max K (-J), ?_⟩
    filter_upwards [he, he', hK] with s h1 h2 h3
    have hs := measurable_uncurry_overlap hhm s
    exact (integral_mono (h2.sub (integrable_exp_min (hs.max measurable_const).aemeasurable h2 _))
      (h1.sub (integrable_exp_min hs.aemeasurable h1 K))
        fun z => exp_max_sub_exp_min_le).trans h3

/-! ### Sufficient conditions with separate bounds for the two fields -/

omit [IsProbabilityMeasure ν] in
/-- The field of a configuration is a standard Gaussian variable and independent of the type, for
every overlap `s` with the teacher. -/
theorem measurePreserving_type_field [SFinite ν] (hs : s ∈ Icc (-1 : ℝ) 1) :
    MeasurePreserving (fun z : (Θ × ℝ) × ℝ => (z.1.1, s * z.1.2 + √(1 - s ^ 2) * z.2))
      teacherLaw[ν] (ν.prod (gaussianReal 0 1)) := by
  have h1 : s ^ 2 + √(1 - s ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one s).2 (abs_le.2 hs)))]
    ring
  exact ((MeasurePreserving.id ν).prod (IsGaussian.measurePreserving_smul_add_smul
    (μ := gaussianReal 0 1) (by simp) h1)).comp (measurePreserving_prodAssoc _ _ _)

section SeparateBounds

variable {a b c d : Θ → ℝ → ℝ}

/-- The integrability conditions at the overlap `s` if `-(c θ z + d θ y) ≤ f θ z y ≤ b θ y`, where
`c`, `d` and `exp b` are integrable. Then `exp f` is integrable as well. -/
private theorem isIntegrableActivation_and_integrable_exp_of_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ b x.1 y) (hs : s ∈ Icc (-1 : ℝ) 1) :
    IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s] ∧
      Integrable (fun z => Real.exp (uncurry atOverlap[f, s] z)) teacherLaw[ν] := by
  have hm := measurable_uncurry_overlap hf s
  have hT := measurePreserving_type_field (ν := ν) hs
  have hl' := (measurePreserving_fst (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae hl
  have hu' := (measurePreserving_fst (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae hu
  have hE := hT.integrable_comp_of_integrable hb
  have he : Integrable (fun z => Real.exp (uncurry atOverlap[f, s] z)) teacherLaw[ν] :=
    hE.mono' hm.exp.aestronglyMeasurable (hu'.mono fun z hz => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (hz _))
  exact ⟨.of_integrable_exp hm (integrable_of_le_of_le hm.aestronglyMeasurable
    (hl'.mono fun z hz => hz _) (hu'.mono fun z hz => (hz _).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
        ((hc.comp_fst _).add (hT.integrable_comp_of_integrable hd)).neg hE) he, he⟩

omit [IsProbabilityMeasure ν] in
/-- An upper bound `a θ z + b θ y` is reduced to the bound `b θ y`: the function `a` has a
measurable version `a'`, and `f - a'` satisfies the bounds with `a = 0`. -/
private theorem exists_measurable_sub_bounds
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ a x.1 x.2 + b x.1 y) :
    ∃ a' : Θ × ℝ → ℝ, Measurable a' ∧ Integrable a' (ν.prod (gaussianReal 0 1)) ∧
      (∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y,
        -((c x.1 x.2 + a' (x.1, x.2)) + d x.1 y) ≤ f x.1 x.2 y - a' (x.1, x.2)) ∧
      ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y - a' (x.1, x.2) ≤ b x.1 y := by
  obtain ⟨a', hm, hae⟩ := ha.1.aemeasurable
  refine ⟨a', hm, ha.congr hae, hl.mono fun x hx y => by linarith [hx y], ?_⟩
  filter_upwards [hu, hae] with x hx h y
  have h : a x.1 x.2 = a' (x.1, x.2) := h
  linarith [hx y]

/-- Uniform truncation, if `-(c θ z + d θ y) ≤ f θ z y ≤ b θ y`: the errors are bounded by errors
for functions of `(θ, z)` and of `(θ, y)`. The laws of these pairs do not depend on the overlap. -/
private theorem uniform_truncation_of_le
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ b x.1 y) (hδ : 0 < δ) :
    (∃ J, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∫ z, max (-J - uncurry atOverlap[f, s] z) 0 ∂teacherLaw[ν] ≤ δ) ∧
    ∃ K, ∀ s ∈ Icc (-1 : ℝ) 1, ∫ z, (Real.exp (uncurry atOverlap[f, s] z) -
      Real.exp (min (uncurry atOverlap[f, s] z) K)) ∂teacherLaw[ν] ≤ δ := by
  have hbm : AEMeasurable (uncurry b) (ν.prod (gaussianReal 0 1)) :=
    Real.aemeasurable_of_aemeasurable_exp hb.aemeasurable
  have hfst := measurePreserving_fst (μ := ν.prod (gaussianReal 0 1)) (ν := gaussianReal 0 1)
  constructor
  · obtain ⟨J, h1, h2⟩ := (((tendsto_integral_max_neg_sub_atTop
      (hc.const_mul 2).neg).eventually_le_const (half_pos hδ)).and
        ((tendsto_integral_max_neg_sub_atTop
          (hd.const_mul 2).neg).eventually_le_const (half_pos hδ))).exists
    have hi {c : Θ → ℝ → ℝ} (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1))) :
        Integrable (fun z => max (-J - -(2 * uncurry c z)) 0) (ν.prod (gaussianReal 0 1)) :=
      ((integrable_const _).sub (hc.const_mul 2).neg).sup (integrable_const 0)
    refine ⟨J, fun s hs => ?_⟩
    have hT := measurePreserving_type_field (ν := ν) hs
    refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
      (((hi hc).comp_fst _).add (hT.integrable_comp_of_integrable (hi hd)))
        ((hfst.quasiMeasurePreserving.ae hl).mono fun z hz =>
          max_neg_sub_le_of_neg_add_le (hz _))).trans ?_
    refine (integral_add ((hi hc).comp_fst _) (hT.integrable_comp_of_integrable (hi hd))).trans_le
      ((add_le_add ?_ ?_).trans_eq (add_halves δ))
    · exact (hfst.integral_comp_of_aestronglyMeasurable (hi hc).aestronglyMeasurable).trans_le h1
    · exact (hT.integral_comp_of_aestronglyMeasurable (hi hd).aestronglyMeasurable).trans_le h2
  · obtain ⟨K, hK⟩ := ((tendsto_integral_exp_sub_exp_min_atTop hbm hb).eventually_le_const
      hδ).exists
    have hi := hb.sub (integrable_exp_min hbm hb K)
    refine ⟨K, fun s hs => ?_⟩
    have hT := measurePreserving_type_field (ν := ν) hs
    refine (integral_mono_of_nonneg (.of_forall fun _ => sub_nonneg.2
      (Real.exp_le_exp.2 (min_le_left _ _))) (hT.integrable_comp_of_integrable hi)
        ((hfst.quasiMeasurePreserving.ae hu).mono fun z hz => exp_sub_exp_min_le (hz _) K)).trans ?_
    exact (hT.integral_comp_of_aestronglyMeasurable hi.aestronglyMeasurable).trans_le hK

/-- **Separate bounds for the two fields are sufficient.** Let `-(c θ z + d θ y) ≤ f θ z y ≤
a θ z + b θ y` for almost all `(θ, z)` and all `y`, where `a θ G`, `c θ G`, `d θ G` and
`exp (b θ G)` are integrable for an independent standard Gaussian variable `G`. Each field has the
standard Gaussian law for every overlap, so the errors of a truncation are uniformly small. -/
theorem of_le_add (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ a x.1 x.2 + b x.1 y) :
    IsTeacherActivation ν f := by
  obtain ⟨a', hm, hai, hl', hu'⟩ := exists_measurable_sub_bounds ha hl hu
  have hca : Integrable (uncurry fun θ z => c θ z + a' (θ, z)) (ν.prod (gaussianReal 0 1)) :=
    hc.add hai
  have h (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) := isIntegrableActivation_and_integrable_exp_of_le
    (f := fun θ z y => f θ z y - a' (θ, z)) (by fun_prop) hb hca hd hl' hu' hs
  have ht {δ : ℝ} (hδ : 0 < δ) := uniform_truncation_of_le
    (f := fun θ z y => f θ z y - a' (θ, z)) hb hca hd hl' hu' hδ
  simp only [← eventually_principal] at ht
  exact .of_uniform_truncation hf hm hai (fun _ _ _ => rfl)
    (eventually_principal.2 fun s hs => (h s hs).1.integrable)
    (eventually_principal.2 fun s hs => (h s hs).2) (fun _ hδ => (ht hδ).1) fun _ hδ => (ht hδ).2

end SeparateBounds

/-- **Activation functions without a teacher.** If `u θ y` satisfies the integrability conditions
for random activation functions, then it is an activation function for the perceptron with a
teacher: it is a sum `k θ + b θ y` with integrable `k` and `exp b`. -/
theorem of_isIntegrableActivation {u : Θ → ℝ → ℝ} (hu : IsIntegrableActivation ν u) :
    IsTeacherActivation ν fun θ _ y => u θ y := by
  obtain ⟨k, b, hk, hb, h⟩ := hu.exists_eq_add
  exact of_le_add (a := fun θ _ => k θ) (b := b) (c := 0) (d := fun θ y => |u θ y|)
    (hu.measurable.comp (measurable_fst.prodMk measurable_snd.snd)) (hk.comp_fst _) hb
    (integrable_zero _ _ _) hu.integrable.abs
    (ae_of_all _ fun θ y => by simpa using neg_abs_le (u θ.1 y))
    (ae_of_all _ fun θ y => (h θ.1 y).le)

/-- **Linear growth is sufficient:** `|f θ z y| ≤ k θ + L (|z| + |y|)`, where `k` is integrable. -/
theorem of_linear_growth (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {k : Θ → ℝ}
    {L : ℝ} (hk : Integrable k ν) (hfk : ∀ θ z y, |f θ z y| ≤ k θ + L * (|z| + |y|)) :
    IsTeacherActivation ν f := by
  have hLi : Integrable (fun z : Θ × ℝ => L * |z.2|) (ν.prod (gaussianReal 0 1)) :=
    ((TauCeti.Probability.integrable_abs_gaussianReal _ _).const_mul L).comp_snd _
  have h1 : Integrable (fun z : Θ × ℝ => k z.1 + L * |z.2|) (ν.prod (gaussianReal 0 1)) :=
    (hk.comp_fst _).add hLi
  refine .of_le_add (a := fun θ z => k θ + L * |z|) (b := fun _ y => L * |y|)
    (c := fun θ z => k θ + L * |z|) (d := fun _ y => L * |y|) hf h1
      ((integrable_exp_mul_abs_gaussianReal L).comp_snd ν) h1 hLi
      (ae_of_all _ fun x y => ?_) (ae_of_all _ fun x y => ?_)
  · linarith [neg_le_of_abs_le (hfk x.1 x.2 y)]
  · linarith [le_of_abs_le (hfk x.1 x.2 y)]

/-- Bounded measurable functions are activation functions for the perceptron with a teacher. -/
theorem of_abs_le (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {C : ℝ}
    (hC : ∀ θ z y, |f θ z y| ≤ C) : IsTeacherActivation ν f :=
  .of_linear_growth (L := 0) hf (integrable_const C) (by simpa using hC)

end IsTeacherActivation

end SpinGlasses
