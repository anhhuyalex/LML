/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationReplacement
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula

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

* `SpinGlasses.integrable_and_integral_abs_isingPatternFreeEnergy_teacher_sub_le`: the error of the
  free energy.
* `SpinGlasses.tendsto_integral_abs_teacher_of_forall_exists_replacement`: the formula for every `f`
  that can be replaced by bounded functions.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_abs_freeEnergy_sub`: the formula.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_abs_freeEnergy_sub_iSup`: if `f θ z` is also
  continuous at `± z`, the limit is the supremum over the overlaps in `(-1, 1)`.
* `SpinGlasses.IsTeacherActivation.of_uniform_truncation`,
  `SpinGlasses.IsTeacherActivation.of_le_add`,
  `SpinGlasses.IsTeacherActivation.of_linear_growth`: sufficient conditions.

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

/-- **The error of the free energy with a teacher.** Let `g` be a replacement of `f` with the error
function `φ` at every overlap `s ∈ [-1, 1]`, and let the mean error be at most `δ`. Then the free
energies of `M` patterns differ in mean by at most `M δ`, for every teacher. -/
theorem integrable_and_integral_abs_isingPatternFreeEnergy_teacher_sub_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hg : Measurable fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2)
    (hφ : Measurable fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2)
    (h : ∀ s ∈ Icc (-1 : ℝ) 1, IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
        ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ)
    {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) (M : ℕ) :
    Integrable (fun x => isingPatternFreeEnergy teacherEnergy[N, g, τ] x -
        isingPatternFreeEnergy teacherEnergy[N, f, τ] x)
          (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ∧
      ∫ x, |isingPatternFreeEnergy teacherEnergy[N, g, τ] x -
        isingPatternFreeEnergy teacherEnergy[N, f, τ] x|
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤ M * δ := by
  obtain ⟨T, hT, hTr⟩ := exists_measurePreserving_teacherEnergy_resampled ν hN τ M
  have hTe (f : Θ → ℝ → ℝ → ℝ) (x : Fin M → (Θ × ℝ) × (Fin N → ℝ)) :
      isingPatternFreeEnergy teacherEnergy[N, f, τ] (T x) =
        isingPatternFreeEnergy resampledEnergy[N, f, τ] x := by
    simp only [isingPatternFreeEnergy_def, hTr]
  have hs (σ : Fin N → ℤˣ) : overlap[N, τ, σ] ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp) τ σ)
  have hlaw (σ : Fin N → ℤˣ) := identDistrib_resampledEnergy (ν := ν) hφ hN τ σ
  have h0 := (h 0 (by norm_num)).1
  have key := integrable_and_integral_abs_isingPatternFreeEnergy_sub_le (δ := δ)
    (ρ := typedPatternLaw[ν.prod (gaussianReal 0 1), N]) (U := resampledEnergy[N, f, τ])
    (U' := resampledEnergy[N, g, τ]) (φ := resampledEnergy[N, φ, τ])
    (measurable_resampledEnergy hf τ) (measurable_resampledEnergy hg τ)
    (fun σ x => by simpa using h0.nonneg x.1 _)
    (fun σ => (hlaw σ).integrable_iff.2 (h _ (hs σ)).1.integrable)
    (fun σ => (hlaw σ).integral_eq.trans_le (h _ (hs σ)).2)
    (fun x P _ => by simpa using h0.abs_log_integral_exp_sub_le x.1 (fun σ =>
      overlap[N, τ, σ] * x.1.2 +
        (patternField[N, σ, x.2] - overlap[N, τ, σ] * patternField[N, τ, x.2])) P) M
  have hm : Measurable fun x : Fin M → Θ × (Fin N → ℝ) =>
      isingPatternFreeEnergy teacherEnergy[N, g, τ] x -
        isingPatternFreeEnergy teacherEnergy[N, f, τ] x :=
    (measurable_isingPatternFreeEnergy (measurable_teacherEnergy hg τ)).sub
      (measurable_isingPatternFreeEnergy (measurable_teacherEnergy hf τ))
  simp only [← hTe] at key
  exact ⟨(hT.integrable_comp hm.aestronglyMeasurable).1 key.1,
    (hT.integral_comp_of_aestronglyMeasurable hm.norm.aestronglyMeasurable).symm.trans_le key.2⟩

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
/-- The error of the mean energy of the configurations `± τ` is at most `δ`: it is the mean energy
at the overlap `t = ± 1`. -/
private theorem abs_integral_mul_field_sub_le [SFinite ν] {t : ℝ} (ht : t ^ 2 = 1)
    (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t])
    (hg : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, t])
    (h : IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, t] atOverlap[g, t] atOverlap[φ, t])
    (hδ : ∫ z, uncurry atOverlap[φ, t] z ∂teacherLaw[ν] ≤ δ) :
    |∫ θ, g θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) -
      ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1)| ≤ δ := by
  have hfi := hf.integrable.integral_prod_left
  have hgi := hg.integrable.integral_prod_left
  have hφi := h.integrable.integral_prod_left
  have hle := h.abs_sub_le
  rw [integral_prod _ h.integrable] at hδ
  simp only [uncurry, ht, sub_self, Real.sqrt_zero, zero_mul, add_zero, integral_const,
    probReal_univ, one_smul] at hfi hgi hφi hδ hle
  rw [← integral_sub hgi hfi]
  exact abs_integral_le_integral_abs.trans ((integral_mono (hgi.sub hfi).abs hφi fun θ =>
    hle θ 0).trans hδ)

/-- **The Parisi formula with a teacher for activation functions that can be replaced by bounded
functions.** Let `f` satisfy the integrability conditions at every overlap `s ∈ [-1, 1]`. For every
`δ > 0` let there be a bounded measurable `g` which replaces `f` at every overlap, with a mean error
of at most `δ`. If `M N / N → α > 0`, then the free energy per spin converges in `L¹` to the same
value as for bounded activation functions, for all teachers `τ N`. -/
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
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
      max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine tendsto_integral_norm_sub_of_forall_exists (E := ℝ)
    (P := fun N : ℕ => Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) fun ε hε => ?_
  have hα1 : 0 < α + 1 := by positivity
  obtain ⟨g, φ, C, hg, hC, hφ, hr⟩ := h (ε / (α + 1)) (by positivity)
  have hgi (s : ℝ) : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s] :=
    .of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _
  have hαε : α * (ε / (α + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hα1, mul_comm]
    exact mul_le_mul_of_nonneg_left (lt_add_one α).le hε.le
  have hend (t : ℝ) (ht : t ^ 2 = 1) (ht1 : t ∈ Icc (-1 : ℝ) 1) :
      |(α * ∫ θ, g θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2) -
        (α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2)| ≤ ε := by
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hα]
    exact (mul_le_mul_of_nonneg_left (abs_integral_mul_field_sub_le ht (hfi t ht1) (hgi t)
      (hr t ht1).1 (hr t ht1).2) hα.le).trans hαε
  have h1 := hend 1 (one_pow 2) (by norm_num)
  have h2 := hend (-1) (by norm_num) (by norm_num)
  simp only [one_mul, neg_mul] at h1 h2
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  refine ⟨_, _, (abs_max_sub_max_le_max _ _ _ _).trans (max_le (abs_iSup_sub_iSup_le fun s =>
    (abs_teacherParisiValue_sub_le (hfi s (Ioo_subset_Icc_self s.property)) (hgi s)
      (hr s (Ioo_subset_Icc_self s.property)).1 (hr s (Ioo_subset_Icc_self s.property)).2
        s.property hα.le).trans hαε) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2))),
    tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le
      (U := fun N => teacherEnergy[N, g, τ N]) (fun N σ => measurable_teacherEnergy hg (τ N) σ)
      (fun N σ y => hC _ _ _) hM
        (tendsto_integral_isingPatternFreeEnergy_teacher hg hC hα hM τ), ?_⟩
  filter_upwards [eventually_ne_atTop 0, hM.eventually_le_const (lt_add_one α)] with N hN hN1
  have hN0 : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  obtain ⟨h3, h4⟩ := integrable_and_integral_abs_isingPatternFreeEnergy_teacher_sub_le hf hg hφ hr
    hN (τ N) (M N)
  simp only [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos hN0, integral_const_mul,
    abs_sub_comm (isingPatternFreeEnergy teacherEnergy[N, f, τ N] _)]
  refine ⟨((memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le
    (measurable_teacherEnergy hg (τ N)) (fun σ y => hC _ _ _) (M N)).1.integrable
      one_le_two).const_mul _, (h3.neg.congr (.of_forall fun x => neg_sub _ _)).const_mul _, ?_⟩
  calc _ ≤ (N : ℝ)⁻¹ * (M N * (ε / (α + 1))) := mul_le_mul_of_nonneg_left h4 hN0.le
    _ = M N / N * (ε / (α + 1)) := by ring
    _ ≤ (α + 1) * (ε / (α + 1)) := mul_le_mul_of_nonneg_right hN1 (by positivity)
    _ = ε := mul_div_cancel₀ ε hα1.ne'

/-! ### Activation functions that are uniformly approximable at all overlaps -/

/-- **An activation function for a perceptron with a teacher.** The measurable function `f`
satisfies the integrability conditions at every overlap `s ∈ [-1, 1]` with the teacher. For every `δ
> 0` it can be replaced by a bounded measurable function `g`, with an error of at most `δ` in mean
at every overlap. The function `g` is continuous in the field of the student wherever `f` is.
Sufficient conditions are `IsTeacherActivation.of_uniform_truncation`,
`IsTeacherActivation.of_le_add`, `IsTeacherActivation.of_linear_growth` and
`IsTeacherActivation.of_abs_le`. -/
structure IsTeacherActivation (ν : Measure Θ) (f : Θ → ℝ → ℝ → ℝ) : Prop where
  /-- The function is measurable in all variables together. -/
  measurable : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2
  /-- The integrability conditions hold at every overlap. -/
  isIntegrableActivation : ∀ s ∈ Icc (-1 : ℝ) 1,
    IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s]
  /-- A bounded function approximates `f` at all overlaps at the same time. -/
  exists_replacement : ∀ δ > 0, ∃ (g φ : Θ → ℝ → ℝ → ℝ) (C : ℝ≥0),
    (∀ θ z y, ContinuousAt (f θ z) y → ContinuousAt (g θ z) y) ∧
    Measurable (fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2) ∧ (∀ θ z y, |g θ z y| ≤ C) ∧
    Measurable (fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) ∧
    ∀ s ∈ Icc (-1 : ℝ) 1, IsActivationReplacement (ν.prod (gaussianReal 0 1))
      atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
        ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ

namespace IsTeacherActivation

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
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) :=
  tendsto_integral_abs_teacher_of_forall_exists_replacement hf.measurable hf.isIntegrableActivation
    (fun δ hδ => let ⟨g, φ, C, _, h⟩ := hf.exists_replacement δ hδ; ⟨g, φ, C, h⟩) hα hM τ

/-- The free energy is integrable. -/
theorem integrable_freeEnergy (hf : IsTeacherActivation ν f) {N : ℕ} (hN : N ≠ 0)
    (τ : Fin N → ℤˣ) (M : ℕ) : Integrable (fun x => isingPatternFreeEnergy teacherEnergy[N, f, τ] x)
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  obtain ⟨g, φ, C, -, hg, hC, hφ, hr⟩ := hf.exists_replacement 1 one_pos
  have h1 := (memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le
    (ρ := typedPatternLaw[ν, N]) (measurable_teacherEnergy hg τ)
      (fun σ y => hC _ _ _) M).1.integrable one_le_two
  have h2 := integrable_and_integral_abs_isingPatternFreeEnergy_teacher_sub_le hf.measurable hg hφ
    hr hN τ M
  exact (h1.sub h2.1).congr (.of_forall fun _ => sub_sub_cancel _ _)

/-- **The end conditions for a continuous activation function.** If `f θ z` is continuous at `t z`
for almost all `(θ, z)`, where `t = ± 1`, then the value `α 𝔼 f θ z (t z) - log 2` of the
configuration `t τ` is at most the supremum of the variational values over the overlaps in
`(-1, 1)`. -/
theorem mul_integral_sub_log_two_le_iSup (hf : IsTeacherActivation ν f) (hα : 0 < α) {t : ℝ}
    (ht : t ^ 2 = 1)
    (hcont : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (t * θ.2)) :
    α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤
      ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, φ, C, hgc, hg, hC, hφ, hr⟩ := hf.exists_replacement (ε / (2 * α)) (by positivity)
  have hfi := hf.isIntegrableActivation
  have hgi (s : ℝ) : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s] :=
    .of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _
  have hαε : α * (ε / (2 * α)) = ε / 2 := by field_simp
  have ht1 : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht.le)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (abs_integral_mul_field_sub_le ht (hfi t ht1)
    (hgi t) (hr t ht1).1 (hr t ht1).2)).1 hα.le
  have h2 := mul_integral_sub_log_two_le_iSup_teacherParisiValue (ν := ν) hg hC hα.le ht
    (hcont.mono fun θ h => hgc _ _ _ h)
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have h3 := abs_iSup_sub_iSup_le fun s : Ioo (-1 : ℝ) 1 =>
    abs_teacherParisiValue_sub_le (hfi s (Ioo_subset_Icc_self s.property)) (hgi s)
      (hr s (Ioo_subset_Icc_self s.property)).1 (hr s (Ioo_subset_Icc_self s.property)).2
        s.property hα.le
  rw [mul_neg, hαε, mul_sub] at h1
  rw [hαε] at h3
  linarith [(abs_le.1 h3).2]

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
  have h1 := hf.mul_integral_sub_log_two_le_iSup (t := 1) hα (one_pow 2)
    (hcont.mono fun θ h => by simpa using h.1)
  have h2 := hf.mul_integral_sub_log_two_le_iSup (t := -1) hα (by norm_num)
    (hcont.mono fun θ h => by simpa using h.2)
  simp only [one_mul, neg_mul] at h1 h2
  simpa only [max_eq_left (max_le h1 h2)] using hf.tendsto_integral_abs_freeEnergy_sub hα hM τ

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

/-- Truncation at all overlaps at the same time: the lower level is chosen first. -/
private theorem exists_truncation (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν])
    (he : ∀ s ∈ Icc (-1 : ℝ) 1,
      Integrable (fun z => Real.exp (uncurry atOverlap[f, s] z)) teacherLaw[ν])
    (hl : ∀ δ > 0, ∃ J, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∫ z, max (-J - uncurry atOverlap[f, s] z) 0 ∂teacherLaw[ν] ≤ δ)
    (hu : ∀ δ > 0, ∃ K, ∀ s ∈ Icc (-1 : ℝ) 1, ∫ z, (Real.exp (uncurry atOverlap[f, s] z) -
      Real.exp (min (uncurry atOverlap[f, s] z) K)) ∂teacherLaw[ν] ≤ δ) (hδ : 0 < δ) :
    ∃ (J K : ℝ) (φ : Θ → ℝ → ℝ → ℝ), Measurable (fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsActivationReplacement (ν.prod (gaussianReal 0 1)) atOverlap[f, s]
        (fun θ y => min (max (atOverlap[f, s] θ y) (-J)) K) atOverlap[φ, s] ∧
          ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ := by
  obtain ⟨J, hJ⟩ := hl (δ / 2) (half_pos hδ)
  obtain ⟨K, hK⟩ := hu (Real.exp (-J) * (δ / 2)) (by positivity)
  refine ⟨J, max K (-J), fun θ z y => max (-J - f θ z y) 0 + Real.exp J *
    (Real.exp (max (f θ z y) (-J)) - Real.exp (min (max (f θ z y) (-J)) (max K (-J)))),
    by fun_prop, fun s hs => ?_⟩
  have hr := isActivationReplacement_truncation (.of_integrable_exp
    (measurable_uncurry_overlap hf s) (hi s hs) (he s hs)) (he s hs) (le_max_right K (-J))
  have h1 : Integrable (fun z => max (-J - uncurry atOverlap[f, s] z) 0) teacherLaw[ν] :=
    ((integrable_const _).sub (hi s hs)).sup (integrable_const 0)
  have h2 := ((he s hs).sub (integrable_exp_min
    (measurable_uncurry_overlap hf s).aemeasurable (he s hs) K)).const_mul (Real.exp J)
  refine ⟨hr, (integral_mono hr.integrable (h1.add h2) fun z => add_le_add_right
    (mul_le_mul_of_nonneg_left exp_max_sub_exp_min_le (Real.exp_pos J).le) _).trans ?_⟩
  refine (integral_add h1 h2).trans_le ((add_le_add (hJ s hs) ?_).trans_eq (add_halves δ))
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hK s hs) (Real.exp_pos J).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- **Uniform integrability at all overlaps is sufficient.** Let `a θ z` be integrable, and let
`h = f - a`. Suppose that at every overlap `s ∈ [-1, 1]` the function `h` and its exponential are
integrable, and that the error of a truncation of `h` from below and the error of a truncation of
`exp h` from above are small, uniformly in `s`. Then `f` is an activation function for the
perceptron with a teacher. No exponential moment of `a` is needed, because `a` adds the same number
to the energies of all configurations. The approximation is
`min (max (f - a) (-J)) K + max (-T) (min a T)`. -/
theorem of_uniform_truncation (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    {a : Θ × ℝ → ℝ} (hm : Measurable a) (ha : Integrable a (ν.prod (gaussianReal 0 1)))
    {h : Θ → ℝ → ℝ → ℝ} (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ s ∈ Icc (-1 : ℝ) 1,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hl : ∀ δ > 0, ∃ J, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∫ z, max (-J - uncurry atOverlap[h, s] z) 0 ∂teacherLaw[ν] ≤ δ)
    (hu : ∀ δ > 0, ∃ K, ∀ s ∈ Icc (-1 : ℝ) 1, ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
      Real.exp (min (uncurry atOverlap[h, s] z) K)) ∂teacherLaw[ν] ≤ δ) :
    IsTeacherActivation ν f := by
  obtain rfl : h = fun θ z y => f θ z y - a (θ, z) := by
    ext θ z y
    exact hh θ z y
  have hf' : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2 - a (x.1, x.2.1) := by fun_prop
  have hI (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) := IsIntegrableActivation.of_integrable_exp
    (measurable_uncurry_overlap (f := fun θ z y => f θ z y - a (θ, z)) hf' s) (hi s hs) (he s hs)
  refine ⟨hf, fun s hs => by
    simpa only [Prod.mk.eta, sub_add_cancel] using (hI s hs).add_const hm ha, fun δ hδ => ?_⟩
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
      (abs_max_neg_min_right_le hT0 _)), by fun_prop, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hr s hs
  have hg : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) fun θ y =>
      min (max (f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) - a (θ.1, θ.2)) (-J)) K :=
    .of_abs_le (((hI s hs).measurable.max measurable_const).min measurable_const)
      fun _ _ => abs_min_max_neg_le _ J K
  refine ⟨by simpa only [Prod.mk.eta, sub_add_cancel] using h1.add_const (hI s hs) hg ha hki, ?_⟩
  refine (integral_add h1.integrable (hki'.comp_fst _)).trans_le
    ((add_le_add h2 ?_).trans_eq (add_halves δ))
  exact (measurePreserving_fst.integral_comp_of_aestronglyMeasurable
    hki'.aestronglyMeasurable).trans_le hk

/-! ### Sufficient conditions with separate bounds for the two fields -/

omit [IsProbabilityMeasure ν] in
/-- The field of a configuration is a standard Gaussian variable and independent of the type, for
every overlap `s` with the teacher. -/
private theorem measurePreserving_type_field [SFinite ν] (hs : s ∈ Icc (-1 : ℝ) 1) :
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
  exact .of_uniform_truncation hf hm hai (fun _ _ _ => rfl) (fun s hs => (h s hs).1.integrable)
    (fun s hs => (h s hs).2) (fun _ hδ => (ht hδ).1) fun _ hδ => (ht hδ).2

end SeparateBounds

/-- **Linear growth is sufficient:** `|f θ z y| ≤ k θ + L (|z| + |y|)`, where `k` is integrable. -/
theorem of_linear_growth (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {k : Θ → ℝ}
    {L : ℝ} (hk : Integrable k ν) (hfk : ∀ θ z y, |f θ z y| ≤ k θ + L * (|z| + |y|)) :
    IsTeacherActivation ν f := by
  have hLi : Integrable (fun z : Θ × ℝ => L * |z.2|) (ν.prod (gaussianReal 0 1)) :=
    (integrable_abs_id_gaussianReal.const_mul L).comp_snd _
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
