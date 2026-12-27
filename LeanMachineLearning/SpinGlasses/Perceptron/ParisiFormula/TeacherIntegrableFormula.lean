/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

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
* Such functions `g` exist if `-(c θ z + d θ y) ≤ f θ z y ≤ a θ z + b θ y`, where `a`, `c`, `d` and
  `exp b` are integrable. The bounds separate the two fields, and each field has the standard
  Gaussian law for every overlap. So the error of a truncation is small at all overlaps at the same
  time. The function `a` needs no exponential moment, because it does not depend on `σ`: it adds the
  same number to the energies of all configurations.
* Without a teacher, `f θ y` satisfies the integrability conditions of `RandomActivationValue.lean`
  only if it is such a sum `a θ + b θ y`, by `IsIntegrableActivation.exists_eq_add`. So the
  conditions here contain the conditions without a teacher.

## Main results

* `SpinGlasses.integrable_and_integral_abs_isingPatternFreeEnergy_teacher_sub_le`: the error of the
  free energy.
* `SpinGlasses.tendsto_integral_abs_teacher_of_forall_exists_replacement`: the formula for every `f`
  that can be replaced by bounded functions.
* `SpinGlasses.tendsto_integral_abs_isingPatternFreeEnergy_teacher_sub_of_le_add`: the formula for
  separate bounds of the two fields.
* `SpinGlasses.tendsto_integral_abs_isingPatternFreeEnergy_teacher_sub_iSup_of_le_add`: if `f θ z`
  is also continuous at `± z`, the limit is the supremum over the overlaps in `(-1, 1)`.
* `SpinGlasses.tendsto_integral_abs_isingPatternFreeEnergy_teacher_sub_of_linear_growth`: the case
  of linear growth.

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
  obtain ⟨T, hT, hTe⟩ := exists_measurePreserving_isingPatternFreeEnergy_resampled ν hN τ M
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

/-! ### Bounds that separate the two fields -/

/-- The increments of the function `x ↦ exp x` above the level `K` are monotone. -/
private theorem exp_sub_exp_min_le {x y : ℝ} (h : x ≤ y) (K : ℝ) :
    Real.exp x - Real.exp (min x K) ≤ Real.exp y - Real.exp (min y K) := by
  rcases le_total x K with hx | hx
  · rw [min_eq_left hx, sub_self]
    exact sub_nonneg.2 (Real.exp_le_exp.2 (min_le_left _ _))
  · rw [min_eq_right hx, min_eq_right (hx.trans h)]
    exact sub_le_sub_right (Real.exp_le_exp.2 h) _

/-- The error of the truncation at the levels `-J` and `K` is at most the sum of a function of the
first field and a function of the second field, because `c + d ≤ max (2 c) (2 d)`. -/
private theorem truncation_error_le {t b c d J K : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hl : -(c + d) ≤ t) (hu : t ≤ b) :
    max (-J - t) 0 + Real.exp J * (Real.exp (max t (-J)) - Real.exp (min (max t (-J)) K)) ≤
      max (-J - -(2 * c)) 0 + (max (-J - -(2 * d)) 0 +
        Real.exp J * (Real.exp b - Real.exp (min b K))) := by
  have h1 : max (-J - t) 0 ≤ max (-J - -(2 * c)) 0 + max (-J - -(2 * d)) 0 := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    rcases le_total c d with h | h
    · linarith [le_max_left (-J - -(2 * d)) 0, le_max_right (-J - -(2 * c)) 0]
    · linarith [le_max_left (-J - -(2 * c)) 0, le_max_right (-J - -(2 * d)) 0]
  have h2 : Real.exp (max t (-J)) - Real.exp (min (max t (-J)) K) ≤
      Real.exp b - Real.exp (min b K) := by
    rcases le_total t (-J) with h | h
    · rw [max_eq_right h, min_eq_left (by linarith), sub_self]
      exact sub_nonneg.2 (Real.exp_le_exp.2 (min_le_left _ _))
    · rw [max_eq_left h]
      exact exp_sub_exp_min_le hu K
  linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos J).le]

/-- The error of the truncation of a number at the levels `± J`. -/
private theorem abs_min_max_neg_sub_self_le {J : ℝ} (hJ : 0 ≤ J) (x : ℝ) :
    |min (max x (-J)) J - x| ≤ max (-J - -|x|) 0 := by
  rcases le_total x (-J) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith), abs_of_nonneg (by linarith)]
    exact (by linarith [neg_le_abs x] : -J - x ≤ -J - -|x|).trans (le_max_left _ _)
  · rw [max_eq_left h]
    rcases le_total x J with h' | h'
    · simp [min_eq_left h']
    · rw [min_eq_right h', abs_of_nonpos (by linarith)]
      exact (by linarith [le_abs_self x] : -(J - x) ≤ -J - -|x|).trans (le_max_left _ _)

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

/-- **Integrability at every overlap.** Let `-(c θ z + d θ y) ≤ f θ z y ≤ a θ z + b θ y` for almost
all `(θ, z)` and all `y`, where `a`, `c`, `d` and `exp b` are integrable. Then `f` satisfies the
integrability conditions at every overlap `s ∈ [-1, 1]`. -/
theorem isIntegrableActivation_atOverlap_of_le_add
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ a x.1 x.2 + b x.1 y)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s] := by
  obtain ⟨a', hm, hai, hl', hu'⟩ := exists_measurable_sub_bounds ha hl hu
  have h := (isIntegrableActivation_and_integrable_exp_of_le (f := fun θ z y => f θ z y - a' (θ, z))
    (c := fun θ z => c θ z + a' (θ, z)) (by fun_prop) hb (hc.add hai) hd hl' hu' hs).1
  simpa only [Prod.mk.eta, sub_add_cancel] using h.add_const hm hai

/-- The truncation errors have a small mean: `J` is chosen first, and then `K`. -/
private theorem eventually_integral_truncation_error_le
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hδ : 0 < δ) :
    ∀ᶠ J in atTop, ∀ᶠ K in atTop,
      Integrable (fun z => max (-J - -(2 * uncurry d z)) 0 + Real.exp J *
        (Real.exp (uncurry b z) - Real.exp (min (uncurry b z) K))) (ν.prod (gaussianReal 0 1)) ∧
      ∫ z, (max (-J - -(2 * uncurry d z)) 0 + Real.exp J *
        (Real.exp (uncurry b z) - Real.exp (min (uncurry b z) K))) ∂ν.prod (gaussianReal 0 1) ≤
          δ := by
  have hbm : AEMeasurable (uncurry b) (ν.prod (gaussianReal 0 1)) :=
    Real.aemeasurable_of_aemeasurable_exp hb.aemeasurable
  filter_upwards [(tendsto_integral_max_neg_sub_atTop
    (hd.const_mul 2).neg).eventually_le_const (half_pos hδ)] with J hJ
  filter_upwards [((tendsto_integral_exp_sub_exp_min_atTop hbm hb).const_mul
    (Real.exp J)).eventually_le_const (u := δ / 2) (by simpa using hδ)] with K hK
  have h1 : Integrable (fun z => max (-J - -(2 * uncurry d z)) 0) (ν.prod (gaussianReal 0 1)) :=
    ((integrable_const _).sub (hd.const_mul 2).neg).sup (integrable_const 0)
  have h2 := (hb.sub (integrable_exp_min hbm hb K)).const_mul (Real.exp J)
  refine ⟨h1.add h2, (integral_add h1 h2).trans_le ?_⟩
  rw [integral_const_mul]
  exact (add_le_add hJ hK).trans_eq (add_halves δ)

/-- Truncation at all overlaps at the same time, if the upper bound depends only on the type and on
the second field. -/
private theorem exists_truncation_atOverlap_of_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ b x.1 y) (hδ : 0 < δ) :
    ∃ (J K : ℝ) (φ : Θ → ℝ → ℝ → ℝ), Measurable (fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsActivationReplacement (ν.prod (gaussianReal 0 1)) atOverlap[f, s]
        (fun θ y => min (max (atOverlap[f, s] θ y) (-J)) K) atOverlap[φ, s] ∧
          ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ := by
  obtain ⟨J, ⟨hJ1, hJ2⟩, hJ⟩ := (((eventually_integral_truncation_error_le hb hd
    (half_pos hδ)).and ((tendsto_integral_max_neg_sub_atTop
      (hc.const_mul 2).neg).eventually_le_const (half_pos hδ))).and (eventually_ge_atTop 0)).exists
  obtain ⟨K, h2, hK⟩ := (hJ1.and (eventually_ge_atTop 0)).exists
  have h1 : Integrable (fun z => max (-J - -(2 * uncurry c z)) 0) (ν.prod (gaussianReal 0 1)) :=
    ((integrable_const _).sub (hc.const_mul 2).neg).sup (integrable_const 0)
  refine ⟨J, K, fun θ z y => max (-J - f θ z y) 0 +
    Real.exp J * (Real.exp (max (f θ z y) (-J)) - Real.exp (min (max (f θ z y) (-J)) K)),
    by fun_prop, fun s hs => ?_⟩
  obtain ⟨hi, he⟩ := isIntegrableActivation_and_integrable_exp_of_le hf hb hc hd hl hu hs
  have hr := isActivationReplacement_truncation hi he (by linarith : -J ≤ K)
  have hT := measurePreserving_type_field (ν := ν) hs
  have hlu := (measurePreserving_fst (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae (hl.and hu)
  refine ⟨hr, (integral_mono_ae hr.integrable ((h1.comp_fst _).add
    (hT.integrable_comp_of_integrable h2.1)) (hlu.mono fun z hz =>
      truncation_error_le hJ hK (hz.1 _) (hz.2 _))).trans ?_⟩
  refine (integral_add (h1.comp_fst _) (hT.integrable_comp_of_integrable h2.1)).trans_le
    ((add_le_add ?_ ?_).trans_eq (add_halves δ))
  · exact (measurePreserving_fst.integral_comp_of_aestronglyMeasurable
      h1.aestronglyMeasurable).trans_le hJ2
  · exact (hT.integral_comp_of_aestronglyMeasurable h2.1.aestronglyMeasurable).trans_le h2.2

/-- **Truncation at all overlaps at the same time.** Under separate bounds for the two fields, the
function `f` can be replaced by a bounded function `g`, with an error that is small at every overlap
`s ∈ [-1, 1]`. Here `g = min (max (f - a) (-J)) K + min (max a (-T)) T`, for a measurable version of
the bound `a`. So `g` is continuous in `y` wherever `f` is. -/
theorem exists_replacement_atOverlap_of_le_add
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ a x.1 x.2 + b x.1 y) (hδ : 0 < δ) :
    ∃ (g φ : Θ → ℝ → ℝ → ℝ) (C : ℝ≥0),
      (∀ θ z y, ContinuousAt (f θ z) y → ContinuousAt (g θ z) y) ∧
      Measurable (fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2) ∧ (∀ θ z y, |g θ z y| ≤ C) ∧
      Measurable (fun x : Θ × ℝ × ℝ => φ x.1 x.2.1 x.2.2) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsActivationReplacement (ν.prod (gaussianReal 0 1))
        atOverlap[f, s] atOverlap[g, s] atOverlap[φ, s] ∧
          ∫ z, uncurry atOverlap[φ, s] z ∂teacherLaw[ν] ≤ δ := by
  obtain ⟨a', hm, hai, hl', hu'⟩ := exists_measurable_sub_bounds ha hl hu
  have hf' : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2 - a' (x.1, x.2.1) := by fun_prop
  have hca : Integrable (uncurry fun θ z => c θ z + a' (θ, z)) (ν.prod (gaussianReal 0 1)) :=
    hc.add hai
  obtain ⟨J, K, φ, hφ, hr⟩ := exists_truncation_atOverlap_of_le
    (f := fun θ z y => f θ z y - a' (θ, z)) hf' hb hca hd hl' hu' (half_pos hδ)
  obtain ⟨T, hT, hT0⟩ := (((tendsto_integral_max_neg_sub_atTop
    hai.abs.neg).eventually_le_const (half_pos hδ)).and (eventually_ge_atTop 0)).exists
  let k (θ : Θ × ℝ) : ℝ := min (max (a' θ) (-T)) T
  have hki : Integrable k (ν.prod (gaussianReal 0 1)) := .of_bound (by fun_prop) (max |T| |T|)
    (ae_of_all _ fun θ => abs_min_max_neg_le (a' θ) T T)
  have hki' : Integrable (fun θ => |k θ - a' θ|) (ν.prod (gaussianReal 0 1)) := (hki.sub hai).abs
  have hk : ∫ θ, |k θ - a' θ| ∂ν.prod (gaussianReal 0 1) ≤ δ / 2 :=
    (integral_mono hki' (((integrable_const _).sub hai.abs.neg).sup (integrable_const 0))
      fun θ => abs_min_max_neg_sub_self_le hT0 (a' θ)).trans hT
  refine ⟨fun θ z y => min (max (f θ z y - a' (θ, z)) (-J)) K + k (θ, z),
    fun θ z y => φ θ z y + |k (θ, z) - a' (θ, z)|, ⟨max |J| |K| + max |T| |T|, by positivity⟩,
    fun θ z y h => (((h.sub continuousAt_const).max continuousAt_const).min
      continuousAt_const).add continuousAt_const, by fun_prop,
    fun θ z y => (abs_add_le _ _).trans (add_le_add (abs_min_max_neg_le _ J K)
      (abs_min_max_neg_le _ T T)), by fun_prop, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hr s hs
  have hi := (isIntegrableActivation_and_integrable_exp_of_le
    (f := fun θ z y => f θ z y - a' (θ, z)) hf' hb hca hd hl' hu' hs).1
  have hg : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) fun θ y =>
      min (max (f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) - a' (θ.1, θ.2)) (-J)) K :=
    .of_abs_le ((hi.measurable.max measurable_const).min measurable_const) fun _ _ =>
      abs_min_max_neg_le _ J K
  refine ⟨by simpa only [Prod.mk.eta, sub_add_cancel] using h1.add_const hi hg hai hki, ?_⟩
  refine (integral_add h1.integrable (hki'.comp_fst _)).trans_le
    ((add_le_add h2 ?_).trans_eq (add_halves δ))
  exact (measurePreserving_fst.integral_comp_of_aestronglyMeasurable
    hki'.aestronglyMeasurable).trans_le hk

/-- **The Parisi formula with a teacher for unbounded activation functions.** The energy of `σ` for
the pattern `(θ, y)` is `f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher. Let `f`
be measurable with `-(c θ z + d θ y) ≤ f θ z y ≤ a θ z + b θ y` for almost all `(θ, z)` and all `y`,
where `a θ G`, `c θ G`, `d θ G` and `exp (b θ G)` are integrable for an independent standard
Gaussian `G`. No exponential moment of `a` is needed. If `M N / N → α > 0`, then the free energy per
spin converges in `L¹` to the largest of three numbers: the supremum over the overlaps `s ∈ (-1, 1)`
of `teacherParisiValue ν f α s`, and the values `α 𝔼 f θ z z - log 2` and `α 𝔼 f θ z (-z) - log 2`
of the configurations `τ` and `-τ`. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_teacher_sub_of_le_add
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ a x.1 x.2 + b x.1 y)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
      max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) :=
  tendsto_integral_abs_teacher_of_forall_exists_replacement hf
    (fun _ hs => isIntegrableActivation_atOverlap_of_le_add hf ha hb hc hd hl hu hs)
    (fun _ hδ => let ⟨g, φ, C, _, h⟩ :=
      exists_replacement_atOverlap_of_le_add hf ha hb hc hd hl hu hδ; ⟨g, φ, C, h⟩) hα hM τ

/-- Under separate bounds for the two fields, the free energy is integrable. -/
theorem integrable_isingPatternFreeEnergy_teacher_of_le_add
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ a x.1 x.2 + b x.1 y)
    {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) (M : ℕ) :
    Integrable (fun x => isingPatternFreeEnergy teacherEnergy[N, f, τ] x)
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  obtain ⟨g, φ, C, -, hg, hC, hφ, hr⟩ :=
    exists_replacement_atOverlap_of_le_add hf ha hb hc hd hl hu one_pos
  have h1 := (memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le
    (ρ := typedPatternLaw[ν, N]) (measurable_teacherEnergy hg τ)
      (fun σ y => hC _ _ _) M).1.integrable one_le_two
  have h2 := integrable_and_integral_abs_isingPatternFreeEnergy_teacher_sub_le hf hg hφ hr hN τ M
  exact (h1.sub h2.1).congr (.of_forall fun _ => sub_sub_cancel _ _)

/-- **The end conditions for a continuous activation function,** under separate bounds for the two
fields. If `f θ z` is continuous at `t z` for almost all `(θ, z)`, where `t = ± 1`, then the value
`α 𝔼 f θ z (t z) - log 2` of the configuration `t τ` is at most the supremum of the variational
values over the overlaps in `(-1, 1)`. -/
theorem mul_integral_sub_log_two_le_iSup_teacherParisiValue_of_le_add
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ a x.1 x.2 + b x.1 y)
    (hα : 0 < α) {t : ℝ} (ht : t ^ 2 = 1)
    (hcont : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (t * θ.2)) :
    α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤
      ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, φ, C, hgc, hg, hC, hφ, hr⟩ := exists_replacement_atOverlap_of_le_add hf ha hb hc hd hl
    hu (by positivity : 0 < ε / (2 * α))
  have hfi (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :=
    isIntegrableActivation_atOverlap_of_le_add hf ha hb hc hd hl hu hs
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

/-- **The Parisi formula with a teacher for unbounded continuous activation functions.** If, in
addition to separate bounds for the two fields, `f θ z` is continuous at `z` and at `-z` for almost
all `(θ, z)`, then the limit is the supremum over the overlaps `s ∈ (-1, 1)` of the variational
values. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_teacher_sub_iSup_of_le_add
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hb : Integrable (fun z => Real.exp (uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(c x.1 x.2 + d x.1 y) ≤ f x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, f x.1 x.2 y ≤ a x.1 x.2 + b x.1 y)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ)
    (hcont : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) θ.2 ∧
      ContinuousAt (f θ.1 θ.2) (-θ.2)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
      ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have h1 := mul_integral_sub_log_two_le_iSup_teacherParisiValue_of_le_add (t := 1) hf ha hb hc hd
    hl hu hα (one_pow 2) (hcont.mono fun θ h => by simpa using h.1)
  have h2 := mul_integral_sub_log_two_le_iSup_teacherParisiValue_of_le_add (t := -1) hf ha hb hc hd
    hl hu hα (by norm_num) (hcont.mono fun θ h => by simpa using h.2)
  simp only [one_mul, neg_mul] at h1 h2
  simpa only [max_eq_left (max_le h1 h2)] using
    tendsto_integral_abs_isingPatternFreeEnergy_teacher_sub_of_le_add hf ha hb hc hd hl hu hα hM τ

end SeparateBounds

/-- **The case of linear growth.** Let `|f θ z y| ≤ k θ + L (|z| + |y|)`, where `k` is integrable.
Then the free energy per spin converges in `L¹` to the same three-term maximum. -/
theorem tendsto_integral_abs_isingPatternFreeEnergy_teacher_sub_of_linear_growth
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {k : Θ → ℝ} {L : ℝ}
    (hk : Integrable k ν) (hfk : ∀ θ z y, |f θ z y| ≤ k θ + L * (|z| + |y|))
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
      max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have hLi : Integrable (fun z : Θ × ℝ => L * |z.2|) (ν.prod (gaussianReal 0 1)) :=
    (integrable_abs_id_gaussianReal.const_mul L).comp_snd _
  have h1 : Integrable (fun z : Θ × ℝ => k z.1 + L * |z.2|) (ν.prod (gaussianReal 0 1)) :=
    (hk.comp_fst _).add hLi
  refine tendsto_integral_abs_isingPatternFreeEnergy_teacher_sub_of_le_add
    (a := fun θ z => k θ + L * |z|) (b := fun _ y => L * |y|) (c := fun θ z => k θ + L * |z|)
    (d := fun _ y => L * |y|) hf h1 ((integrable_exp_mul_abs_gaussianReal L).comp_snd ν) h1 hLi
      (ae_of_all _ fun x y => ?_) (ae_of_all _ fun x y => ?_) hα hM τ
  · linarith [neg_le_of_abs_le (hfk x.1 x.2 y)]
  · linarith [le_of_abs_le (hfk x.1 x.2 y)]

end SpinGlasses
