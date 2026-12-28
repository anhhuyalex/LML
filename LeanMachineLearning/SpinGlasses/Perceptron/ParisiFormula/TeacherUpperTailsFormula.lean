/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableUpperBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableLowerBound

/-!
# The Parisi formula with a teacher without uniform lower tails

Let `h = f - a`, where `a θ z` is integrable. This file proves the Parisi formula for the total free
energy of the perceptron with a teacher under these conditions:

* `h` and `exp h` are integrable at every single overlap `s ∈ [-1, 1]`;
* the upper tails of `exp h` are small, uniformly in the overlap;
* `f θ z` is continuous at `z` and at `-z`, for almost all `(θ, z)`.

There is no uniform condition on the lower tails of `h`, so `f` need not be the limit of bounded
functions, uniformly in the overlap, as in `IsTeacherActivation`. An important case is
`f θ z y ≤ a θ z`, for example `f = - loss` for a nonnegative loss function that is integrable at
every overlap.

The functions `max h (-J) + a` give upper bounds, which are known from
`IsTeacherActivation.tendsto_integral_abs_freeEnergy_sub_iSup`. By the continuity at `± z` their
variational values extend continuously to `[-1, 1]`, so by compactness one number `J` is enough for
all overlaps. The lower bound is known from
`eventually_iSup_teacherParisiValue_sub_le_integral_freeEnergy`.

## Main results

* `SpinGlasses.tendsto_integral_abs_freeEnergy_sub_of_uniform_upper_tails`: the Parisi formula.
* `SpinGlasses.tendsto_integral_abs_freeEnergy_sub_of_le`: the case `f θ z y ≤ a θ z`.

## References

* No source is known for these statements.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f h : Θ → ℝ → ℝ → ℝ} {a : Θ × ℝ → ℝ} {α : ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-- **The values of the configurations `± τ` are lower bounds.** Let `f` be integrable at every
overlap in `[-1, 1]`, let `t = ± 1` and `M N / N → α`. Then the mean free energy per spin is
eventually at least `α 𝔼 f θ z (t z) - log 2 - ε`, for all teachers `τ N`. -/
private theorem eventually_mul_integral_sub_log_two_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν])
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ)
    {t : ℝ} (ht : t ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 - ε ≤
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ N] x
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) := by
  filter_upwards [((hM.mul_const (∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1))).sub_const
    (Real.log 2)).eventually_const_lt (sub_lt_self _ hε), eventually_ne_atTop 0] with N h1 hN
  obtain ⟨σ, hσ⟩ := exists_overlap_eq_of_sq_eq_one hN (τ N) ht
  have h2 := sub_log_two_le_integral_isingPatternFreeEnergy_teacher hf hi hN (M N) (τ N) σ hσ
  simp only [ht, sub_self, Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ,
    one_smul] at h2
  linarith

/-- The variational values of `f` are bounded above if `f ≤ g`, where `g` satisfies the conditions
of `IsTeacherActivation` at all overlaps. -/
theorem IsTeacherActivation.bddAbove_range_teacherParisiValue_of_le {g : Θ → ℝ → ℝ → ℝ}
    (hg : IsTeacherActivation ν g) (hα : 0 ≤ α)
    (hf : ∀ s ∈ Ioo (-1 : ℝ) 1,
      IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hfg : ∀ θ z y, f θ z y ≤ g θ z y) :
    BddAbove (range fun s : Ioo (-1 : ℝ) 1 => teacherParisiValue ν f α s) :=
  (hg.bddAbove_range_teacherParisiValue hα).range_mono _ fun s =>
    teacherParisiValue_le_teacherParisiValue (hf s s.property)
      (hg.isIntegrableActivation s (Ioo_subset_Icc_self s.property)) hfg s.property hα

/-- **The Parisi formula with a teacher without uniform lower tails.** Let `a θ z` be integrable and
`h = f - a`. Suppose that `h` and `exp h` are integrable at every single overlap `s ∈ [-1, 1]`, and
that the error of a truncation of `exp h` from above is small, uniformly in `s`. Let `f θ z` be
continuous at `z` and at `-z` for almost all `(θ, z)`. If `M N / N → α > 0`, then the free energy
per spin converges in `L¹`, for all teachers `τ N`, to the largest of three numbers: the supremum
over the overlaps `s ∈ (-1, 1)` of `teacherParisiValue ν f α s`, and the values
`α 𝔼 f θ z z - log 2` and `α 𝔼 f θ z (-z) - log 2` of the configurations `τ` and `-τ`. -/
theorem tendsto_integral_abs_freeEnergy_sub_of_uniform_upper_tails
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ s ∈ Icc (-1 : ℝ) 1,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hu : ∀ δ > 0, ∃ L, ∀ s ∈ Icc (-1 : ℝ) 1, ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
      Real.exp (min (uncurry atOverlap[h, s] z) L)) ∂teacherLaw[ν] ≤ δ)
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) θ.2 ∧
      ContinuousAt (f θ.1 θ.2) (-θ.2))
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
      max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hg := IsTeacherActivation.max_add_of_uniform_upper_tails hf hm ha hh
    (eventually_principal.2 he) fun δ hδ => (hu δ hδ).imp fun _ => eventually_principal.2
  have hle (J : ℝ) (θ : Θ) (z y : ℝ) : f θ z y ≤ max (h θ z y) (-J) + a (θ, z) := by
    rw [← sub_le_iff_le_add, ← hh]
    exact le_max_left _ _
  have hfi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν] :=
    fun s hs => (isIntegrableActivation_atOverlap hf hm ha hh (hi s hs) (he s hs)).integrable
  have hE (N : ℕ) (hN : N ≠ 0) (σ : Fin N → ℤˣ) := (integrable_and_integral_sum_teacherEnergy hf hN
    (M N) (τ N) σ (hfi _ (abs_le.1 (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp)
      (τ N) σ)))).1
  set e₁ := α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 with he₁
  set e₂ := α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 with he₂
  -- the variational values of one truncation are bounded, so those of `f` are bounded
  have hbdd := (hg 0).bddAbove_range_teacherParisiValue_of_le hα.le (fun s hs =>
    isIntegrableActivation_atOverlap hf hm ha hh (hi s (Ioo_subset_Icc_self hs))
      (he s (Ioo_subset_Icc_self hs))) (hle 0)
  refine tendsto_integral_abs_sub_of_forall_exists_le ?_ (fun ε hε => ?_) fun ε hε => ?_
  · filter_upwards [eventually_ne_atTop 0] with N hN
    simp only [isingPatternFreeEnergy_eq_log_sum_exp]
    exact (integrable_log_sum_exp fun σ => (integrable_const _).add (hE N hN σ)).const_mul _
  · filter_upwards [eventually_iSup_teacherParisiValue_sub_le_integral_freeEnergy hf hm ha hh hi he
      hα hM τ hε, eventually_mul_integral_sub_log_two_le hf hfi hM τ (t := 1) (one_pow 2) hε,
      eventually_mul_integral_sub_log_two_le hf hfi hM τ (t := -1) (by norm_num) hε] with N h1 h2 h3
    simp only [one_mul, neg_mul] at h2 h3
    rw [integral_const_mul, sub_le_iff_le_add]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · set L := max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s) (max e₁ e₂) with hL
    have hL1 : e₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hL2 : e₂ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    have hLε : L < L + ε := lt_add_of_pos_right L hε
    obtain ⟨J, hJ⟩ := exists_forall_teacherParisiValue_max_lt (B := L + ε) isCompact_Icc subset_rfl
      hf hm ha hh hi he (fun J => (hg J).mono inf_le_right) hα (fun s _ hs =>
        ((le_ciSup hbdd ⟨s, hs⟩).trans (le_max_left _ _)).trans_lt hLε)
      fun t _ ht => by
        rcases eq_or_eq_neg_of_sq_eq_sq t 1 (by rw [ht, one_pow]) with rfl | rfl
        · exact ⟨hc.mono fun θ h => by simpa using h.1, by simpa using hL1.trans_lt hLε⟩
        · exact ⟨hc.mono fun θ h => by simpa using h.2, by simpa using hL2.trans_lt hLε⟩
    refine ⟨fun N x => (N : ℝ)⁻¹ * isingPatternFreeEnergy
      teacherEnergy[N, fun θ z y => max (h θ z y) (-J) + a (θ, z), τ N] x,
      ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν (fun θ z y => max (h θ z y) (-J) + a (θ, z)) α s,
      ciSup_le fun s => (hJ s (Ioo_subset_Icc_self s.property) s.property).le,
      (hg J).tendsto_integral_abs_freeEnergy_sub_iSup hα hM τ (hc.mono fun θ h => ?_), ?_⟩
    · simp only [hh]
      exact ⟨((h.1.sub continuousAt_const).max continuousAt_const).add continuousAt_const,
        ((h.2.sub continuousAt_const).max continuousAt_const).add continuousAt_const⟩
    · filter_upwards [eventually_ne_atTop 0] with N hN
      exact ⟨((hg J).integrable_freeEnergy hN (τ N) (M N)).const_mul _, .of_forall fun x =>
        mul_le_mul_of_nonneg_left (isingPatternFreeEnergy_mono fun σ i => hle J _ _ _)
          (by positivity)⟩

/-- **The Parisi formula with a teacher for functions with an integrable upper bound.** Let
`f θ z y ≤ a θ z`, where `a` is integrable, and let `f` be integrable at every single overlap
`s ∈ [-1, 1]`; no uniformity in `s` is assumed. An example is `f = - loss` for a nonnegative loss
function. Let `f θ z` be continuous at `z` and at `-z` for almost all `(θ, z)`. If
`M N / N → α > 0`, then the free energy per spin converges in `L¹` to the same limit as in
`tendsto_integral_abs_freeEnergy_sub_of_uniform_upper_tails`, for all teachers `τ N`. -/
theorem tendsto_integral_abs_freeEnergy_sub_of_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hle : ∀ θ z y, f θ z y ≤ a (θ, z))
    (hi : ∀ s ∈ Icc (-1 : ℝ) 1, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν])
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) θ.2 ∧
      ContinuousAt (f θ.1 θ.2) (-θ.2))
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy teacherEnergy[N, f, τ N] x -
      max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
        (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
          (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2))|
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have hm' (s : ℝ) : Measurable (uncurry atOverlap[fun θ z y => f θ z y - a (θ, z), s]) :=
    measurable_uncurry_overlap (f := fun θ z y => f θ z y - a (θ, z)) (by fun_prop) s
  refine tendsto_integral_abs_freeEnergy_sub_of_uniform_upper_tails
    (h := fun θ z y => f θ z y - a (θ, z)) hf hm ha (fun _ _ _ => rfl)
    (fun s hs => (hi s hs).sub (ha.comp_fst _)) (fun s _ => ?_) (fun δ hδ => ⟨0, fun s _ => ?_⟩) hc
      hα hM τ
  · exact .of_bound (hm' s).exp.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (sub_nonpos.2 (hle _ _ _)))
  · refine (integral_eq_zero_of_ae (.of_forall fun z => ?_)).trans_le hδ.le
    exact sub_eq_zero.2 (congrArg Real.exp (min_eq_left (sub_nonpos.2 (hle _ _ _))).symm)

end SpinGlasses
