/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherValueContinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherEndpointValues
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CorrelationHolder
import LeanMachineLearning.ForMathlib.Topology.UniformBoundOnCompact
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableLowerBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherValueSemicontinuity
import Mathlib.Topology.Baire.CompleteMetrizable
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableFormula
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExpTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLocalIntegrability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperBound

/-!
# The upper bound at a closed set of overlaps without uniform lower tails

Let `K ⊆ (-1, 1)` be a closed set of overlaps with the teacher. The free energy per spin of the
configurations with an overlap in `K` is asymptotically at most `log 2` plus the supremum over `K`
of the variational values. This file proves the bound for activation functions `f` with
`h = f - a`, where `a θ z` is integrable, under these conditions on the overlaps near `K`:

* `h` and `exp h` are integrable at each of these overlaps;
* the upper tails of `exp h` are uniformly small. This holds for example if `h` is bounded above, or
  if `exp (q h)` is integrable at every single overlap in `K` for some `q > 1`.

There is no uniform condition on the lower tails of `h`. The proof replaces `h` by `max h (-J)`,
which can only increase the free energy. The variational values of the truncated functions are
continuous in the overlap and decrease to the variational value of `f` as `J → ∞`. Since `K` is
compact, one number `J` is enough for all overlaps in `K`.

## Main results

* `SpinGlasses.teacherParisiValue_le_teacherParisiValue`: the variational value is nondecreasing in
  the activation function.
* `SpinGlasses.continuousAt_teacherParisiValue_of_uniform_upper_tails`,
  `SpinGlasses.continuousAt_teacherParisiValue_of_integrable_exp_mul`: the variational value is a
  continuous function of the overlap.
* `SpinGlasses.IsTeacherActivation.eventually_integral_log_sum_exp_mem_teacher_le`: the upper bound
  for functions that are uniformly approximable near `K`.
* `SpinGlasses.eventually_integral_log_sum_exp_mem_teacher_le_of_uniform_upper_tails`: the upper
  bound under the conditions above.
* `SpinGlasses.tendsto_integral_log_sum_exp_mem_of_uniform_upper_tails`: the limit of the free
  energy for a set of overlaps, for example an interval.
* `SpinGlasses.tendsto_integral_log_sum_exp_mem_of_integrable_exp_mul`: the same limit if
  `exp (q h)` is integrable for some `q > 1` at every single overlap.
* `SpinGlasses.eventually_integrable_sub_and_upper_tails_of_le`: the conditions on `h` for
  activation functions `f ≤ a`.

## References

* No source is known for these statements.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f g h : Θ → ℝ → ℝ → ℝ} {a : Θ × ℝ → ℝ} {α s B η : ℝ} {K : Set ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-- **The variational value is nondecreasing in the activation function.** -/
theorem teacherParisiValue_le_teacherParisiValue
    (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s])
    (hg : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s])
    (hle : ∀ θ z y, f θ z y ≤ g θ z y) (hs : s ∈ Ioo (-1) 1) (hα : 0 ≤ α) :
    teacherParisiValue ν f α s ≤ teacherParisiValue ν g α s := by
  have hs2 : s ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)
  simpa only [add_zero] using teacherParisiValue_le_add_of_forall_le (d := 0) hs
    (fun q hq => hf.abs_integral_monotonePathRecursion_le (hq.max_sub_div hs2))
    (fun q hq => hg.abs_integral_monotonePathRecursion_le (hq.max_sub_div hs2)) fun q hq => by
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (hf.integral_monotonePathRecursion_mono hg
        (ae_of_all _ fun _ _ => hle _ _ _) (hq.max_sub_div hs2)) hα

/-- **The upper bound for a closed set of overlaps,** for activation functions that can be
approximated by bounded functions near `K`. This extends
`eventually_integral_log_sum_exp_mem_teacher_le` from bounded functions to the condition
`IsTeacherActivation` near `K ⊆ (-1, 1)`. -/
theorem IsTeacherActivation.eventually_integral_log_sum_exp_mem_teacher_le
    (hf : IsTeacherActivation ν f (𝓝ˢ K)) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hK : IsClosed K)
    (hK1 : K ⊆ Ioo (-1) 1) {I : ℕ → Set ℝ} [∀ N, DecidablePred (· ∈ I N)]
    (hI : Tendsto I atTop (𝓝ˢ K).smallSets) (hB : ∀ s ∈ K, teacherParisiValue ν f α s ≤ B)
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ τ : Fin N → ℤˣ, (∃ σ : Fin N → ℤˣ, overlap[N, τ, σ] ∈ I N) →
      (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I N},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤ Real.log 2 + B + η := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [nhdsSet_empty, tendsto_smallSets_iff] at hI
    filter_upwards [hI ∅ mem_bot] with N hN τ ⟨σ, hσ⟩
    exact (hN hσ).elim
  obtain ⟨g, φ, C, -, hg, hC, hφ, hr⟩ := hf.exists_replacement (η / (4 * (α + 1))) (by positivity)
  have hδ : (α + 1) * (η / (4 * (α + 1))) = η / 4 := by field_simp
  have hB' : ∀ s ∈ K, teacherParisiValue ν g α s ≤ B + η / 4 := fun s hs => by
    have h1 := hr.self_of_nhdsSet s hs
    have h2 := (abs_teacherParisiValue_sub_le (hf.eventually_isIntegrableActivation.self_of_nhdsSet
      s hs) (.of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _) h1.1 h1.2 (hK1 hs)
        hα.le).trans ((mul_le_mul_of_nonneg_right (lt_add_one α).le (by positivity)).trans_eq hδ)
    linarith [(abs_le.1 h2).2, hB s hs]
  filter_upwards [SpinGlasses.eventually_integral_log_sum_exp_mem_teacher_le (ν := ν) hg hC hα hM hK
    hK1 hI hB' (by positivity : 0 < η / 4), eventually_ne_atTop 0,
      hM.eventually_le_const (lt_add_one α), tendsto_smallSets_iff.1 hI _ hr]
        with N h1 hN hMN hIN τ hτ
  have h3 := (abs_inv_mul_integral_log_sum_exp_mem_teacher_sub_le (ν := ν) hf.measurable hg hC hφ
    (hr.self_of_nhdsSet s₀ hs₀) (hK1 hs₀) (fun _ h => h) hN τ (M N) fun _ h => hIN h).trans
      ((mul_le_mul_of_nonneg_right hMN (by positivity)).trans_eq hδ)
  linarith [h1 τ hτ, (abs_le.1 h3).1]

/-- **One truncation level is enough for a compact set of overlaps.** Let `K ⊆ [-1, 1]` be compact.
Suppose that the variational values of `f = h + a` are less than `B` at the overlaps in `K` other
than `± 1`. If `K` contains `t = 1` or `t = -1`, suppose also that `f θ z` is continuous at `t z`
for almost all `(θ, z)`, and that the value `α 𝔼 f θ z (t z) - log 2` of the configuration `t τ` is
less than `B`. Then for some `J` the variational values of `max h (-J) + a` are less than `B` at the
overlaps in `K` other than `± 1`. -/
theorem exists_forall_teacherParisiValue_max_lt (hK : IsCompact K) (hK1 : K ⊆ Icc (-1) 1)
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ s ∈ K, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ s ∈ K, Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hg : ∀ J : ℝ, IsTeacherActivation ν (fun θ z y => max (h θ z y) (-J) + a (θ, z))
      (𝓝ˢ K ⊓ 𝓟 (Icc (-1) 1)))
    (hα : 0 < α) (hB : ∀ s ∈ K, s ∈ Ioo (-1 : ℝ) 1 → teacherParisiValue ν f α s < B)
    (hend : ∀ t ∈ K, t ^ 2 = 1 →
      (∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (t * θ.2)) ∧
        α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 < B) :
    ∃ J : ℝ, ∀ s ∈ K, s ∈ Ioo (-1 : ℝ) 1 →
      teacherParisiValue ν (fun θ z y => max (h θ z y) (-J) + a (θ, z)) α s < B := by
  have hgn (J : ℝ) (s : ℝ) (hs : s ∈ K) := (hg J).mono (l' := 𝓝[Icc (-1) 1] s)
    (inf_le_inf_right _ (nhds_le_nhdsSet hs))
  have hgi (J : ℝ) (s : ℝ) (hs : s ∈ K) :=
    (hgn J s hs).eventually_isIntegrableActivation.self_of_nhdsWithin (hK1 hs)
  have hhm : Measurable fun x : Θ × ℝ × ℝ => h x.1 x.2.1 x.2.2 := by
    simp only [hh]
    fun_prop
  refine hK.exists_forall_mem_of_eventually_of_monotone (p := fun J s => s ∈ Ioo (-1 : ℝ) 1 →
    teacherParisiValue ν (fun θ z y => max (h θ z y) (-J) + a (θ, z)) α s < B)
    (fun s hs J J' hJ h1 hs1 => (teacherParisiValue_le_teacherParisiValue (hgi J' s hs) (hgi J s hs)
      (fun θ z y => add_le_add_left (max_le_max_left _ (neg_le_neg hJ)) _) hs1 hα.le).trans_lt
        (h1 hs1)) fun s hs => ?_
  -- it is enough to have a bound at the overlaps near `s` that are in `(-1, 1)`
  suffices H : ∃ J₀ : ℝ, ∀ᶠ t in 𝓝[Ioo (-1) 1] s,
      teacherParisiValue ν (fun θ z y => max (h θ z y) (-J₀) + a (θ, z)) α t < B from
    H.imp fun _ h1 => (eventually_nhdsWithin_iff.1 h1).filter_mono nhdsWithin_le_nhds
  have h1 : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[h, s] :=
    .of_integrable_exp (measurable_uncurry_overlap hhm s) (hi s hs) (he s hs)
  have hfi := isIntegrableActivation_atOverlap hf hm ha hh (hi s hs) (he s hs)
  have key (J : ℝ) : IsActivationReplacement (ν.prod (gaussianReal 0 1)) atOverlap[f, s]
      atOverlap[fun θ z y => max (h θ z y) (-J) + a (θ, z), s]
        atOverlap[fun θ z y => max (-J - h θ z y) 0, s] := by
    have h2 : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) fun θ y =>
        max (atOverlap[h, s] θ y) (-J) := by
      simpa using (hgi J s hs).add_const hm.neg ha.neg
    simpa only [hh, Prod.mk.eta, sub_add_cancel, sub_self, abs_zero, add_zero] using
      (isActivationReplacement_max h1 J).add_const h1 h2 ha ha
  have hJ (v : ℝ) (hv : v < B) : ∃ J₀ δ : ℝ, (∫ z, max (-J₀ - uncurry atOverlap[h, s] z) 0
      ∂teacherLaw[ν]) ≤ δ ∧ α * δ < B - v :=
    ((tendsto_integral_max_neg_sub_atTop (hi s hs)).eventually_lt_const
      (div_pos (sub_pos.2 hv) hα)).exists.imp fun _ h => ⟨_, le_rfl, (lt_div_iff₀' hα).1 h⟩
  rcases ((sq_le_one_iff_abs_le_one s).2 (abs_le.2 (hK1 hs))).lt_or_eq with hs1 | hs1
  · have hs1 : s ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one s).1 hs1)
    obtain ⟨J₀, δ, hJ₀, hδ⟩ := hJ _ (hB s hs hs1)
    have h2 := (abs_le.1 (abs_teacherParisiValue_sub_le
      (g := fun θ z y => max (h θ z y) (-J₀) + a (θ, z)) (φ := fun θ z y => max (-J₀ - h θ z y) 0)
      hfi (hgi J₀ s hs) (key J₀) hJ₀ hs1 hα.le)).2
    have h3 := (hgn J₀ s hs).mono (nhdsWithin_eq_nhds.2 (Icc_mem_nhds hs1.1 hs1.2)).ge
    exact ⟨J₀, ((h3.continuousAt_teacherParisiValue hα hs1).eventually_lt_const
      (by linarith)).filter_mono nhdsWithin_le_nhds⟩
  · obtain ⟨hc, hv⟩ := hend s hs hs1
    obtain ⟨J₀, δ, hJ₀, hδ⟩ := hJ _ hv
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (abs_integral_mul_field_sub_le
      (g := fun θ z y => max (h θ z y) (-J₀) + a (θ, z)) (φ := fun θ z y => max (-J₀ - h θ z y) 0)
      hs1 hfi (hgi J₀ s hs) (key J₀) hJ₀)).2 hα.le
    refine ⟨J₀, ((hgn J₀ s hs).tendsto_teacherParisiValue_of_sq_eq_one hα hs1 (hc.mono fun θ hθ =>
      ?_)).eventually_lt_const (by linarith)⟩
    simp only [hh]
    exact ((hθ.sub continuousAt_const).max continuousAt_const).add continuousAt_const

/-- **The variational value is continuous without uniform lower tails.** Let `a θ z` be integrable
and `h = f - a`. Suppose that for all overlaps `t` near `s ∈ (-1, 1)` the functions `h` and `exp h`
are integrable at `t`, and that the error of a truncation of `exp h` from above is small, uniformly
in `t`. Then `t ↦ teacherParisiValue ν f α t` is continuous at `s`, for `α > 0`. Here `f` need not
satisfy the conditions of `IsTeacherActivation` near `s`. -/
theorem continuousAt_teacherParisiValue_of_uniform_upper_tails
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hs : s ∈ Ioo (-1) 1) (hi : ∀ᶠ t in 𝓝 s, Integrable (uncurry atOverlap[h, t]) teacherLaw[ν])
    (he : ∀ᶠ t in 𝓝 s,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, t] z)) teacherLaw[ν])
    (hu : ∀ δ > 0, ∃ L, ∀ᶠ t in 𝓝 s, ∫ z, (Real.exp (uncurry atOverlap[h, t] z) -
      Real.exp (min (uncurry atOverlap[h, t] z) L)) ∂teacherLaw[ν] ≤ δ) (hα : 0 < α) :
    ContinuousAt (teacherParisiValue ν f α) s := by
  have hfi : ∀ᶠ t in 𝓝 s, IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, t] :=
    (hi.and he).mono fun t ht => isIntegrableActivation_atOverlap hf hm ha hh ht.1 ht.2
  have hg := IsTeacherActivation.max_add_of_uniform_upper_tails hf hm ha hh he hu
  have hs2 : s ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [hfi, eventually_nhdsWithin_iff.1 (lowerSemicontinuousWithinAt_iff.1
      (lowerSemicontinuousWithinAt_teacherParisiValue hf hfi.self_of_nhds hs hα.le) c hc)]
        with t h1 h2 using h2 h1
  · obtain ⟨J, hJ⟩ := exists_forall_teacherParisiValue_max_lt (K := {s}) isCompact_singleton
      (singleton_subset_iff.2 (Ioo_subset_Icc_self hs)) hf hm ha hh (by simpa using hi.self_of_nhds)
        (by simpa using he.self_of_nhds)
          (fun J => (hg J).mono (by simpa only [nhdsSet_singleton] using inf_le_left)) hα
            (fun t ht _ => ht ▸ hc) fun t ht h1 => absurd h1 (ht ▸ hs2.ne)
    filter_upwards [hfi, (hg J).eventually_isIntegrableActivation, isOpen_Ioo.mem_nhds hs,
      ((hg J).continuousAt_teacherParisiValue hα hs).eventually_lt_const (hJ s rfl hs)]
        with t h1 h2 h3 h4
    refine (teacherParisiValue_le_teacherParisiValue h1 h2 (fun θ z y => ?_) h3 hα.le).trans_lt h4
    rw [← sub_le_iff_le_add, ← hh]
    exact le_max_left _ _

/-- **The upper bound for a closed set of overlaps without uniform lower tails.** Let
`K ⊆ (-1, 1)` be closed. Let `a θ z` be integrable and `h = f - a`. Suppose that for all overlaps
`s` near `K` the functions `h` and `exp h` are integrable at `s`, and that the error of a truncation
of `exp h` from above is small, uniformly in `s`. Let the variational values
`teacherParisiValue ν f α s` be at most `B` for all `s ∈ K`, and let the sets `I N` be eventually in
every neighbourhood of `K`. If `M N / N → α > 0`, then for every `η > 0`, eventually the mean free
energy per spin of the configurations with an overlap in `I N` is at most `log 2 + B + η`, if there
is such a configuration. This holds for all teachers. -/
theorem eventually_integral_log_sum_exp_mem_teacher_le_of_uniform_upper_tails
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hK : IsClosed K) (hK1 : K ⊆ Ioo (-1) 1)
    (hi : ∀ᶠ s in 𝓝ˢ K, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ᶠ s in 𝓝ˢ K,
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hu : ∀ δ > 0, ∃ L, ∀ᶠ s in 𝓝ˢ K, ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
      Real.exp (min (uncurry atOverlap[h, s] z) L)) ∂teacherLaw[ν] ≤ δ)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {I : ℕ → Set ℝ} [∀ N, DecidablePred (· ∈ I N)] (hI : Tendsto I atTop (𝓝ˢ K).smallSets)
    (hB : ∀ s ∈ K, teacherParisiValue ν f α s ≤ B) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ τ : Fin N → ℤˣ, (∃ σ : Fin N → ℤˣ, overlap[N, τ, σ] ∈ I N) →
      (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I N},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤ Real.log 2 + B + η := by
  have hg := IsTeacherActivation.max_add_of_uniform_upper_tails hf hm ha hh he hu
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset hK (hK1.trans Ioo_subset_Icc_self)
  obtain ⟨J, hJ⟩ := exists_forall_teacherParisiValue_max_lt hKc (hK1.trans Ioo_subset_Icc_self) hf
    hm ha hh hi.self_of_nhdsSet he.self_of_nhdsSet (fun J => (hg J).mono inf_le_left) hα
      (B := B + η / 2) (fun s hs _ => (hB s hs).trans_lt (by linarith))
        fun s hs h1 => absurd h1 ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 (hK1 hs))).ne
  have hfi : ∀ᶠ s in 𝓝ˢ K, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν] :=
    hi.mono fun s hs => (hs.add (ha.comp_fst _)).congr (.of_forall fun z => by simp [uncurry, hh])
  have hle (θ : Θ) (z y : ℝ) : f θ z y ≤ max (h θ z y) (-J) + a (θ, z) := by
    rw [← sub_le_iff_le_add, ← hh]
    exact le_max_left _ _
  filter_upwards [(hg J).eventually_integral_log_sum_exp_mem_teacher_le hα hM hK hK1 hI
    (fun s hs => (hJ s hs (hK1 hs)).le) (half_pos hη), eventually_ne_atTop 0,
      tendsto_smallSets_iff.1 hI _ (hfi.and (hg J).eventually_isIntegrableActivation)]
        with N h1 hN hIN τ hτ
  have : Nonempty {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I N} := nonempty_subtype.2 hτ
  have h2 := integral_mono
    (integrable_log_sum_exp fun σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I N} =>
      (integrable_and_integral_sum_teacherEnergy hf hN (M N) τ σ.val (hIN σ.property).1).1)
    (integrable_log_sum_exp fun σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I N} =>
      (integrable_and_integral_sum_teacherEnergy (f := fun θ z y => max (h θ z y) (-J) + a (θ, z))
        (hg J).measurable hN (M N) τ σ.val (hIN σ.property).2.integrable).1) fun x =>
    Finset.log_sum_exp_mono fun σ _ => Finset.sum_le_sum fun i _ => hle _ _ _
  linarith [h1 τ hτ, mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (N.cast_nonneg (α := ℝ)))]

/-! ### The limit for a set of overlaps -/

/-- **Good overlaps with almost the same value.** Let `s ∈ (-1, 1)` be in the closure of the
interior of `I ⊆ (-1, 1)`, and let `h = f - a` and `exp h` be integrable at every overlap in
`closure I`. Then every number less than `teacherParisiValue ν f α s` is less than the value at some
overlap `t` in the interior of `I` near which `f` satisfies the conditions of `IsTeacherActivation`.
-/
private theorem exists_mem_interior_isTeacherActivation_lt {I : Set ℝ} (hI : I ⊆ Ioo (-1) 1)
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hi : ∀ s ∈ closure I, Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ s ∈ closure I, Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hα : 0 ≤ α) (hs : s ∈ closure (interior I)) (hs1 : s ∈ Ioo (-1) 1) {c : ℝ}
    (hc : c < teacherParisiValue ν f α s) :
    ∃ t ∈ interior I, IsTeacherActivation ν f (𝓝 t) ∧ c < teacherParisiValue ν f α t := by
  have hA (t : ℝ) (ht : t ∈ closure I) :=
    isIntegrableActivation_atOverlap hf hm ha hh (hi t ht) (he t ht)
  have hlsc {t : ℝ} (ht : t ∈ closure I) (ht1 : t ∈ Ioo (-1) 1)
      (h : c < teacherParisiValue ν f α t) :
      ∀ᶠ r in 𝓝[interior I] t, c < teacherParisiValue ν f α r :=
    nhdsWithin_mono t (fun r hr => hA r (subset_closure (interior_subset hr)))
      (lowerSemicontinuousWithinAt_iff.1
        (lowerSemicontinuousWithinAt_teacherParisiValue hf (hA t ht) ht1 hα) c h)
  have := mem_closure_iff_nhdsWithin_neBot.1 hs
  obtain ⟨t, h1, ht⟩ := ((hlsc (closure_mono interior_subset hs) hs1 hc).and
    self_mem_nhdsWithin).exists
  have : BaireSpace (interior I) := isOpen_interior.baireSpace
  have h2 : ∀ᶠ r : interior I in 𝓝 ⟨t, ht⟩, c < teacherParisiValue ν f α r := by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact (hlsc (subset_closure (interior_subset ht)) (hI (interior_subset ht)) h1).comap _
  have h3 := dense_of_mem_residual (eventually_residual_isTeacherActivation_nhds hf hm ha hh
    isOpen_interior (interior_subset.trans hI) (fun s hs => hi s (subset_closure
      (interior_subset hs))) fun s hs => he s (subset_closure (interior_subset hs)))
  obtain ⟨r, h3, h4⟩ := (h2.and_frequently (mem_closure_iff_frequently.1 (h3 ⟨t, ht⟩))).exists
  exact ⟨r, r.property, h4, h3⟩

/-- **The limit of the free energy for a set of overlaps without uniform lower tails.** Let `I` be a
nonempty set with `closure I ⊆ (-1, 1)` in which every point is a limit of interior points, for
example an interval `[b, c]` with `-1 < b < c < 1`. Let `a θ z` be integrable and `h = f - a`.
Suppose that for all overlaps `s` near `closure I` the functions `h` and `exp h` are integrable at
`s`, and that the error of a truncation of `exp h` from above is small, uniformly in `s`. If
`M N / N → α > 0`, then the mean free energy per spin of the configurations with an overlap in `I`
converges to `log 2` plus the supremum of `teacherParisiValue ν f α s` over `s ∈ I`, for all
teachers `τ N`. -/
theorem tendsto_integral_log_sum_exp_mem_of_uniform_upper_tails {I : Set ℝ} [DecidablePred (· ∈ I)]
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hI : closure I ⊆ Ioo (-1) 1) (hI' : I ⊆ closure (interior I)) (hne : I.Nonempty)
    (hi : ∀ᶠ s in 𝓝ˢ (closure I), Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (he : ∀ᶠ s in 𝓝ˢ (closure I),
      Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hu : ∀ δ > 0, ∃ L, ∀ᶠ s in 𝓝ˢ (closure I), ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
      Real.exp (min (uncurry atOverlap[h, s] z) L)) ∂teacherLaw[ν] ≤ δ)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log (
      ∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ N, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
            (𝓝 (Real.log 2 + ⨆ s : I, teacherParisiValue ν f α s)) := by
  have hi0 := hi.self_of_nhdsSet
  have he0 := he.self_of_nhdsSet
  have key {s : ℝ} (hs : s ∈ closure I) {c : ℝ} (hc : c < teacherParisiValue ν f α s) :=
    exists_mem_interior_isTeacherActivation_lt (subset_closure.trans hI) hf hm ha hh hi0 he0 hα.le
      (closure_minimal hI' isClosed_closure hs) (hI hs) hc
  have hcont : ContinuousOn (teacherParisiValue ν f α) (closure I) := fun s hs =>
    (continuousAt_teacherParisiValue_of_uniform_upper_tails hf hm ha hh (hI hs)
      (hi.filter_mono (nhds_le_nhdsSet hs)) (he.filter_mono (nhds_le_nhdsSet hs))
        (fun δ hδ => (hu δ hδ).imp fun _ h => h.filter_mono (nhds_le_nhdsSet hs))
          hα).continuousWithinAt
  have hbdd := (isCompact_Icc.of_isClosed_subset isClosed_closure
    (hI.trans Ioo_subset_Icc_self)).bddAbove_image hcont
  have hbdd' : BddAbove (range fun s : I => teacherParisiValue ν f α s) :=
    hbdd.mono (range_subset_iff.2 fun s => mem_image_of_mem _ (subset_closure s.property))
  have hB : ∀ s ∈ closure I, teacherParisiValue ν f α s ≤ ⨆ s : I, teacherParisiValue ν f α s :=
    fun s hs => ((hcont s hs).mono subset_closure).closure_le hs continuousWithinAt_const
      fun t ht => le_ciSup hbdd' ⟨t, ht⟩
  have : Nonempty I := hne.to_subtype
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup (sub_lt_iff_lt_add'.2 hc)
    obtain ⟨t, htI, hft, ht⟩ := key (subset_closure s.property) hs
    have hlim := hft.tendsto_integral_log_sum_exp_overlap_mem_Icc hα hM
      (hI (subset_closure (interior_subset htI))) (a := fun _ => t) (b := fun N => t + 2 / N)
      tendsto_const_nhds
      (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add t)
      (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl) τ
    filter_upwards [hlim.eventually_const_lt (sub_lt_iff_lt_add'.1 ht), eventually_ne_atTop 0,
      eventually_overlapSlice_nonempty_of_mem_nhds (hI (subset_closure (interior_subset htI)))
        (mem_interior_iff_mem_nhds.1 htI)] with N hN hN0 ⟨hN1, hN2⟩
    have := hN2 (τ N)
    refine hN.trans_le (mul_le_mul_of_nonneg_left (integral_log_sum_exp_mem_mono (fun σ hσ =>
      (integrable_and_integral_sum_teacherEnergy hf hN0 (M N) (τ N) σ ?_).1) hN1)
        (inv_nonneg.2 N.cast_nonneg))
    exact (isIntegrableActivation_atOverlap hf hm ha hh (hi0 _ (subset_closure hσ))
      (he0 _ (subset_closure hσ))).integrable
  · obtain ⟨s, hs⟩ := closure_nonempty_iff.1 (hne.mono hI')
    filter_upwards [eventually_integral_log_sum_exp_mem_teacher_le_of_uniform_upper_tails hf hm ha
      hh isClosed_closure hI hi he hu hα hM (I := fun _ => I) (tendsto_smallSets_iff.2 fun U hU =>
        .of_forall fun _ => subset_closure.trans (subset_of_mem_nhdsSet hU)) hB
          (half_pos (sub_pos.2 hc)), eventually_overlapSlice_nonempty_of_mem_nhds
            (hI (subset_closure (interior_subset hs))) (mem_interior_iff_mem_nhds.1 hs)]
              with N hN ⟨hN1, hN2⟩
    obtain ⟨σ⟩ := hN2 (τ N)
    linarith [hN (τ N) ⟨σ.val, hN1 σ.property⟩]

/-! ### Exponential moments at every single overlap -/

omit [IsProbabilityMeasure ν] in
/-- **Exponential moments at every single overlap are enough for uniform upper tails.** Let
`K ⊆ (-1, 1)` be compact. Suppose that for every `s ∈ K` the function `exp (q h)` is integrable at
the overlap `s` for some `q > 1`, which may depend on `s`. Then `exp h` is integrable at all
overlaps near `K`, and the errors of the truncations of `exp h` from above are small, uniformly near
`K`. -/
theorem eventually_nhdsSet_integrable_exp_and_uniform_upper_tails [IsFiniteMeasure ν]
    (hhm : Measurable fun x : Θ × ℝ × ℝ => h x.1 x.2.1 x.2.2) (hK : IsCompact K)
    (hK1 : K ⊆ Ioo (-1) 1) (hq : ∀ s ∈ K, ∃ q > 1,
      Integrable (fun z => Real.exp (q * uncurry atOverlap[h, s] z)) teacherLaw[ν]) :
    (∀ᶠ s in 𝓝ˢ K, Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z)) teacherLaw[ν]) ∧
    ∀ δ > 0, ∃ L, ∀ᶠ s in 𝓝ˢ K, ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
      Real.exp (min (uncurry atOverlap[h, s] z) L)) ∂teacherLaw[ν] ≤ δ := by
  have key (s : ℝ) (hs : s ∈ K) := (hq s hs).elim fun q hq =>
    eventually_integrable_exp_and_exists_integral_exp_sub_exp_min_le (ν := ν)
      (h := fun x => h x.1.1 x.1.2 x.2) (by fun_prop) hq.1 (hK1 hs) hq.2
  have he : ∀ᶠ s in 𝓝ˢ K, Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z))
      teacherLaw[ν] := eventually_nhdsSet_iff_forall.2 fun s hs => (key s hs).1
  refine ⟨he, fun δ hδ => ?_⟩
  have hmono {s : ℝ} (h1 : Integrable (fun z => Real.exp (uncurry atOverlap[h, s] z))
      teacherLaw[ν]) {L L' : ℝ} (hL : L ≤ L') :
      ∫ z, (Real.exp (uncurry atOverlap[h, s] z) - Real.exp (min (uncurry atOverlap[h, s] z) L'))
        ∂teacherLaw[ν] ≤ ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
          Real.exp (min (uncurry atOverlap[h, s] z) L)) ∂teacherLaw[ν] := by
    have hm := (measurable_uncurry_overlap hhm s).aemeasurable (μ := teacherLaw[ν])
    exact integral_mono (h1.sub (integrable_exp_min hm h1 _)) (h1.sub (integrable_exp_min hm h1 _))
      fun z => sub_le_sub_left (Real.exp_le_exp.2 (min_le_min_left _ hL)) _
  obtain ⟨L, hL⟩ : ∃ L, ∀ᶠ s in 𝓝ˢ K, ∀ L' ≥ L, ∫ z, (Real.exp (uncurry atOverlap[h, s] z) -
      Real.exp (min (uncurry atOverlap[h, s] z) L')) ∂teacherLaw[ν] ≤ δ := by
    refine hK.induction_on (p := fun S => ∃ L, ∀ᶠ s in 𝓝ˢ S, ∀ L' ≥ L, ∫ z,
      (Real.exp (uncurry atOverlap[h, s] z) - Real.exp (min (uncurry atOverlap[h, s] z) L'))
        ∂teacherLaw[ν] ≤ δ) ⟨0, by simp⟩
      (fun S T hST ⟨L, hL⟩ => ⟨L, hL.filter_mono (nhdsSet_mono hST)⟩)
      (fun S T ⟨L₁, h1⟩ ⟨L₂, h2⟩ => ⟨max L₁ L₂, ?_⟩) fun s hs => ?_
    · rw [nhdsSet_union, eventually_sup]
      exact ⟨h1.mono fun s hs L' hL => hs L' ((le_max_left _ _).trans hL),
        h2.mono fun s hs L' hL => hs L' ((le_max_right _ _).trans hL)⟩
    · obtain ⟨L, hL⟩ := (key s hs).2 δ hδ
      obtain ⟨U, hU, hUo, hsU⟩ := eventually_nhds_iff.1 ((key s hs).1.and hL)
      refine ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hsU), L, ?_⟩
      rw [hUo.nhdsSet_eq, eventually_principal]
      exact fun t ht L' hL' => (hmono (hU t ht).1 hL').trans (hU t ht).2
  exact ⟨L, hL.mono fun s hs => hs L le_rfl⟩

/-- **The limit of the free energy for a set of overlaps, with conditions at every single overlap.**
Let `I` be a nonempty set with `closure I ⊆ (-1, 1)` in which every point is a limit of interior
points. Let `a θ z` be integrable and `h = f - a`. Suppose that `h` is integrable at the overlaps
near `closure I`, and that for every `s ∈ closure I` the function `exp (q h)` is integrable at `s`
for some `q > 1`, which may depend on `s`. If `M N / N → α > 0`, then the mean free energy per spin
of the configurations with an overlap in `I` converges to `log 2` plus the supremum of
`teacherParisiValue ν f α s` over `s ∈ I`, for all teachers `τ N`. -/
theorem tendsto_integral_log_sum_exp_mem_of_integrable_exp_mul {I : Set ℝ}
    [DecidablePred (· ∈ I)]
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hI : closure I ⊆ Ioo (-1) 1) (hI' : I ⊆ closure (interior I)) (hne : I.Nonempty)
    (hi : ∀ᶠ s in 𝓝ˢ (closure I), Integrable (uncurry atOverlap[h, s]) teacherLaw[ν])
    (hq : ∀ s ∈ closure I, ∃ q > 1,
      Integrable (fun z => Real.exp (q * uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log (
      ∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ N, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
            (𝓝 (Real.log 2 + ⨆ s : I, teacherParisiValue ν f α s)) := by
  have hhm : Measurable fun x : Θ × ℝ × ℝ => h x.1 x.2.1 x.2.2 := by
    simp only [hh]
    fun_prop
  obtain ⟨he, hu⟩ := eventually_nhdsSet_integrable_exp_and_uniform_upper_tails (ν := ν) hhm
    (isCompact_Icc.of_isClosed_subset isClosed_closure (hI.trans Ioo_subset_Icc_self)) hI hq
  exact tendsto_integral_log_sum_exp_mem_of_uniform_upper_tails hf hm ha hh hI hI' hne hi he hu hα
    hM τ

/-- **The variational value is continuous at every overlap with a slightly larger exponential
moment.** Let `a θ z` be integrable and `h = f - a`. Suppose that `h` is integrable at the overlaps
near `s ∈ (-1, 1)`, and that `exp (q h)` is integrable at the overlap `s` for some `q > 1`. Then
`t ↦ teacherParisiValue ν f α t` is continuous at `s`, for `α > 0`. -/
theorem continuousAt_teacherParisiValue_of_integrable_exp_mul
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hm : Measurable a)
    (ha : Integrable a (ν.prod (gaussianReal 0 1))) (hh : ∀ θ z y, h θ z y = f θ z y - a (θ, z))
    (hs : s ∈ Ioo (-1) 1) (hi : ∀ᶠ t in 𝓝 s, Integrable (uncurry atOverlap[h, t]) teacherLaw[ν])
    {q : ℝ} (hq1 : 1 < q)
    (hq : Integrable (fun z => Real.exp (q * uncurry atOverlap[h, s] z)) teacherLaw[ν])
    (hα : 0 < α) : ContinuousAt (teacherParisiValue ν f α) s := by
  have hhm : Measurable fun x : Θ × ℝ × ℝ => h x.1 x.2.1 x.2.2 := by
    simp only [hh]
    fun_prop
  obtain ⟨he, hu⟩ := eventually_nhdsSet_integrable_exp_and_uniform_upper_tails (ν := ν) (K := {s})
    hhm isCompact_singleton (singleton_subset_iff.2 hs)
      fun t ht => ⟨q, hq1, by rwa [mem_singleton_iff.1 ht]⟩
  rw [nhdsSet_singleton] at he
  simp only [nhdsSet_singleton] at hu
  exact continuousAt_teacherParisiValue_of_uniform_upper_tails hf hm ha hh hs hi he hu hα

/-- **The variational value of a bounded activation is continuous** on `(-1, 1)`, for `α > 0`. -/
theorem continuousAt_teacherParisiValue_of_abs_le {C : ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hs : s ∈ Ioo (-1) 1) (hα : 0 < α) : ContinuousAt (teacherParisiValue ν f α) s := by
  have hm (t : ℝ) : Measurable (uncurry atOverlap[f, t]) := measurable_uncurry_overlap hf t
  refine continuousAt_teacherParisiValue_of_integrable_exp_mul (q := 2) (a := fun _ => 0) hf
    measurable_const (integrable_zero _ _ _) (fun _ _ _ => (sub_zero _).symm) hs
    (.of_forall fun t => .of_bound (hm t).aestronglyMeasurable C (.of_forall fun x => hC _ _ _))
    one_lt_two (.of_bound ((hm s).const_mul 2).exp.aestronglyMeasurable (Real.exp (2 * C))
      (.of_forall fun x => ?_)) hα
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (le_of_abs_le (hC _ _ _)) zero_le_two

/-! ### Activation functions with an integrable upper bound -/

/-- **The conditions of the limit theorems for `f ≤ a`.** Let `f θ z y ≤ a θ z` for an integrable
function `a`, and let `f` be integrable at the overlaps in a set of the filter `l`. Then `f - a` and
its exponential are integrable at these overlaps, and the errors of the truncations of `exp (f - a)`
from above are small, uniformly in the overlap. In fact they are zero at the level `0`. -/
theorem eventually_integrable_sub_and_upper_tails_of_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hm : Measurable a) (ha : Integrable a (ν.prod (gaussianReal 0 1)))
    (hle : ∀ θ z y, f θ z y ≤ a (θ, z)) {l : Filter ℝ}
    (hi : ∀ᶠ s in l, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) :
    (∀ᶠ s in l, Integrable (uncurry atOverlap[fun θ z y => f θ z y - a (θ, z), s])
      teacherLaw[ν]) ∧
    (∀ᶠ s in l, Integrable (fun x => Real.exp (uncurry
      atOverlap[fun θ z y => f θ z y - a (θ, z), s] x)) teacherLaw[ν]) ∧
    ∀ δ > 0, ∃ L, ∀ᶠ s in l, ∫ x, (Real.exp (uncurry
      atOverlap[fun θ z y => f θ z y - a (θ, z), s] x) - Real.exp (min (uncurry
        atOverlap[fun θ z y => f θ z y - a (θ, z), s] x) L)) ∂teacherLaw[ν] ≤ δ := by
  have hn (s : ℝ) (x : (Θ × ℝ) × ℝ) :
      uncurry atOverlap[fun θ z y => f θ z y - a (θ, z), s] x ≤ 0 := sub_nonpos.2 (hle _ _ _)
  refine ⟨hi.mono fun s hs => hs.sub (ha.comp_fst _), .of_forall fun s => ?_, fun δ hδ =>
    ⟨0, .of_forall fun s => ?_⟩⟩
  · refine .of_bound (measurable_uncurry_overlap (f := fun θ z y => f θ z y - a (θ, z))
      (by fun_prop) s).exp.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.2 (hn s x)
  · simp only [min_eq_left (hn s _), sub_self, integral_zero]
    exact hδ.le

end SpinGlasses
