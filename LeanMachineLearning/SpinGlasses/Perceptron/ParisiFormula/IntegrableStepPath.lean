/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralExpTruncation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder

/-!
# The value of a step path for integrable functions

Let `f` be measurable, and let `f(√T G)` and `exp f(√T G)` be integrable for a standard Gaussian
`G`. The value of the recursion for the truncated function `min (max f (-J)) K` converges to the
value for `f` if first `K → ∞` and then `J → ∞`, uniformly over all step paths. So the results for
functions of linear growth hold for `f` as well: the value is uniformly continuous in `L¹`, and it
decreases in the order of the tail integrals.

## Main results

* `SpinGlasses.stepPathRecursion_max_sub_mem_Icc`: the lower truncation increases the value by at
  most `𝔼 (-J - f(√T G))⁺`.
* `SpinGlasses.eventually_forall_abs_stepPathRecursion_truncation_sub_le`: the uniform limit.
* `SpinGlasses.exists_pos_forall_abs_stepPathRecursion_sub_lt_of_integrable`: uniform continuity.
* `SpinGlasses.stepPathRecursion_le_of_forall_integral_le_of_integrable`: the tail order.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.3, Eq. (8.6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {T J K ε : ℝ} {k k' : ℕ} {ζ ζ' q q' : ℕ → ℝ}

/-- **The error of a lower truncation,** uniformly in the path: the truncation `max f (-J)`
increases the value by at most `𝔼 (-J - f(√T G))⁺`. -/
theorem stepPathRecursion_max_sub_mem_Icc (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1)) (J : ℝ)
    (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    stepPathRecursion (fun y => max (f y) (-J)) T k ζ q - stepPathRecursion f T k ζ q ∈
      Icc 0 (∫ y, max (-J - f (√T * y)) 0 ∂gaussianReal 0 1) := by
  obtain ⟨hui, hue⟩ := integrable_max_and_integrable_exp_max hfi hfe (-J)
  have hum : Measurable fun y => max (f y) (-J) := hf.max measurable_const
  refine ⟨sub_nonneg.2 (stepPathRecursion_le_stepPathRecursion_of_integrable hf hum
    (fun _ => le_max_left _ _) hfi hui hue h hT), ?_⟩
  have := parisiRecursion_sub_le_of_integrable hum hf (R := fun y => max (-J - f y) 0) (J := J)
    ((measurable_const.sub hf).max measurable_const) (fun _ => le_max_right _ _)
    (fun _ => le_max_right _ _) (fun y => by
      rw [neg_add_rev, ← sub_eq_add_neg]
      exact max_neg_sub_self_le_exp_mul (f y) J)
    (r := k + 1) (ζ := ζ) (x := 0) (t := 0)
    (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) h.weight_mem_Icc
    h.strictMonoOn_weight_Iio.monotoneOn ⟨le_rfl, zero_le_one⟩ fun p hp => (h.weight_mem_Icc p hp).1
  simp only [sqrt_sum_sq_sqrt_increment h hT, zero_add, zero_mul, neg_zero, sub_zero,
    Real.exp_zero, one_mul] at this
  exact this hui hue hfi hfe (((integrable_const _).sub hfi).sup (integrable_const 0))

/-- **The two truncations converge uniformly over the step paths** (OpenAI, (8.6)): if first
`K → ∞` and then `J → ∞`, then the values for `min (max f (-J)) K` converge to the values for `f`,
uniformly over all step paths with values at most `T`. -/
theorem eventually_forall_abs_stepPathRecursion_truncation_sub_le (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1)) (hε : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, ∀ᶠ K : ℝ in atTop, ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ T →
      |stepPathRecursion (fun y => min (max (f y) (-J)) K) T k ζ q -
        stepPathRecursion f T k ζ q| ≤ ε := by
  filter_upwards [(tendsto_integral_max_neg_sub_atTop hfi).eventually_le_const (half_pos hε),
    eventually_ge_atTop 0] with J hJ hJ0
  obtain ⟨hui, hue⟩ := integrable_max_and_integrable_exp_max hfi hfe (-J)
  have hum : Measurable fun y => max (f y) (-J) := hf.max measurable_const
  filter_upwards [((tendsto_integral_exp_sub_exp_min_atTop hui.aemeasurable hue).const_mul
    (Real.exp J)).eventually_le_const (by simpa using half_pos hε), eventually_ge_atTop 0]
    with K hK hK0 k ζ q h hT
  have h1 := stepPathRecursion_max_sub_mem_Icc hf hfi hfe J h hT
  have hgJ (y : ℝ) : -J ≤ min (max (f y) (-J)) K :=
    le_min (le_max_right _ _) ((neg_nonpos.2 hJ0).trans hK0)
  have hgi : Integrable (fun y => min (max (f (√T * y)) (-J)) K) (gaussianReal 0 1) :=
    hui.inf (integrable_const K)
  have h2 := stepPathRecursion_sub_le_of_integrable hum (hum.min measurable_const) hgJ
    (fun _ => min_le_left _ _) hui hue h hT
  have h3 := stepPathRecursion_le_stepPathRecursion_of_integrable (hum.min measurable_const) hum
    (fun _ => min_le_left _ K) hgi hui hue h hT
  exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- For every `ε > 0` there is a bounded measurable function such that its values differ from the
values for `f` by at most `ε`, for all step paths. -/
theorem exists_bounded_forall_abs_stepPathRecursion_sub_le (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1)) (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (C : ℝ), Measurable g ∧ (∀ x, |g x| ≤ C) ∧
      ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ T →
        |stepPathRecursion g T k ζ q - stepPathRecursion f T k ζ q| ≤ ε := by
  obtain ⟨J, hJ⟩ := (eventually_forall_abs_stepPathRecursion_truncation_sub_le hf hfi hfe hε).exists
  obtain ⟨K, hK⟩ := hJ.exists
  refine ⟨_, max |J| |K|, (hf.max measurable_const).min measurable_const, fun x => ?_, hK⟩
  exact abs_le.2 ⟨le_min ((neg_le_neg ((le_abs_self J).trans (le_max_left _ _))).trans
    (le_max_right _ _)) ((neg_le_neg (le_max_right _ _)).trans (neg_abs_le K)),
    (min_le_right _ _).trans ((le_abs_self K).trans (le_max_right _ _))⟩

/-- **The value of the recursion is uniformly continuous in `L¹`** if `f(√T G)` and `exp f(√T G)`
are integrable. The modulus of continuity does not depend on the step paths or their partitions. -/
theorem exists_pos_forall_abs_stepPathRecursion_sub_lt_of_integrable (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {k k' : ℕ} {ζ ζ' q q' : ℕ → ℝ}, IsStepPath k ζ q → IsStepPath k' ζ' q' →
      q k ≤ T → q' k' ≤ T → ∫ u in (0 : ℝ)..1, |stepPath k' ζ' q' u - stepPath k ζ q u| < δ →
        |stepPathRecursion f T k' ζ' q' - stepPathRecursion f T k ζ q| < ε := by
  obtain ⟨g, C, hg, hgC, hgf⟩ :=
    exists_bounded_forall_abs_stepPathRecursion_sub_le hf hfi hfe (ε := ε / 4) (by positivity)
  obtain ⟨δ, hδ, hgδ⟩ := exists_pos_forall_abs_stepPathRecursion_sub_lt hg
    (isBigO_one_add_abs_of_forall_abs_le hgC) T (half_pos hε)
  refine ⟨δ, hδ, fun {k k' ζ ζ' q q'} h h' hT hT' hlt => ?_⟩
  have h1 := abs_le.1 (hgf k ζ q h hT)
  have h2 := abs_le.1 (hgf k' ζ' q' h' hT')
  have h3 := abs_lt.1 (hgδ h h' hT hT' hlt)
  exact abs_lt.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩

/-- **The tail order** (Eq. (3.9)) if `f(√T G)` and `exp f(√T G)` are integrable: if `∫ q ≤ ∫ q'`
over `[s, 1]` for every `s ∈ [0, 1]`, then `V(q') ≤ V(q)`. -/
theorem stepPathRecursion_le_of_forall_integral_le_of_integrable (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsStepPath k ζ q) (h' : IsStepPath k' ζ' q') (hT : q k ≤ T) (hT' : q' k' ≤ T)
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, stepPath k ζ q u ≤ ∫ u in s..1, stepPath k' ζ' q' u) :
    stepPathRecursion f T k' ζ' q' ≤ stepPathRecursion f T k ζ q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, C, hg, hgC, hgf⟩ :=
    exists_bounded_forall_abs_stepPathRecursion_sub_le hf hfi hfe (half_pos hε)
  have h1 := stepPathRecursion_le_of_forall_integral_le hg
    (isBigO_one_add_abs_of_forall_abs_le hgC) h h' hT hT' hle
  linarith [(abs_le.1 (hgf k ζ q h hT)).2, (abs_le.1 (hgf k' ζ' q' h' hT')).1]

end SpinGlasses
