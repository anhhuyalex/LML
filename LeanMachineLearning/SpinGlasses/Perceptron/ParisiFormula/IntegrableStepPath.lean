/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExpTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.IntegrableRecursion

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
* `SpinGlasses.abs_stepPathRecursion_truncation_sub_le`: the error of the two truncations.
* `SpinGlasses.eventually_forall_abs_stepPathRecursion_truncation_sub_le`: the uniform limit.
* `SpinGlasses.abs_stepPathRecursion_sub_le_of_abs_le`: for functions with values in `[-B, B]`, the
  value is Lipschitz in `L¹` with the constant `exp (2 B)`.
* `SpinGlasses.stepPathRecursion_congr_of_ae_eq`: the value depends on `f` only up to null sets.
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

/-- **The error of the two truncations,** uniformly in the path: the values for
`min (max f (-J)) K` and for `f` differ by at most the sum of the errors of the lower and of the
upper truncation. -/
theorem abs_stepPathRecursion_truncation_sub_le (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1)) (hJK : -J ≤ K)
    (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    |stepPathRecursion (fun y => min (max (f y) (-J)) K) T k ζ q - stepPathRecursion f T k ζ q| ≤
      ∫ y, max (-J - f (√T * y)) 0 ∂gaussianReal 0 1 + Real.exp J *
        ∫ y, (Real.exp (max (f (√T * y)) (-J)) - Real.exp (min (max (f (√T * y)) (-J)) K))
          ∂gaussianReal 0 1 := by
  obtain ⟨hui, hue⟩ := integrable_max_and_integrable_exp_max hfi hfe (-J)
  have hum : Measurable fun y => max (f y) (-J) := hf.max measurable_const
  have h1 := stepPathRecursion_max_sub_mem_Icc hf hfi hfe J h hT
  have h2 := stepPathRecursion_sub_le_of_integrable hum (hum.min measurable_const)
    (fun y => le_min (le_max_right (f y) _) hJK) (fun _ => min_le_left _ _) hui hue h hT
  have h3 := stepPathRecursion_le_stepPathRecursion_of_integrable (hum.min measurable_const) hum
    (fun _ => min_le_left _ K) (hui.inf (integrable_const K)) hui hue h hT
  exact abs_le.2 ⟨by linarith [h1.1, h1.1.trans h1.2], by linarith [h1.2]⟩

/-- **The two truncations converge uniformly over the step paths** (OpenAI, (8.6)): if first
`K → ∞` and then `J → ∞`, then the values for `min (max f (-J)) K` converge to the values for `f`,
uniformly over all step paths with values at most `T`. -/
theorem eventually_forall_abs_stepPathRecursion_truncation_sub_le (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1)) (hε : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, ∀ᶠ K : ℝ in atTop, ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ T →
      |stepPathRecursion (fun y => min (max (f y) (-J)) K) T k ζ q -
        stepPathRecursion f T k ζ q| ≤ ε := by
  filter_upwards [(tendsto_integral_max_neg_sub_atTop hfi).eventually_le_const (half_pos hε)]
    with J hJ
  obtain ⟨hui, hue⟩ := integrable_max_and_integrable_exp_max hfi hfe (-J)
  filter_upwards [((tendsto_integral_exp_sub_exp_min_atTop hui.aemeasurable hue).const_mul
    (Real.exp J)).eventually_le_const (u := ε / 2) (by simpa using hε), eventually_ge_atTop (-J)]
    with K hK hK0 k ζ q h hT
  exact (abs_stepPathRecursion_truncation_sub_le hf hfi hfe hK0 h hT).trans
    ((add_le_add hJ hK).trans_eq (add_halves ε))

/-- **The value of a step path is Lipschitz in `L¹`** on the functions with values in `[-B, B]`: the
Lipschitz constant is `exp (2 B)`, for all step paths. -/
theorem abs_stepPathRecursion_sub_le_of_abs_le {g : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfB : ∀ x, |f x| ≤ B) (hgB : ∀ x, |g x| ≤ B) (h : IsStepPath k ζ q)
    (hT : q k ≤ T) : |stepPathRecursion g T k ζ q - stepPathRecursion f T k ζ q| ≤
      Real.exp (2 * B) * ∫ y, |f (√T * y) - g (√T * y)| ∂gaussianReal 0 1 := by
  have hbi {F : ℝ → ℝ} (hF : Measurable F) (hFB : ∀ y, |F y| ≤ B) :
      Integrable (fun y => F (√T * y)) (gaussianReal 0 1) ∧
        Integrable (fun y => Real.exp (F (√T * y))) (gaussianReal 0 1) :=
    ⟨.of_bound (hF.comp (measurable_const_mul _)).aestronglyMeasurable B
      (ae_of_all _ fun _ => hFB _),
      .of_bound (hF.comp (measurable_const_mul _)).exp.aestronglyMeasurable (Real.exp B)
        (ae_of_all _ fun y => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
          (Real.exp_le_exp.2 (le_of_abs_le (hFB _))))⟩
  have hmB (y : ℝ) : |min (f y) (g y)| ≤ B :=
    abs_le.2 ⟨le_min (neg_le_of_abs_le (hfB y)) (neg_le_of_abs_le (hgB y)),
      (min_le_left _ _).trans (le_of_abs_le (hfB y))⟩
  obtain ⟨hmi, hme⟩ := hbi (hf.min hg) hmB
  have key {F : ℝ → ℝ} (hF : Measurable F) (hFB : ∀ y, |F y| ≤ B)
      (hle : ∀ y, min (f y) (g y) ≤ F y) (hd : ∀ y, F y - min (f y) (g y) ≤ |f y - g y|) :
      stepPathRecursion F T k ζ q - stepPathRecursion (fun y => min (f y) (g y)) T k ζ q ∈
        Icc 0 (Real.exp (2 * B) * ∫ y, |f (√T * y) - g (√T * y)| ∂gaussianReal 0 1) := by
    obtain ⟨hFi, hFe⟩ := hbi hF hFB
    refine ⟨sub_nonneg.2 (stepPathRecursion_le_stepPathRecursion_of_integrable (hf.min hg) hF hle
      hmi hFi hFe h hT), (stepPathRecursion_sub_le_of_integrable hF (hf.min hg)
        (fun y => neg_le_of_abs_le (hmB y)) hle hFi hFe h hT).trans ?_⟩
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono ((hFe.sub hme).const_mul _)
      (((hbi hf hfB).1.sub (hbi hg hgB).1).abs.const_mul _) fun y =>
        Real.exp_mul_exp_sub_exp_le (hle _) (hFB _) (hd _)
  have h1 := key hf hfB (fun _ => min_le_left _ _) fun y => sub_min_le_abs_sub _ _
  have h2 := key hg hgB (fun _ => min_le_right _ _) fun y => by
    simpa only [min_comm, abs_sub_comm] using sub_min_le_abs_sub (g y) (f y)
  exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩

/-- **The value of a step path depends only on the function up to null sets:** two measurable
functions with `f(√T G) = g(√T G)` almost surely have the same value, if `f(√T G)` and
`exp f(√T G)` are integrable. -/
theorem stepPathRecursion_congr_of_ae_eq {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (hfg : (fun y => f (√T * y)) =ᵐ[gaussianReal 0 1] fun y => g (√T * y))
    (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    stepPathRecursion f T k ζ q = stepPathRecursion g T k ζ q := by
  have hgi := hfi.congr hfg
  have hge := hfe.congr (hfg.mono fun y hy => congrArg Real.exp hy)
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hev := (eventually_forall_abs_stepPathRecursion_truncation_sub_le hf hfi hfe
    (half_pos hε)).and (eventually_forall_abs_stepPathRecursion_truncation_sub_le hg hgi hge
      (half_pos hε))
  obtain ⟨J, hJf, hJg⟩ := hev.exists
  obtain ⟨K, hKf, hKg⟩ := (hJf.and hJg).exists
  have hb (x : ℝ) : |min (max x (-J)) K| ≤ max |J| |K| :=
    abs_min_max_neg_le x J K
  have h3 := abs_stepPathRecursion_sub_le_of_abs_le (B := max |J| |K|)
    ((hf.max measurable_const).min measurable_const) ((hg.max measurable_const).min
      measurable_const) (fun x => hb (f x)) (fun x => hb (g x)) h hT
  rw [integral_eq_zero_of_ae (hfg.mono fun y hy => by simp [hy]), mul_zero] at h3
  rw [Real.dist_eq]
  have h1 := abs_le.1 (hKf k ζ q h hT)
  have h2 := abs_le.1 (hKg k ζ q h hT)
  have h3 := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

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
  refine ⟨_, max |J| |K|, (hf.max measurable_const).min measurable_const,
    fun x => abs_min_max_neg_le (f x) J K, hK⟩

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
