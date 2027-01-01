/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ChainMaximal
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The uniform deviation over nested sets

Let `A t` be measurable sets that are totally ordered by inclusion and contained in `U`, and let
`z i` be independent with the laws `μ i`. Then
`𝔼 sup_t |∑ i, (1_{A t}(z i) - μ i (A t))| ≤ 2 √(2 ∑ i, μ i U)`.
There is no logarithmic factor, although a chain of sets has Vapnik–Chervonenkis dimension `1`. For
the intervals `[0, s]`, `s ≤ σ²`, and uniform variables this is the local form of the bound for the
Kolmogorov–Smirnov statistic. The proof is symmetrization and Lévy's maximal inequality for a chain
of index sets.

## Main results

* `ProbabilityTheory.average_iSup_abs_sum_labelSign_le_of_isChain`: random signs, summed over the
  sets of a chain of index sets.
* `ProbabilityTheory.integral_iSup_abs_sum_indicator_sub_le_of_isChain`: the deviation over nested
  sets.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.18.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι]

/-- A random sign is symmetric. -/
private lemma identDistrib_neg_labelSign (i : ι) :
    IdentDistrib (fun σ : ι → Bool ↦ -labelSign (σ i)) (fun σ ↦ labelSign (σ i))
      (Measure.pi fun _ ↦ uniformOn (univ : Set Bool))
      (Measure.pi fun _ ↦ uniformOn (univ : Set Bool)) := by
  have hnot : (uniformOn (univ : Set Bool)).map not = uniformOn (univ : Set Bool) := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    have : not ⁻¹' {b} = {!b} := by
      ext c
      cases b <;> cases c <;> simp
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b), this]
    simp only [uniformOn_univ, Measure.count_singleton]
  have hpi := measurePreserving_eval (fun _ : ι ↦ uniformOn (univ : Set Bool)) i
  have h : IdentDistrib (fun σ : ι → Bool ↦ !σ i) (fun σ ↦ σ i)
      (Measure.pi fun _ ↦ uniformOn (univ : Set Bool))
      (Measure.pi fun _ ↦ uniformOn (univ : Set Bool)) := by
    refine ⟨Measurable.aemeasurable (by fun_prop), (measurable_pi_apply i).aemeasurable, ?_⟩
    have h1 := Measure.map_map (μ := Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool))
      (measurable_of_finite not) (measurable_pi_apply i)
    exact h1.symm.trans ((congrArg _ hpi.map_eq).trans (hnot.trans hpi.map_eq.symm))
  simpa only [Function.comp_def, labelSign_not] using h.comp (measurable_of_finite labelSign)

variable {B : T → Finset ι} {u : Finset ι}

/-- **Random signs and a chain of index sets**: if the sets `B t ⊆ u` are totally ordered by
inclusion, then the average of `sup_t |∑ i ∈ B t, σ i|` over the signs is at most `√(2 |u|)`. -/
theorem average_iSup_abs_sum_labelSign_le_of_isChain [DecidableEq ι]
    (hB : IsChain (· ⊆ ·) (range B)) (hu : ∀ t, B t ⊆ u) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, |∑ i ∈ B t, labelSign (σ i)| ≤
      √(2 * u.card) := by
  set P := Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool)
  have hind : iIndepFun (fun i (σ : ι → Bool) ↦ labelSign (σ i)) P :=
    iIndepFun_pi (X := fun _ b ↦ labelSign b) fun _ ↦ (measurable_of_finite _).aemeasurable
  have hL (f : (ι → Bool) → ℝ) : MemLp f 2 P := .of_discrete
  -- The second moment of the sum over `u` is at most `|u|`.
  have h2 : ∫ σ, (∑ i ∈ u, labelSign (σ i)) ^ 2 ∂P ≤ u.card := by
    have h := (hasSubgaussianMGF_sum_labelSign_mul
      fun i ↦ if i ∈ u then (1 : ℝ) else 0).integral_sq_le
    have h0 : ∑ i, (if i ∈ u then (1 : ℝ) else 0) ^ 2 = u.card := by simp
    rw [h0, Real.coe_toNNReal _ (Nat.cast_nonneg _)] at h
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] using h
  have h := hind.eLpNorm_iSup_norm_sum_le_of_isChain (fun i _ ↦ identDistrib_neg_labelSign i)
    (fun i _ ↦ (measurable_of_finite _).aestronglyMeasurable) hB hu 2
  simp only [Real.norm_eq_abs] at h
  rw [(hL _).eLpNorm_two_eq_ofReal_sqrt_integral, (hL _).eLpNorm_two_eq_ofReal_sqrt_integral] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have h3 : √(∫ σ, (⨆ t, |∑ i ∈ B t, labelSign (σ i)|) ^ 2 ∂P) ≤ √(2 * u.card) := by
    have h4 : (2 : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal⁻¹ = ENNReal.ofReal √2 := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_pos two_pos]
      norm_num
    rw [h4, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.sqrt_mul zero_le_two] at h
    exact h.trans (Real.sqrt_le_sqrt (by linarith))
  rw [← smul_eq_mul, ← integral_pi_uniformOn_bool]
  exact (le_abs_self _).trans
    (((hL _).integrable_sq.abs_integral_le_sqrt_integral_sq prob_le_one).trans h3)

variable {Z : Type*} {A : T → Set Z} {U : Set Z}

/-- For fixed points, the average over the signs is a sum over a chain of index sets. -/
private lemma average_iSup_abs_sum_labelSign_mul_indicator_le [DecidableEq ι]
    (hchain : IsChain (· ⊆ ·) (range A)) (hAU : ∀ t, A t ⊆ U) (z : ι → Z) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
      ⨆ t, |∑ i, labelSign (σ i) * (A t).indicator (1 : Z → ℝ) (z i)| ≤
        √(2 * ∑ i, U.indicator (1 : Z → ℝ) (z i)) := by
  classical
  have h := average_iSup_abs_sum_labelSign_le_of_isChain (ι := ι)
    (B := fun t ↦ {i | z i ∈ A t}) (u := {i | z i ∈ U}) (by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
      exact (hchain.total (mem_range_self s) (mem_range_self t)).imp
        (fun h ↦ Finset.monotone_filter_right _ fun i _ hi ↦ h hi)
        fun h ↦ Finset.monotone_filter_right _ fun i _ hi ↦ h hi)
    fun t ↦ Finset.monotone_filter_right _ fun i _ hi ↦ hAU t hi
  simpa [indicator_apply, Finset.sum_filter] using h

variable [Countable T] [MeasurableSpace Z] {μ : ι → Measure Z}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **The uniform deviation over nested sets.** Let the measurable sets `A t ⊆ U` be totally ordered
by inclusion, and let `z i` be independent with the laws `μ i`. Then
`𝔼 sup_t |∑ i, (1_{A t}(z i) - μ i (A t))| ≤ 2 √(2 ∑ i, μ i U)`. -/
theorem integral_iSup_abs_sum_indicator_sub_le_of_isChain (hA : ∀ t, MeasurableSet (A t))
    (hchain : IsChain (· ⊆ ·) (range A)) (hU : MeasurableSet U) (hAU : ∀ t, A t ⊆ U) :
    ∫ z, ⨆ t, |∑ i, ((A t).indicator 1 (z i) - (μ i).real (A t))| ∂Measure.pi μ ≤
      2 * √(2 * ∑ i, (μ i).real U) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have hm (t : T) : Measurable ((A t).indicator (1 : Z → ℝ)) := measurable_one.indicator (hA t)
  have hF (i : ι) : Integrable (fun _ ↦ (1 : ℝ)) (μ i) := integrable_const _
  have hf (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |(A t).indicator (1 : Z → ℝ) x| ≤ 1 :=
    ae_of_all _ fun x t ↦ by by_cases hx : x ∈ A t <;> simp [hx]
  have hsym := integral_iSup_abs_sum_sub_integral_le_two_mul_average μ
    (f := fun t _ ↦ (A t).indicator (1 : Z → ℝ)) (fun t _ ↦ hm t) hF hf
  simp only [integral_indicator_one (hA _)] at hsym
  refine hsym.trans ?_
  -- The number of the points in `U`, whose mean is `∑ i, μ i U`.
  set N : (ι → Z) → ℝ := fun z ↦ ∑ i, U.indicator 1 (z i)
  have hNi (i : ι) : Integrable (fun z : ι → Z ↦ U.indicator (1 : Z → ℝ) (z i)) (Measure.pi μ) :=
    integrable_comp_eval ((integrable_const 1).indicator hU)
  have hN0 (z : ι → Z) : 0 ≤ N z := Finset.sum_nonneg fun i _ ↦ indicator_nonneg (by simp) _
  have hNint : Integrable N (Measure.pi μ) := integrable_finsetSum _ fun i _ ↦ hNi i
  have hNmean : ∫ z, N z ∂Measure.pi μ = ∑ i, (μ i).real U := by
    rw [integral_finsetSum _ fun i _ ↦ hNi i]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_comp_eval (μ := μ) (i := i)
      (measurable_one.indicator hU).aestronglyMeasurable).trans (integral_indicator_one hU)
  calc
    _ ≤ 2 * ∫ z, √(2 * N z) ∂Measure.pi μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono
          (integrable_average_iSup_abs_sum_labelSign_mul μ (fun t _ ↦ hm t) hF hf) ?_
            (average_iSup_abs_sum_labelSign_mul_indicator_le hchain hAU)) zero_le_two
        refine ((hNint.const_mul 2).add (integrable_const 1)).mono'
          (Real.continuous_sqrt.comp_aestronglyMeasurable (hNint.const_mul 2).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff, Pi.add_apply]
        constructor <;> nlinarith [hN0 z]
    _ ≤ 2 * √(2 * ∑ i, (μ i).real U) := by
        have h2 (z : ι → Z) : √(2 * N z) ^ 2 = 2 * N z :=
          Real.sq_sqrt (mul_nonneg zero_le_two (hN0 z))
        have h := Integrable.abs_integral_le_sqrt_integral_sq (μ := Measure.pi μ)
          (g := fun z ↦ √(2 * N z)) (by simpa only [h2] using hNint.const_mul 2) prob_le_one
        simp only [h2, integral_const_mul, hNmean] at h
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) zero_le_two

end ProbabilityTheory
