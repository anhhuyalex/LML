/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGaussian
public import TauCeti.Probability.RandomField.MetricEntropy
public import TauCeti.Probability.Process.EmpiricalMeasure

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.IndependentLinearForms
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.LinearFormComparison
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.RandomField.GaussianField.SudakovMinoration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import TauCeti.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Signed sums and covering numbers at one scale

Let `a t`, `t : T`, be vectors in `ι → ℝ`. The mean of `⨆ t, |∑ i, σ i * a t i|` over uniform signs
is small if the vectors have a small cover, and the mean of `⨆ t, |∑ i, g i * a t i|` for a
standard Gaussian vector `g` is large if they contain a large separated set.

For `a t i = f t (z i)` with a sample `z`, the Euclidean distances of the vectors are `√|ι|` times
the distances of the functions `f t` in `L²` of the empirical measure.

## Main results

* `ProbabilityTheory.average_iSup_abs_sum_labelSign_mul_le_of_cover`: the upper bound.
* `ProbabilityTheory.mul_sqrt_log_card_le_integral_iSup_abs_sum_gaussian`: the lower bound.
* `ProbabilityTheory.sqrt_card_mul_canonicalDist_empiricalFiniteMeasure`: the distances in `L²` of
  the empirical measure.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 5.7 and
  Problem 7.2(e), (f).
-/

public section

open MeasureTheory TauCeti TauCeti.Probability
open scoped NNReal Matrix

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι]

/-- **Euclidean distances of the values on a sample**: `√|ι|` times the distance of `f s` and `f t`
in `L²` of the empirical measure of the sample `z`. -/
theorem sqrt_card_mul_canonicalDist_empiricalFiniteMeasure {Z : Type*} [MeasurableSpace Z]
    {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t)) (z : ι → Z) (s t : T) :
    √(Fintype.card ι) * canonicalDist f (empiricalFiniteMeasure z : Measure Z) s t =
      √(∑ i, (f s (z i) - f t (z i)) ^ 2) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  have hm : Measurable fun x => (f s x - f t x) ^ 2 := ((hf s).sub (hf t)).pow_const 2
  rw [canonicalDist_def, integral_empiricalFiniteMeasure hm.stronglyMeasurable,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  simp only [smul_eq_mul,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (_ : ℝ) ≠ 0)]

/-- **Discretization at one scale**: if every vector `a t` is within Euclidean distance `r` of one
of the vectors `a c`, `c ∈ A`, and these have norms at most `D`, then the mean of
`⨆ t, |∑ i, σ i * a t i|` over all signs is at most `√|ι| * r + √(2 D² log (2 |A|))`. -/
theorem average_iSup_abs_sum_labelSign_mul_le_of_cover [DecidableEq ι] [Nonempty T]
    {a : T → ι → ℝ} {A : Finset T} {r : ℝ} {D : ℝ≥0}
    (hA : ∀ t, ∃ c ∈ A, √(∑ i, (a t i - a c i) ^ 2) ≤ r) (hD : ∀ c ∈ A, ∑ i, a c i ^ 2 ≤ D ^ 2) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, |∑ i, labelSign (σ i) * a t i| ≤
      √(Fintype.card ι) * r + √(2 * (D ^ 2 : ℝ) * Real.log (2 * A.card)) := by
  have hne : A.Nonempty := by
    obtain ⟨c, hc, -⟩ := hA (Classical.arbitrary T)
    exact ⟨c, hc⟩
  have hsub (c : T) (hc : c ∈ A) : HasSubgaussianMGF
      (fun σ : ι → Bool => ∑ i, labelSign (σ i) * a c i) (D ^ 2)
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set Bool)) := by
    have h := (isSubgaussianVector_labelSign (ι := ι)).hasSubgaussianMGF_inner (WithLp.toLp 2 (a c))
    simp only [one_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    refine h.mono (NNReal.coe_le_coe.1 ?_)
    simpa [EuclideanSpace.norm_sq_eq] using hD c hc
  have hmax := integral_sup'_abs_le_of_hasSubgaussianMGF hne hsub
  rw [integral_pi_uniformOn_bool, smul_eq_mul, NNReal.coe_pow] at hmax
  refine le_trans ?_ (add_le_add_right hmax _)
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hterm (σ : ι → Bool) : ⨆ t, |∑ i, labelSign (σ i) * a t i| ≤
      √(Fintype.card ι) * r + A.sup' hne fun c => |∑ i, labelSign (σ i) * a c i| := by
    refine ciSup_le fun t => ?_
    obtain ⟨c, hc, hr⟩ := hA t
    have h1 : |∑ i, labelSign (σ i) * (a t i - a c i)| ≤ √(Fintype.card ι) * r := by
      refine (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans ?_
      rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simpa [← sq_abs (labelSign _), abs_labelSign] using
        mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (Fintype.card ι))
    have h3 : ∑ i, labelSign (σ i) * a t i =
        ∑ i, labelSign (σ i) * (a t i - a c i) + ∑ i, labelSign (σ i) * a c i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    exact (abs_add_le _ _).trans (add_le_add h1
      (Finset.le_sup' (fun c => |∑ i, labelSign (σ i) * a c i|) hc))
  rw [inv_mul_le_iff₀ h2, mul_add, mul_inv_cancel_left₀ h2.ne']
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans_eq ?_
  simp [Finset.sum_add_distrib]

/-- **Sudakov's inequality for the largest absolute value of linear forms**: if the vectors `a t`,
`t ∈ A`, of a bounded family are at pairwise Euclidean distances at least `r`, then
`r √(log |A|) / 156 ≤ 𝔼 ⨆ t, |∑ i, g i * a t i|`. -/
theorem mul_sqrt_log_card_le_integral_iSup_abs_sum_gaussian [Countable T] {a : T → ι → ℝ} {C : ℝ}
    (ha : ∀ t i, |a t i| ≤ C) {A : Finset T} (hne : A.Nonempty) {r : ℝ}
    (hA : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → r ≤ √(∑ i, (a s i - a t i) ^ 2)) :
    r * √(Real.log A.card) / 156 ≤
      ∫ g, ⨆ t, |∑ i, g i * a t i| ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have hG := isGaussianProcess_dotProduct_pi_gaussianReal a
  refine (hG.sudakov_minoration (fun t => integral_dotProduct_pi_gaussianReal (a t)) hne
    fun s hs t ht hst => ?_).trans ?_
  · rw [canonicalDist_dotProduct_pi_gaussianReal]
    exact hA s hs t ht hst
  have hle (g : ι → ℝ) (t : T) : |∑ i, g i * a t i| ≤ ∑ i, |g i| * C :=
    Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ha t i) (abs_nonneg _)
  have hB : Integrable (fun g : ι → ℝ => ∑ i, |g i| * C)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_finsetSum _ fun i _ => ((integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1)
      (i := i) (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)).abs).mul_const C
  refine integral_mono ?_ (integrable_iSup_of_abs_le
    (fun t => (Continuous.measurable (by fun_prop)).aemeasurable) hB
    (ae_of_all _ fun g t => (abs_abs _).trans_le (hle g t))) fun g => ?_
  · exact integrable_finset_sup' hne fun t _ => (hG.hasGaussianLaw_eval t).integrable
  · refine Finset.sup'_le hne _ fun t _ => ?_
    rw [dotProduct_comm]
    exact (le_abs_self _).trans (le_ciSup (f := fun t => |∑ i, g i * a t i|)
      ⟨_, Set.forall_mem_range.2 (hle g)⟩ t)

end ProbabilityTheory
