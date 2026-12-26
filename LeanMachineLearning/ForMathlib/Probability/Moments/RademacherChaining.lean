/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.DudleyEntropyIntegral
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.UniformOn
public import TauCeti.Statistics.Learning.Risk.Basic

/-!
# Dudley's entropy integral for Rademacher sums

A sum `∑ i, σᵢ vᵢ` with independent uniform signs is a sub-Gaussian process indexed by the vector
`v` of a Euclidean space, with the Euclidean distance as its metric. So the average over the signs
of its supremum over a countable set of vectors is at most an entropy integral of the set.

## Main results

* `ProbabilityTheory.sum_iSup_labelSign_le_lintegral_coveringNumber`: the entropy integral bound
  for the Rademacher width of a countable set.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 5.25 and the
  proof of Corollary 7.18.
-/

public section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The law of a uniform sign vector. -/
local notation "signLaw" =>
  Measure.pi fun _ : ι => uniformOn (Set.univ : Set Bool)

private lemma uniformOn_bool_singleton (b : Bool) :
    uniformOn (Set.univ : Set Bool) {b} = 2⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat, one_div]

/-- Integrating against the law of a uniform sign vector is averaging over the sign vectors. -/
private lemma lintegral_signLaw [DecidableEq ι] (F : (ι → Bool) → ℝ≥0∞) :
    ∫⁻ σ, F σ ∂signLaw = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ * ∑ σ, F σ := by
  have h (σ : ι → Bool) : signLaw {σ} = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
    simp only [Measure.pi_singleton, uniformOn_bool_singleton, Finset.prod_const,
      Finset.card_univ, ENNReal.inv_pow]
  rw [lintegral_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [h, mul_comm]

/-- A sum with independent uniform signs is sub-Gaussian with variance proxy the sum of the
squared coefficients. -/
private lemma hasSubgaussianMGF_sum_labelSign_mul (a : ι → ℝ) :
    HasSubgaussianMGF (fun σ : ι → Bool => ∑ i, labelSign (σ i) * a i)
      (∑ i, ‖a i‖₊ ^ 2) signLaw := by
  have hsq (i : ι) : (a i ^ 2).toNNReal = ‖a i‖₊ ^ 2 :=
    NNReal.eq (by simp [sq_nonneg, sq_abs])
  have hmean : ∫ b, labelSign b ∂uniformOn (Set.univ : Set Bool) = 0 := by
    rw [integral_fintype .of_finite]
    simp only [Fintype.sum_bool, measureReal_def, uniformOn_bool_singleton, labelSign_true,
      labelSign_false, smul_eq_mul]
    ring
  have h := hasSubgaussianMGF_sum_const_mul_of_mem_Icc_of_integral_eq_zero (μ := signLaw)
    (iIndepFun_pi (X := fun _ b => labelSign b) fun _ => (measurable_of_finite _).aemeasurable)
    (s := Finset.univ) a
    (fun i _ => ((measurable_of_finite labelSign).comp (measurable_pi_apply i)).aemeasurable)
    (fun i _ => ae_of_all _ fun σ => abs_le.1 (abs_labelSign (σ i)).le)
    fun i _ => (integral_comp_eval (μ := fun _ : ι => uniformOn (Set.univ : Set Bool))
      (measurable_of_finite _).aestronglyMeasurable).trans hmean
  simpa only [mul_comm, hsq] using h

/-- **Dudley's entropy integral for Rademacher sums**: for a countable set `s` of vectors and
`v₀ ∈ s`, the average over the signs of `sup_{v ∈ s} ∑ i, σᵢ (v - v₀)ᵢ` is at most
`100 ∫ √(log N(ε)) dε`, where `N(ε)` is the external covering number of `s`. -/
theorem sum_iSup_labelSign_le_lintegral_coveringNumber [DecidableEq ι]
    {s : Set (EuclideanSpace ℝ ι)} (hs : s.Countable) {v₀ : EuclideanSpace ℝ ι} (hv₀ : v₀ ∈ s) :
    ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ⨆ v ∈ s, ENNReal.ofReal (∑ i, labelSign (σ i) * (v i - v₀ i)) ≤
      100 * ∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  have hsub (a b : EuclideanSpace ℝ ι) : HasSubgaussianMGF
      (fun σ : ι → Bool => (∑ i, labelSign (σ i) * a i) - ∑ i, labelSign (σ i) * b i)
      (nnDist a b ^ 2) signLaw := by
    have hdist : ∑ i, ‖a i - b i‖₊ ^ 2 = nnDist a b ^ 2 := by
      refine NNReal.eq ?_
      push_cast
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      simp [sq_abs]
    have h := hasSubgaussianMGF_sum_labelSign_mul fun i => a i - b i
    simpa only [hdist, mul_sub, Finset.sum_sub_distrib] using h
  have h := lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber
    (X := fun (v : EuclideanSpace ℝ ι) (σ : ι → Bool) => ∑ i, labelSign (σ i) * v i) hs hv₀ hsub
  rw [lintegral_signLaw] at h
  simpa only [mul_sub, Finset.sum_sub_distrib] using h

end ProbabilityTheory
