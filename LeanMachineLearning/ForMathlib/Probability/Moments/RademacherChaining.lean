/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyChaining
public import TauCeti.Probability.Moments.SubGaussian.LinearForms
public import TauCeti.Statistics.Learning.Risk.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Dudley's entropy integral for Rademacher sums

A sum `∑ i, σᵢ vᵢ` with independent uniform signs is a sub-Gaussian process indexed by the vector
`v` of a Euclidean space, with the Euclidean distance as its metric. So the average over the signs
of its supremum over a countable set of vectors is at most an entropy integral of the set.

## Main results

* `ProbabilityTheory.sum_iSup_labelSign_le_lintegral_coveringNumber`: the entropy integral bound
  for the Rademacher width of a countable set.
* `ProbabilityTheory.isSubgaussianVector_labelSign`: a vector of independent uniform signs is a
  sub-Gaussian vector with variance proxy `1`.
* `ProbabilityTheory.hasSubgaussianMGF_sum_labelSign_mul`: a sum with uniform signs is sub-Gaussian
  with the sum of the squares as its variance proxy.
* `ProbabilityTheory.integral_pi_uniformOn_bool`: an expectation over uniform signs is an average.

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
  rw [uniformOn_univ, Measure.count_singleton]
  simp

/-- Integrating against the law of a uniform sign vector is averaging over the sign vectors. -/
private lemma lintegral_signLaw [DecidableEq ι] (F : (ι → Bool) → ℝ≥0∞) :
    ∫⁻ σ, F σ ∂signLaw = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ * ∑ σ, F σ := by
  have h (σ : ι → Bool) : signLaw {σ} = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
    simp only [Measure.pi_singleton, uniformOn_bool_singleton, Finset.prod_const,
      Finset.card_univ, ENNReal.inv_pow]
  rw [lintegral_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [h, mul_comm]

/-- The expectation of a function of a uniform sign vector is its average over the sign vectors. -/
theorem integral_pi_uniformOn_bool [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : (ι → Bool) → E) :
    ∫ σ, F σ ∂signLaw = ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ σ, F σ := by
  have h (σ : ι → Bool) : (signLaw).real {σ} = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    simp only [measureReal_def, Measure.pi_singleton, uniformOn_bool_singleton, Finset.prod_const,
      Finset.card_univ, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  rw [integral_fintype .of_finite, Finset.smul_sum]
  simp only [h]

/-- **A vector of independent uniform signs** is a sub-Gaussian vector with variance proxy `1`. -/
theorem isSubgaussianVector_labelSign : IsSubgaussianVector
    (fun σ : ι → Bool => (WithLp.toLp 2 fun i => labelSign (σ i) : EuclideanSpace ℝ ι)) 1
      signLaw := by
  have hmean : ∫ b, labelSign b ∂uniformOn (Set.univ : Set Bool) = 0 := by
    rw [integral_fintype .of_finite]
    simp only [Fintype.sum_bool, measureReal_def, uniformOn_bool_singleton, labelSign_true,
      labelSign_false, smul_eq_mul]
    ring
  refine iIndepFun.isSubgaussianVector
    (iIndepFun_pi (X := fun _ b => labelSign b) fun _ => (measurable_of_finite _).aemeasurable)
    fun i => ?_
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := signLaw) (a := -1) (b := 1)
    (X := fun σ : ι → Bool => labelSign (σ i)) (measurable_of_finite _).aemeasurable
    (ae_of_all _ fun σ => abs_le.1 (abs_labelSign (σ i)).le)
    ((integral_comp_eval (μ := fun _ : ι => uniformOn (Set.univ : Set Bool))
      (measurable_of_finite _).aestronglyMeasurable).trans hmean)
  convert h using 1
  refine NNReal.eq ?_
  norm_num

/-- **A signed sum is sub-Gaussian** with the sum of the squares as its variance proxy. -/
theorem hasSubgaussianMGF_sum_labelSign_mul (a : ι → ℝ) :
    HasSubgaussianMGF (fun σ : ι → Bool ↦ ∑ i, labelSign (σ i) * a i)
      (Real.toNNReal (∑ i, a i ^ 2)) (Measure.pi fun _ : ι ↦ uniformOn (Set.univ : Set Bool)) := by
  have h := (isSubgaussianVector_labelSign (ι := ι)).hasSubgaussianMGF_inner (WithLp.toLp 2 a)
  simp only [one_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
  have h0 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine h.mono (NNReal.coe_le_coe.1 ?_)
  rw [Real.coe_toNNReal _ h0]
  simp [EuclideanSpace.norm_sq_eq]

/-- **Dudley's entropy integral for Rademacher sums**: for a countable set `s` of vectors and
`v₀ ∈ s`, the average over the signs of `sup_{v ∈ s} ∑ i, σᵢ (v - v₀)ᵢ` is at most
`9 ∫ √(log N(ε)) dε`, where `N(ε)` is the external covering number of `s`. -/
theorem sum_iSup_labelSign_le_lintegral_coveringNumber [DecidableEq ι]
    {s : Set (EuclideanSpace ℝ ι)} (hs : s.Countable) {v₀ : EuclideanSpace ℝ ι} (hv₀ : v₀ ∈ s) :
    ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ⨆ v ∈ s, ENNReal.ofReal (∑ i, labelSign (σ i) * (v i - v₀ i)) ≤
      9 * ∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  have hsub (a b : EuclideanSpace ℝ ι) : HasSubgaussianMGF
      (fun σ : ι → Bool => (∑ i, labelSign (σ i) * a i) - ∑ i, labelSign (σ i) * b i)
      (nnDist a b ^ 2) signLaw := by
    have h := (isSubgaussianVector_labelSign (ι := ι)).hasSubgaussianMGF_inner (a - b)
    simpa only [one_mul, ← nnDist_eq_nnNorm, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib] using h
  have h := lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber
    (X := fun (v : EuclideanSpace ℝ ι) (σ : ι → Bool) => ∑ i, labelSign (σ i) * v i) hs hv₀ hsub
  rw [lintegral_signLaw] at h
  simpa only [mul_sub, Finset.sum_sub_distrib] using h

end ProbabilityTheory
