/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding

/-!
# Coverings of a product probability space

The volume argument for covering numbers in a product space: if the space is covered by the sets
`{x | ∑ i, φ c i (x i) ≤ r}`, `c ∈ C`, and every sum has mean at least `m > r`, then by Hoeffding's
inequality each of these sets has small probability, so that `C` has exponentially many elements.

## Main results

* `ProbabilityTheory.exp_le_card_of_ae_exists_sum_le`

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.9(a), (b).
-/

public section

open Finset MeasureTheory Real

namespace ProbabilityTheory

/-- **The volume argument in a product space.** Let the functions `φ c i` take values in
`[a i, b i]`, let `∑ i, 𝔼 (φ c i) ≥ m` for every `c ∈ C`, and suppose that for almost every point
`x` of the product some `c ∈ C` satisfies `∑ i, φ c i (x i) ≤ r`, where `r ≤ m`. Then `C` has at
least `exp (2 (m - r)² / ∑ i, (b i - a i)²)` elements. -/
theorem exp_le_card_of_ae_exists_sum_le {ι κ : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {C : Finset κ} {φ : κ → ∀ i, Ω i → ℝ} (hφ : ∀ c ∈ C, ∀ i, AEMeasurable (φ c i) (μ i))
    {a b : ι → ℝ} (hab : ∀ c ∈ C, ∀ i, ∀ᵐ y ∂μ i, φ c i y ∈ Set.Icc (a i) (b i)) {m r : ℝ}
    (hrm : r ≤ m) (hm : ∀ c ∈ C, m ≤ ∑ i, ∫ y, φ c i y ∂μ i)
    (hcov : ∀ᵐ x ∂Measure.pi μ, ∃ c ∈ C, ∑ i, φ c i (x i) ≤ r) :
    exp (2 * (m - r) ^ 2 / ∑ i, (b i - a i) ^ 2) ≤ #C := by
  have hball (c) (hc : c ∈ C) : (Measure.pi μ).real {x | ∑ i, φ c i (x i) ≤ r} ≤
      exp (-(2 * (m - r) ^ 2 / ∑ i, (b i - a i) ^ 2)) := by
    have h := TauCeti.Probability.measureReal_pi_sum_sub_integral_ge_le_exp μ
      (X := fun i y => -φ c i y) (a := fun i => -b i) (b := fun i => -a i)
      (fun i => (hφ c hc i).neg) (fun i => (hab c hc i).mono fun y hy =>
        ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩) (sub_nonneg.2 hrm)
    have hsub : {x : ∀ i, Ω i | ∑ i, φ c i (x i) ≤ r} ⊆
        {x | m - r ≤ ∑ i, (-φ c i (x i) - ∫ y, -φ c i y ∂μ i)} := fun x hx => by
      simp only [Set.mem_ofPred_eq, integral_neg, sub_neg_eq_add, sum_add_distrib,
        sum_neg_distrib] at hx ⊢
      linarith only [hx, hm c hc]
    refine (measureReal_mono hsub).trans (h.trans_eq ?_)
    congr 1
    rw [neg_mul, neg_div]
    congr 3 with i
    ring
  have h1 := measureReal_le_card_mul_of_forall_exists (P := Measure.pi μ) C
    (s := {x | ∃ c ∈ C, ∑ i, φ c i (x i) ≤ r}) (fun x hx => hx) hball
  rw [measureReal_congr (Filter.eventuallyEqSet_univ.2 hcov), probReal_univ, exp_neg] at h1
  exact (one_le_div (exp_pos _)).1 (h1.trans_eq (div_eq_mul_inv _ _).symm)

end ProbabilityTheory
