/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.HoeffdingLogSumExp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Probabilistic extraction

Let `φ a`, `a ∈ A`, be finitely many functions with values in `[c, d]`, and let `t a + γ` be at
most the mean of `φ a` under a probability measure `μ`, with `0 ≤ γ`. Over `r` independent points,
some `φ a` has average at most `t a` with probability at most
`#A exp (-2 r γ² / (d - c)²)`. So if this is less than `1`, there are `r` points at which every
`φ a` has average greater than `t a`: a property of finitely many pairs of functions which is
measured by a mean, such as separation in `L^p`, survives on a sample whose size is logarithmic in
their number.

## Main results

* `MeasureTheory.measureReal_pi_exists_sum_le_mul_le`: the probability of a bad sample.
* `MeasureTheory.exists_forall_mul_lt_sum_of_le_integral`: a good sample exists.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.17.
-/

public section

open ProbabilityTheory Finset

namespace MeasureTheory

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
  {α : Type*} {A : Finset α} {φ : α → X → ℝ} {t : α → ℝ} {c d γ : ℝ} {r : ℕ}

/-- **Hoeffding's inequality for a sample**: the average of `φ` over `r` independent points falls
to a level `γ` below a lower bound `u + γ` of its mean with probability at most
`exp (-2 r γ² / (d - c)²)`. -/
private lemma measureReal_pi_sum_le_mul_le {ψ : X → ℝ} {u : ℝ} (hm : AEMeasurable ψ μ)
    (hψ : ∀ᵐ x ∂μ, ψ x ∈ Set.Icc c d) (hγ : 0 ≤ γ) (hint : u + γ ≤ ∫ x, ψ x ∂μ) :
    (Measure.pi fun _ : Fin r => μ).real {x | ∑ k, ψ (x k) ≤ u * r} ≤
      Real.exp (-2 * r * γ ^ 2 / (d - c) ^ 2) := by
  have h := (hasSubgaussianMGF_sum_comp_pi (ι := Fin r) μ hm hψ).neg.measure_ge_le
    (mul_nonneg (Nat.cast_nonneg r) hγ)
  refine (measureReal_mono fun x hx => ?_).trans (h.trans_eq (congrArg Real.exp ?_))
  · change ∑ k, ψ (x k) ≤ u * r at hx
    change r * γ ≤ -(∑ k, ψ (x k) - Fintype.card (Fin r) * ∫ y, ψ y ∂μ)
    rw [Fintype.card_fin]
    have hmul := mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg (α := ℝ) r)
    linarith only [hmul, hx]
  push_cast
  rw [Fintype.card_fin, div_pow, Real.norm_eq_abs, sq_abs]
  rcases eq_or_ne (r : ℝ) 0 with hr | hr
  · simp [hr]
  field_simp

/-- **The probability of a bad sample**: if the functions `φ a`, `a ∈ A`, take values in `[c, d]`
and `t a + γ ≤ ∫ φ a`, then over `r` independent points some `φ a` has average at most `t a` with
probability at most `#A exp (-2 r γ² / (d - c)²)`. -/
theorem measureReal_pi_exists_sum_le_mul_le (hm : ∀ a ∈ A, AEMeasurable (φ a) μ)
    (hφ : ∀ a ∈ A, ∀ᵐ x ∂μ, φ a x ∈ Set.Icc c d) (hγ : 0 ≤ γ)
    (hint : ∀ a ∈ A, t a + γ ≤ ∫ x, φ a x ∂μ) :
    (Measure.pi fun _ : Fin r => μ).real {x | ∃ a ∈ A, ∑ k, φ a (x k) ≤ t a * r} ≤
      #A * Real.exp (-2 * r * γ ^ 2 / (d - c) ^ 2) := by
  have h : {x : Fin r → X | ∃ a ∈ A, ∑ k, φ a (x k) ≤ t a * r} =
      ⋃ a ∈ A, {x | ∑ k, φ a (x k) ≤ t a * r} := by
    ext x
    simp
  rw [h]
  refine (measureReal_biUnion_finset_le _ _).trans
    ((sum_le_card_nsmul _ _ _ fun a ha => ?_).trans_eq (nsmul_eq_mul _ _))
  exact measureReal_pi_sum_le_mul_le (hm a ha) (hφ a ha) hγ (hint a ha)

/-- **Probabilistic extraction** ([van Handel], Lemma 7.17): let the functions `φ a`, `a ∈ A`, take
values in `[c, d]` and have means at least `t a + γ`, with `0 ≤ γ`. If
`#A exp (-2 r γ² / (d - c)²) < 1`, then there are `r` points over which every `φ a` has average
greater than `t a`. -/
theorem exists_forall_mul_lt_sum_of_le_integral (hm : ∀ a ∈ A, AEMeasurable (φ a) μ)
    (hφ : ∀ a ∈ A, ∀ᵐ x ∂μ, φ a x ∈ Set.Icc c d) (hγ : 0 ≤ γ)
    (hint : ∀ a ∈ A, t a + γ ≤ ∫ x, φ a x ∂μ)
    (hr : #A * Real.exp (-2 * r * γ ^ 2 / (d - c) ^ 2) < 1) :
    ∃ x : Fin r → X, ∀ a ∈ A, t a * r < ∑ k, φ a (x k) := by
  have h := (measureReal_pi_exists_sum_le_mul_le (r := r) hm hφ hγ hint).trans_lt hr
  by_contra! hcon
  have huniv : {x : Fin r → X | ∃ a ∈ A, ∑ k, φ a (x k) ≤ t a * r} = Set.univ :=
    Set.eq_univ_of_forall hcon
  rw [huniv, probReal_univ] at h
  exact lt_irrefl _ h

end MeasureTheory
