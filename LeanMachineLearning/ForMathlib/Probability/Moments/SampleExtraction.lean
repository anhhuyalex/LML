/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.HoeffdingLogSumExp

/-!
# Probabilistic extraction

Let `φ a`, `a ∈ A`, be finitely many functions with values in `[c, d]` and means at least `δ` under
a probability measure `μ`, and let `t ≤ δ`. If `#A exp (-2 r (δ - t)² / (d - c)²) < 1`, then there
are `r` points at which every `φ a` has average greater than `t`. So a property of finitely many
pairs of functions which is measured by a mean, such as separation in `L^p`, survives on a sample
whose size is logarithmic in their number.

## Main results

* `MeasureTheory.exists_forall_mul_lt_sum_of_le_integral`

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.17.
-/

public section

open ProbabilityTheory Finset

namespace MeasureTheory

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- **Hoeffding's inequality for a sample**: the average of `φ` over `r` independent points falls
to a level `t` below its mean bound `δ` with probability at most
`exp (-2 r (δ - t)² / (d - c)²)`. -/
private lemma measureReal_pi_sum_le_mul_le {φ : X → ℝ} {c d δ t : ℝ} {r : ℕ}
    (hm : AEMeasurable φ μ) (hφ : ∀ᵐ x ∂μ, φ x ∈ Set.Icc c d) (hint : δ ≤ ∫ x, φ x ∂μ)
    (htδ : t ≤ δ) :
    (Measure.pi fun _ : Fin r => μ).real {x | ∑ k, φ (x k) ≤ t * r} ≤
      Real.exp (-2 * r * (δ - t) ^ 2 / (d - c) ^ 2) := by
  have h := (hasSubgaussianMGF_sum_comp_pi (ι := Fin r) μ hm hφ).neg.measure_ge_le
    (mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.2 htδ))
  refine (measureReal_mono fun x hx => ?_).trans (h.trans_eq (congrArg Real.exp ?_))
  · change ∑ k, φ (x k) ≤ t * r at hx
    change r * (δ - t) ≤ -(∑ k, φ (x k) - Fintype.card (Fin r) * ∫ y, φ y ∂μ)
    rw [Fintype.card_fin]
    have hmul := mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg (α := ℝ) r)
    linarith only [hmul, hx]
  push_cast
  rw [Fintype.card_fin, div_pow, Real.norm_eq_abs, sq_abs]
  rcases eq_or_ne (r : ℝ) 0 with hr | hr
  · simp [hr]
  field_simp

/-- **Probabilistic extraction** ([van Handel], Lemma 7.17): let the functions `φ a`, `a ∈ A`, take
values in `[c, d]` and have means at least `δ`. If `#A exp (-2 r (δ - t)² / (d - c)²) < 1` with
`t ≤ δ`, then there are `r` points over which every `φ a` has average greater than `t`. -/
theorem exists_forall_mul_lt_sum_of_le_integral {α : Type*} {A : Finset α} {φ : α → X → ℝ}
    {c d δ t : ℝ} {r : ℕ} (hm : ∀ a ∈ A, AEMeasurable (φ a) μ)
    (hφ : ∀ a ∈ A, ∀ᵐ x ∂μ, φ a x ∈ Set.Icc c d) (hint : ∀ a ∈ A, δ ≤ ∫ x, φ a x ∂μ)
    (htδ : t ≤ δ) (hr : #A * Real.exp (-2 * r * (δ - t) ^ 2 / (d - c) ^ 2) < 1) :
    ∃ x : Fin r → X, ∀ a ∈ A, t * r < ∑ k, φ a (x k) := by
  set ν := Measure.pi fun _ : Fin r => μ
  have hbad : ν.real (⋃ a ∈ A, {x | ∑ k, φ a (x k) ≤ t * r}) < 1 := by
    refine (measureReal_biUnion_finset_le _ _).trans_lt (lt_of_le_of_lt ?_ hr)
    refine (sum_le_card_nsmul _ _ _ fun a ha => ?_).trans_eq (nsmul_eq_mul _ _)
    exact measureReal_pi_sum_le_mul_le (hm a ha) (hφ a ha) (hint a ha) htδ
  by_contra! hcon
  have huniv : (⋃ a ∈ A, {x : Fin r → X | ∑ k, φ a (x k) ≤ t * r}) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha, h⟩ := hcon x
    exact Set.mem_biUnion ha h
  rw [huniv, probReal_univ] at hbad
  exact lt_irrefl _ hbad

end MeasureTheory
