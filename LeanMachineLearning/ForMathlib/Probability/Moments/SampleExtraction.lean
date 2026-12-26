/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian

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
open scoped NNReal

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
  set ν := Measure.pi fun _ : Fin r => μ with hν
  have hsub : HasSubgaussianMGF (fun x => ∫ y, φ y ∂μ - φ x) ((‖d - c‖₊ / 2) ^ 2) μ :=
    (hasSubgaussianMGF_of_mem_Icc hm hφ).neg.congr (ae_of_all _ fun x => neg_sub _ _)
  have hk (k : Fin r) :
      HasSubgaussianMGF (fun x : Fin r → X => ∫ y, φ y ∂μ - φ (x k)) ((‖d - c‖₊ / 2) ^ 2) ν := by
    refine HasSubgaussianMGF.of_map (X := fun y => ∫ z, φ z ∂μ - φ y)
      (Y := fun x : Fin r → X => x k)
      (measurable_pi_apply k).aemeasurable ?_
    rwa [hν, (measurePreserving_eval (fun _ : Fin r => μ) k).map_eq]
  have hind : iIndepFun (fun (k : Fin r) (x : Fin r → X) => ∫ y, φ y ∂μ - φ (x k)) ν :=
    iIndepFun_pi (X := fun _ x => ∫ y, φ y ∂μ - φ x) fun _ => hm.const_sub _
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ) (fun k _ => hk k)
    (ε := r * (δ - t)) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 htδ))
  refine (measureReal_mono fun x hx => ?_).trans (h.trans_eq (congrArg Real.exp ?_))
  · change ∑ k, φ (x k) ≤ t * r at hx
    change r * (δ - t) ≤ ∑ k, (∫ y, φ y ∂μ - φ (x k))
    rw [sum_sub_distrib, sum_const, card_univ]
    rw [Fintype.card_fin, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg (α := ℝ) r)
    linarith only [hmul, hx]
  have hsum : ((∑ _k : Fin r, (‖d - c‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = r * (d - c) ^ 2 / 4 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [div_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hsum]
  rcases eq_or_ne (r : ℝ) 0 with hr | hr
  · simp [hr]
  field_simp
  ring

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
