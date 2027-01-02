/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import TauCeti.Statistics.Learning.Risk.Basic

import TauCeti.Analysis.Convex.Function.Basic

/-!
# Averages of a convex function over random signs

For `F : (ι → ℝ) → ℝ` convex, the sum `∑ σ, F ((σ i a i)ᵢ)` over all sign vectors `σ` depends only
on the absolute values `|a i|`, and it is nondecreasing in each of them. This is the contraction
principle for random signs. Tau Ceti has it for averages over `ι → ℤˣ` and coefficients in
`[-1, 1]`, for a convex function on a convex set and vectors in different spaces
(`ConvexOn.expect_units_smul_smul_le`, `ConvexOn.expect_sum_units_smul_smul_le`). Here the signs are
indexed by `ι → Bool`, as in the definition of the Rademacher complexity, and two vectors of
coefficients with `|a i| ≤ |b i|` are compared.

## Main results

* `Finset.sum_comp_labelSign_mul_eq_of_abs_eq`: the sum depends only on the absolute values.
* `ConvexOn.sum_comp_labelSign_mul_le_of_abs_le`: the contraction principle on `ι → ℝ`.
* `ConvexOn.sum_comp_sum_labelSign_mul_smul_le_of_abs_le`: the same for signed sums of vectors.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.1(c).
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), Theorem 4.4.
-/

public section

open Set TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summed over all sign vectors, a function of `(σ i a i)ᵢ` depends only on the `|a i|`. -/
theorem Finset.sum_comp_labelSign_mul_eq_of_abs_eq {M : Type*} [AddCommMonoid M]
    (F : (ι → ℝ) → M) {a b : ι → ℝ} (hab : ∀ i, |a i| = |b i|) :
    ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * a i) =
      ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * b i) := by
  let e : (ι → Bool) ≃ (ι → Bool) := Equiv.piCongrRight fun i =>
    if a i = b i then Equiv.refl Bool else Function.Involutive.toPerm _ Bool.involutive_not
  refine Fintype.sum_equiv e _ _ fun σ => congrArg F (funext fun i => ?_)
  by_cases h : a i = b i
  · simp [e, h]
  have he : e σ i = !σ i := by simp [e, h]
  rw [he, labelSign_not, (abs_eq_abs.1 (hab i)).resolve_left h]
  ring

namespace ConvexOn

/-- **Contraction principle for random signs**: for convex `F`, the sum of `F ((σ i a i)ᵢ)` over all
sign vectors `σ` is nondecreasing in the absolute values of the coefficients `a i`. -/
theorem sum_comp_labelSign_mul_le_of_abs_le {F : (ι → ℝ) → ℝ} (hF : ConvexOn ℝ univ F)
    {a b : ι → ℝ} (hab : ∀ i, |a i| ≤ |b i|) :
    ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * a i) ≤
      ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * b i) := by
  have hS : ConvexOn ℝ univ fun u : ι → ℝ =>
      ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * u i) :=
    convexOn_sum convex_univ fun σ _ => (hF.comp_linearMap
      (LinearMap.pi fun i => labelSign (σ i) • LinearMap.proj i)).congr fun _ _ => rfl
  have ha : a ∈ convexHull ℝ (univ.pi fun i => {-|b i|, |b i|}) := by
    refine mem_convexHull_pi fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (neg_le_self (abs_nonneg _))]
    exact abs_le.1 (hab i)
  obtain ⟨v, hv, h⟩ := hS.exists_ge_of_mem_convexHull (subset_univ _) ha
  refine h.trans_eq (Finset.sum_comp_labelSign_mul_eq_of_abs_eq F fun i => ?_)
  rcases hv i (mem_univ i) with (h : v i = _) | (h : v i = _) <;> simp [h]

/-- **Contraction principle for random signs**, for signed sums of vectors `x i` of a real vector
space and an arbitrary convex function `F` of the sum. -/
theorem sum_comp_sum_labelSign_mul_smul_le_of_abs_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → ℝ} (hF : ConvexOn ℝ univ F) (x : ι → E) {a b : ι → ℝ} (hab : ∀ i, |a i| ≤ |b i|) :
    ∑ σ : ι → Bool, F (∑ i, (labelSign (σ i) * a i) • x i) ≤
      ∑ σ : ι → Bool, F (∑ i, (labelSign (σ i) * b i) • x i) :=
  ConvexOn.sum_comp_labelSign_mul_le_of_abs_le (F := fun u => F (∑ i, u i • x i))
    ((hF.comp_linearMap (Fintype.linearCombination ℝ x)).congr fun u _ =>
      congrArg F (Fintype.linearCombination_apply ℝ x u)) hab

end ConvexOn
