/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.InjectiveTupleAverage
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Logic.Equiv.Fintype

/-!
# Products of averages of a finite exchangeable family

The product of `k` averages over `N` indices is an average over all `k`-tuples of indices. If the
law of the family is invariant under permutations, then all tuples of distinct indices have the same
mean, and the other tuples are a fraction of order `k² / N`. So the mean of the product of the
averages is the mean of the product at `k` distinct indices, up to `O(1 / N)`.

## Main result

* `ProbabilityTheory.norm_integral_prod_average_sub_le`
-/

@[expose] public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

/-- **Products of averages of an exchangeable family.** Let the law of the finite family
`(X i)` be invariant under permutations. For functions `h j` bounded by `C`, the mean of the
product over `j` of the averages `(1 / N) ∑ i, h j (X i)` is the mean of `∏ j, h j (X (e j))`, for
distinct indices `e j`, up to `2 C ^ k k (k - 1) / N`, where `k` is the number of factors. -/
theorem norm_integral_prod_average_sub_le {Ω ι J Y 𝕜 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype J] [MeasurableSpace Y] [RCLike 𝕜] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → Y} (hX : Measurable X)
    (hexch : ∀ π : Equiv.Perm ι, P.map (fun ω i => X ω (π i)) = P.map X) {h : J → Y → 𝕜}
    (hh : ∀ j, Measurable (h j)) {C : ℝ} (hb : ∀ j y, ‖h j y‖ ≤ C) (e : J ↪ ι) :
    ‖∫ ω, ∏ j, ((Fintype.card ι : 𝕜)⁻¹ * ∑ i, h j (X ω i)) ∂P - ∫ ω, ∏ j, h j (X ω (e j)) ∂P‖ ≤
      2 * C ^ Fintype.card J * (Fintype.card J * (Fintype.card J - 1) / Fintype.card ι) := by
  classical
  have hm : ∀ u : J → ι, Measurable fun x : ι → Y => ∏ j, h j (x (u j)) := fun u =>
    Finset.measurable_prod _ fun j _ => (hh j).comp (measurable_pi_apply _)
  have hb' : ∀ (u : J → ι) ω, ‖∏ j, h j (X ω (u j))‖ ≤ C ^ Fintype.card J := fun u ω => by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hb j _).trans_eq (by simp)
  let f : (J → ι) → 𝕜 := fun u => ∫ ω, ∏ j, h j (X ω (u j)) ∂P
  have hfb : ∀ u, ‖f u‖ ≤ C ^ Fintype.card J := fun u => by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ (hb' u))
  have key := Fintype.norm_inv_pow_smul_sum_sub_le f (c := f e) hfb (hfb _) (fun u hu => by
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair e u e.injective hu
    have h1 := congrArg (fun ν => ∫ x, ∏ j, h j (x (e j)) ∂ν) (hexch π)
    rw [integral_map (by fun_prop) (hm e).aestronglyMeasurable,
      integral_map hX.aemeasurable (hm e).aestronglyMeasurable] at h1
    simpa only [f, hπ] using h1) (Fintype.card_le_of_embedding e)
  refine le_of_eq_of_le (congrArg norm (congrArg (· - f e) ?_)) key
  have e1 : ∀ ω, ∏ j, ((Fintype.card ι : 𝕜)⁻¹ * ∑ i, h j (X ω i)) =
      (((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card J) • ∑ u : J → ι, ∏ j, h j (X ω (u j)) := fun ω => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_univ_sum,
      Fintype.piFinset_univ, RCLike.real_smul_eq_coe_mul]
    push_cast
    rfl
  simp only [e1]
  have hi : ∀ u : J → ι, Integrable (fun ω => ∏ j, h j (X ω (u j))) P := fun u =>
    .of_bound ((hm u).comp hX).aestronglyMeasurable _ (ae_of_all _ (hb' u))
  rw [integral_smul, integral_finsetSum _ fun u _ => hi u]

end ProbabilityTheory
