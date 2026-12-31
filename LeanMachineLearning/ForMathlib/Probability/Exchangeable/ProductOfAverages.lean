/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.InjectiveTupleAverage
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Positivity.Finset

/-!
# Products of averages of a finite exchangeable family

The product of `k` averages over `N` indices is an average over all `k`-tuples of indices. If the
law of the family is invariant under permutations, then all tuples of distinct indices have the same
mean, and the other tuples are a fraction of order `k² / N`. So the mean of the product of the
averages is the mean of the product at `k` distinct indices, up to `O(1 / N)`.

## Main results

* `ProbabilityTheory.norm_integral_average_tuples_sub_le`: the bound for a bounded function of
  `k` points, with values in a normed space.
* `ProbabilityTheory.norm_integral_prod_average_sub_le`: the bound for a product of `k` functions.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

/-- **Averages over tuples of an exchangeable family.** Let the law of the finite family `(X i)` be
invariant under permutations, and let `F` be a function of `k = |J|` points, bounded by `C`. The
mean of the average of `F` over all `N ^ k` choices of `k` members of the family is the mean of `F`
at `k` distinct members, up to `2 C k (k - 1) / N`. In other words, sampling with and without
replacement from an exchangeable family nearly agree. -/
theorem norm_integral_average_tuples_sub_le {Ω ι J Y E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype J] [DecidableEq J] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → Y} (hX : AEMeasurable X P)
    (hexch : ∀ π : Equiv.Perm ι, P.map (fun ω i => X ω (π i)) = P.map X) {F : (J → Y) → E}
    (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C) (e : J ↪ ι) :
    ‖∫ ω, ((Fintype.card ι : ℝ)⁻¹ ^ Fintype.card J) • ∑ u : J → ι, F (fun j => X ω (u j)) ∂P -
        ∫ ω, F (fun j => X ω (e j)) ∂P‖ ≤
      2 * C * (Fintype.card J * (Fintype.card J - 1) / Fintype.card ι) := by
  have hm (u : J → ι) : StronglyMeasurable fun x : ι → Y => F fun j => x (u j) :=
    hF.comp_measurable (by fun_prop)
  have hmean (u : J → ι) : ‖∫ ω, F (fun j => X ω (u j)) ∂P‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ fun ω => hC _)
  have key := Fintype.norm_inv_pow_smul_sum_sub_le (fun u : J → ι => ∫ ω, F (fun j => X ω (u j)) ∂P)
    hmean (hmean e) (fun u hu => by
      obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair e u e.injective hu
      have hXπ : AEMeasurable (fun ω i => X ω (π i)) P :=
        (by fun_prop : Measurable fun (x : ι → Y) i => x (π i)).comp_aemeasurable hX
      have h1 := congrArg (fun ν => ∫ x, F (fun j => x (e j)) ∂ν) (hexch π)
      rw [integral_map hXπ (hm e).aestronglyMeasurable,
        integral_map hX (hm e).aestronglyMeasurable] at h1
      simpa only [hπ] using h1) (Fintype.card_le_of_embedding e)
  have hi (u : J → ι) : Integrable (fun ω => F fun j => X ω (u j)) P :=
    .of_bound ((hm u).aestronglyMeasurable.comp_aemeasurable hX) C (ae_of_all _ fun ω => hC _)
  rwa [integral_smul, integral_finsetSum _ fun u _ => hi u]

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
  have hF : StronglyMeasurable fun y : J → Y => ∏ j, h j (y j) :=
    (Finset.measurable_prod _ fun j _ => (hh j).comp (measurable_pi_apply j)).stronglyMeasurable
  have hC (y : J → Y) : ‖∏ j, h j (y j)‖ ≤ C ^ Fintype.card J := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hb j _).trans_eq (by simp)
  refine le_of_eq_of_le ?_ (norm_integral_average_tuples_sub_le hX.aemeasurable hexch hF hC e)
  congr! 4 with ω
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_univ_sum,
    Fintype.piFinset_univ, RCLike.real_smul_eq_coe_mul]
  push_cast
  rfl

end ProbabilityTheory
