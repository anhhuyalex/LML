/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.HalfspaceFactorReplacementTail
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ProductHalfspaceMassLowerTail
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct

/-!
# Replacement of the factors of a partition function over a product measure

Consider the partition function `∫ W σ ∏ j, w j (n ^ (-1/2) σ ⬝ᵥ x j)`, where `σ` has `n`
independent coordinates with bounded densities and with Gaussian tails, for example a Gaussian
vector, and where the rows `x j` have independent coordinates with mean `0`, variance `1` and
bounded third absolute moments. The weight `W` has values in `[0, 1]`, for example the indicator of
a spherical shell. If the functions `w j` are replaced by smaller functions that are equal to `1` on
`[τ, ∞)` and that differ from `w j` by at most a small `ε`, then the mean of the logarithm changes
little for every row, provided that the logarithm is truncated at `exp (-κ n)`. The laws of the
entries are arbitrary, and the coordinates of `σ` are not bounded.

## Main results

* `ProbabilityTheory.exists_forall_integral_log_max_sub_log_max_prod_pi_le_of_moments`: the bound.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), for Gaussian reference measures and hard constraints.
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace ProbabilityTheory

/-- **The replacement of all factors, for a product reference measure.** Let the `n` coordinates of
`σ` be independent with densities of at most `D` and with `E exp (s σ_i ^ 2) ≤ C`. Let the
coordinates of the rows `x j` be independent with mean `0`, variance `1` and third absolute moments
at most `m`. For every `η > 0` there is an `ε > 0` such that, for all large `n`, the replacement of
functions `w j` by functions `w' j` with `1_[τ, ∞) ≤ w' j ≤ w j ≤ min 1 (w' j + ε)` changes the mean
of the logarithm of the partition function, truncated at some `b ≥ exp (-κ n)`, by at most `η` for
every row. The weight `W` is any measurable function with values in `[0, 1]`. The laws of all the
coordinates may differ, and the bounds for `ε` and `n` do not depend on them. -/
theorem exists_forall_integral_log_max_sub_log_max_prod_pi_le_of_moments {s η : ℝ} (C : ℝ)
    (D : ℝ≥0) (τ m κ : ℝ) (hs : 0 < s) (hη : 0 < η) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {π : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (π i)] {μ : J → ι → Measure ℝ}
      [∀ j i, IsProbabilityMeasure (μ j i)] {b : ℝ} {W : (ι → ℝ) → ℝ} {w w' : J → ℝ → ℝ},
      n₀ ≤ Fintype.card ι →
      (∀ i, π i ≤ D • volume) → (∀ i, Integrable (fun x => Real.exp (s * x ^ 2)) (π i)) →
      (∀ i, ∫ x, Real.exp (s * x ^ 2) ∂π i ≤ C) →
      0 < b → b ≤ 1 → -Real.log b ≤ κ * Fintype.card ι →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) →
      (∀ j, Measurable (w j)) → (∀ j, Measurable (w' j)) → (∀ j x, 0 ≤ w' j x) →
      (∀ j x, w' j x ≤ w j x) → (∀ j x, w j x ≤ 1) → (∀ j x, τ ≤ x → w' j x = 1) →
      (∀ j x, w j x ≤ w' j x + ε) → Measurable W → (∀ σ, 0 ≤ W σ) → (∀ σ, W σ ≤ 1) →
      ∫ x, (Real.log (max b
          (∫ σ, W σ * ∏ j, w j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)) ∂Measure.pi π)) -
        Real.log (max b
          (∫ σ, W σ * ∏ j, w' j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)) ∂Measure.pi π)))
          ∂Measure.pi (fun j => Measure.pi (μ j)) ≤ Fintype.card J * η := by
  obtain ⟨K, hK1, hK⟩ := exists_forall_measureReal_halfspace_pi_le_rpow C D τ m κ hs
  obtain ⟨ε, hε, n₀, h⟩ := exists_forall_integral_log_max_sub_log_max_prod_le_of_tail κ
    (one_pos.trans_le hK1) (by norm_num : (1 : ℝ) < 3 / 2) hη
  refine ⟨ε, hε, n₀, ?_⟩
  intro ι _ J _ π _ μ _ b W w w' hn hD hi hC hb hb1 hbκ hμ hμ1 hμ2 hμ3
  exact h (u := fun _ σ y => (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ y)) hn
    (fun _ => (measurable_fst.dotProduct measurable_snd).const_mul _) hb hb1 hbκ
    fun j G _ hG => hK hD hi hC hb hbκ hG (hμ j) (hμ1 j) (hμ2 j) (hμ3 j)

end ProbabilityTheory
