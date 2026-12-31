/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ProductHalfspaceMassLowerTail
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TruncatedLogPartitionConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct

/-!
# Concentration of a truncated log-partition function over a product measure

Consider `X = log (max b (∫ W σ ∏ j, w j (n ^ (-1/2) σ ⬝ᵥ x j)))`, where `σ` has `n` independent
coordinates with bounded densities and with Gaussian tails, `b ≥ exp (-κ n)`, and the rows `x j`
have independent coordinates with mean `0`. The functions `w j` have values in `[0, 1]` and are
equal to `1` on `[τ, ∞)`, for example the indicators of half-lines. For at most `α n` rows, `X / n`
is close to its mean. The laws of the entries of the rows are arbitrary, and nothing is assumed
about the continuity of the `w j`.

## Main results

* `ProbabilityTheory.exists_forall_measureReal_abs_log_max_prod_pi_sub_integral_le_of_moments`: for
  variance `1` and bounded third absolute moments, a deviation of `η n` has a small probability.
* `ProbabilityTheory.exists_forall_measureReal_abs_log_max_prod_pi_sub_integral_le_exp_of_
  hasSubgaussianMGF`: for sub-Gaussian entries, a deviation of `η n` has a probability of at most
  `2 exp (-c n)`.
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace ProbabilityTheory

/-- **Concentration of a truncated log-partition function, for entries with three moments.** The
coordinates of `σ` are independent with densities of at most `D` and with `E exp (s σ_i ^ 2) ≤ C`.
The coordinates of the at most `α n` rows are independent with mean `0`, variance `1` and third
absolute moments at most `m`. For all large `n`, the logarithm of the partition function, truncated
at a `b ≥ exp (-κ n)`, differs from its mean by at least `η n` with a probability of at most `p`.
The bound for `n` does not depend on the laws. -/
theorem exists_forall_measureReal_abs_log_max_prod_pi_sub_integral_le_of_moments {s η p : ℝ}
    (C : ℝ) (D : ℝ≥0) (τ m κ α : ℝ) (hs : 0 < s) (hη : 0 < η) (hp : 0 < p) :
    ∃ n₀ : ℕ, ∀ {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {π : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (π i)] {μ : J → ι → Measure ℝ}
      [∀ j i, IsProbabilityMeasure (μ j i)] {b : ℝ} {W : (ι → ℝ) → ℝ} {w : J → ℝ → ℝ}
      {X : (J → ι → ℝ) → ℝ}, n₀ ≤ Fintype.card ι → (Fintype.card J : ℝ) ≤ α * Fintype.card ι →
      (∀ i, π i ≤ D • volume) → (∀ i, Integrable (fun x => Real.exp (s * x ^ 2)) (π i)) →
      (∀ i, ∫ x, Real.exp (s * x ^ 2) ∂π i ≤ C) →
      0 < b → b ≤ 1 → -Real.log b ≤ κ * Fintype.card ι →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) →
      (∀ j, Measurable (w j)) → (∀ j x, 0 ≤ w j x) → (∀ j x, w j x ≤ 1) →
      (∀ j x, τ ≤ x → w j x = 1) → Measurable W → (∀ σ, 0 ≤ W σ) → (∀ σ, W σ ≤ 1) →
      (∀ x, X x = Real.log (max b
        (∫ σ, W σ * ∏ j, w j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)) ∂Measure.pi π))) →
      (Measure.pi fun j => Measure.pi (μ j)).real {x | η * Fintype.card ι ≤
        |X x - ∫ y, X y ∂Measure.pi fun j => Measure.pi (μ j)|} ≤ p := by
  obtain ⟨K, hK1, hK⟩ := exists_forall_measureReal_halfspace_pi_le_rpow C D τ m κ hs
  obtain ⟨n₀, h⟩ := exists_forall_measureReal_abs_log_max_sub_integral_le_of_tail κ α
    (one_pos.trans_le hK1) (by norm_num : (1 : ℝ) < 3 / 2) hη hp
  refine ⟨n₀, ?_⟩
  intro ι _ J _ π _ μ _ b W w X hn hJ hD hi hC hb hb1 hbκ hμ hμ1 hμ2 hμ3
  exact h (u := fun _ σ y => (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ y)) hn hJ
    (fun _ => (measurable_fst.dotProduct measurable_snd).const_mul _) hb hb1 hbκ
    fun j G _ hG => hK hD hi hC hb hbκ hG (hμ j) (hμ1 j) (hμ2 j) (hμ3 j)

/-- **Exponential concentration of a truncated log-partition function, for sub-Gaussian entries.**
The coordinates of `σ` are independent with densities of at most `D` and with `E exp (s σ_i ^ 2) ≤
C`. The coordinates of the at most `α n` rows are independent and sub-Gaussian with variance proxy
`V`, with second moments at least `v > 0`, for example random signs. The logarithm of the partition
function, truncated at a `b ≥ exp (-κ n)`, differs from its mean by at least `η n` with a
probability of at most `2 exp (-c n)`. The number `c > 0` does not depend on the laws. -/
theorem exists_forall_measureReal_abs_log_max_prod_pi_sub_integral_le_exp_of_hasSubgaussianMGF
    {s v κ η : ℝ} (C : ℝ) (D V : ℝ≥0) (τ α : ℝ) (hs : 0 < s) (hv : 0 < v) (hκ : 0 ≤ κ)
    (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {π : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (π i)] {μ : J → ι → Measure ℝ}
      [∀ j i, IsProbabilityMeasure (μ j i)] {b : ℝ} {W : (ι → ℝ) → ℝ} {w : J → ℝ → ℝ}
      {X : (J → ι → ℝ) → ℝ}, (Fintype.card J : ℝ) ≤ α * Fintype.card ι →
      (∀ i, π i ≤ D • volume) → (∀ i, Integrable (fun x => Real.exp (s * x ^ 2)) (π i)) →
      (∀ i, ∫ x, Real.exp (s * x ^ 2) ∂π i ≤ C) →
      0 < b → b ≤ 1 → -Real.log b ≤ κ * Fintype.card ι →
      (∀ j i, HasSubgaussianMGF id V (μ j i)) →
      (∀ j i, v ≤ ∫ x, x ^ 2 ∂μ j i) →
      (∀ j, Measurable (w j)) → (∀ j x, 0 ≤ w j x) → (∀ j x, w j x ≤ 1) →
      (∀ j x, τ ≤ x → w j x = 1) → Measurable W → (∀ σ, 0 ≤ W σ) → (∀ σ, W σ ≤ 1) →
      (∀ x, X x = Real.log (max b
        (∫ σ, W σ * ∏ j, w j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)) ∂Measure.pi π))) →
      (Measure.pi fun j => Measure.pi (μ j)).real {x | η * Fintype.card ι ≤
        |X x - ∫ y, X y ∂Measure.pi fun j => Measure.pi (μ j)|} ≤
          2 * Real.exp (-(c * Fintype.card ι)) := by
  obtain ⟨K, hK1, hK⟩ :=
    exists_forall_measureReal_halfspace_pi_le_exp_of_hasSubgaussianMGF C D V τ κ hs hv
  obtain ⟨c, hc, h⟩ := exists_forall_measureReal_abs_log_max_sub_integral_le_exp_of_tail α hK1 hκ hη
  refine ⟨c, hc, ?_⟩
  intro ι _ J _ π _ μ _ b W w X hJ hD hi hC hb hb1 hbκ hμ hμ2
  exact h (u := fun _ σ y => (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ y)) hJ
    (fun _ => (measurable_fst.dotProduct measurable_snd).const_mul _) hb hb1 hbκ
    fun j G _ hG => hK hD hi hC hb hbκ hG (hμ j) (hμ2 j)

end ProbabilityTheory
