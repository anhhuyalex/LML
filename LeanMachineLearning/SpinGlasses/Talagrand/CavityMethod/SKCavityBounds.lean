/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBridge
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityEndpoint
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityInterpolation

/-!
# Uniform covariance bounds for the cavity replica derivative

These bounds are independent of the old-pair disorder. They make the conditional
Gaussian derivative eligible for dominated differentiation over that disorder.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The covariance kernel appearing in the cavity derivative has a uniform
bound when the scalar variance parameter belongs to `[0,1]`. -/
theorem abs_sk_cavity_covariance_le (N : ℕ) (β q : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (a b : Fin (N + 1) → ℤˣ) :
    |β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      (q - (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (b i.castSucc : ℝ)))| ≤ 2 * β ^ 2 := by
  have ha : |(a (Fin.last N) : ℝ)| = 1 := abs_unit_intCast (a (Fin.last N))
  have hb : |(b (Fin.last N) : ℝ)| = 1 := abs_unit_intCast (b (Fin.last N))
  have hqabs : |q| ≤ 1 := by simpa [abs_of_nonneg hq.1] using hq.2
  have hdiff : |q - (N + 1 : ℝ)⁻¹ *
      ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (b i.castSucc : ℝ))| ≤ 2 := by
    calc
      _ ≤ |q| + |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (b i.castSucc : ℝ))| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hqabs
        (abs_inv_mul_units_dotProduct_le_one (by simp) (fun i : Fin N => a i.castSucc)
          (fun i : Fin N => b i.castSucc))
      _ = 2 := by ring
  simpa only [abs_mul, abs_pow, sq_abs, ha, hb, mul_one] using
    (mul_le_mul_of_nonneg_left hdiff (sq_nonneg β)).trans_eq (mul_comm _ _)

/-- The number of strictly ordered pairs of replicas is `n.choose 2`. -/
theorem card_filter_lt_fin_prod (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card = n.choose 2 := by
  rw [← TauCeti.card_finStrictUpper n, Fintype.card_subtype]

/-- The book's three families of replica pairs (`ℓ < ℓ' ≤ n`, `ℓ ≤ n` against `n + 1`, and
`n + 1` against `n + 2`), weighted `1`, `-n`, `n (n + 1) / 2`, carry in total
`n (n - 1) / 2 + n² + n (n + 1) / 2 = 2 n²` terms. Hence a uniform bound `c` on the kernel
bounds the combination by `2 n² c`; this is `abs_replicaPairCombination_le` for `R = Fin n`. -/
theorem abs_replica_pair_sum_le {α : Type*} (n : ℕ) (K : α → α → ℝ) (c : ℝ)
    (hK : ∀ a b, |K a b| ≤ c) (τ : Option (Option (Fin n)) → α) :
    |(∑ p : Fin n × Fin n with p.1 < p.2, K (τ (some (some p.1))) (τ (some (some p.2)))) -
        (n : ℝ) * ∑ r : Fin n, K (τ (some (some r))) (τ (some none)) +
        (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none)| ≤ 2 * (n : ℝ) ^ 2 * c := by
  have h := MeasureTheory.abs_replicaPairCombination_le (R := Fin n) hK τ
  simpa only [MeasureTheory.replicaPairCombination_fin, Fintype.card_fin] using h

/-- The book's combination of the three replica families is unchanged when the kernel is shifted
by a constant, because the weights `C(n,2)`, `-n²` and `C(n+1,2)` add up to zero. -/
theorem replicaPairCombination_add_const {α : Type*} (n : ℕ) (K : α → α → ℝ) (κ : ℝ)
    (τ : Option (Option (Fin n)) → α) :
    MeasureTheory.replicaPairCombination (fun a b => K a b + κ) τ =
      MeasureTheory.replicaPairCombination K τ := by
  rw [MeasureTheory.replicaPairCombination_fin, MeasureTheory.replicaPairCombination_fin]
  simp only [Finset.sum_add_distrib, Finset.sum_const, card_filter_lt_fin_prod, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_choose_two]
  ring

/-- **Absolute value of the angle combination.** If a kernel `U` is minus a kernel `Kf` plus a
constant, the angle form `2 ∑_{ℓ<ℓ'} U - 2n ∑_ℓ U + n (n + 1) U` of the replica combination is
bounded by twice the same combination of `|Kf|`. -/
theorem abs_two_sum_lt_combination_le {α : Type*} (n : ℕ) (U Kf : α → α → ℝ) (κ : ℝ)
    (hU : ∀ a b, U a b = -Kf a b + κ) (τ : Option (Option (Fin n)) → α) :
    |2 * (∑ p : Fin n × Fin n with p.1 < p.2, U (τ (some (some p.1))) (τ (some (some p.2)))) -
        2 * (n : ℝ) * ∑ r : Fin n, U (τ (some (some r))) (τ (some none)) +
        (n : ℝ) * ((n : ℝ) + 1) * U (τ (some none)) (τ none)| ≤
      2 * ((∑ p : Fin n × Fin n with p.1 < p.2,
            |Kf (τ (some (some p.1))) (τ (some (some p.2)))|) +
        (n : ℝ) * ∑ r : Fin n, |Kf (τ (some (some r))) (τ (some none))| +
        (n : ℝ) * ((n : ℝ) + 1) / 2 * |Kf (τ (some none)) (τ none)|) := by
  have hshift := replicaPairCombination_add_const n (fun a b => -Kf a b) κ τ
  rw [MeasureTheory.replicaPairCombination_fin, MeasureTheory.replicaPairCombination_fin] at hshift
  have heq : 2 * (∑ p : Fin n × Fin n with p.1 < p.2,
          U (τ (some (some p.1))) (τ (some (some p.2)))) -
        2 * (n : ℝ) * ∑ r : Fin n, U (τ (some (some r))) (τ (some none)) +
        (n : ℝ) * ((n : ℝ) + 1) * U (τ (some none)) (τ none) =
      2 * ((∑ p : Fin n × Fin n with p.1 < p.2, -Kf (τ (some (some p.1))) (τ (some (some p.2)))) -
        (n : ℝ) * ∑ r : Fin n, -Kf (τ (some (some r))) (τ (some none)) +
        (n : ℝ) * ((n : ℝ) + 1) / 2 * -Kf (τ (some none)) (τ none)) := by
    rw [← hshift]
    simp only [hU]
    ring
  rw [heq, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  simp only [Finset.sum_neg_distrib, mul_neg]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ |-(∑ p : Fin n × Fin n with p.1 < p.2, Kf (τ (some (some p.1))) (τ (some (some p.2))))| +
        |(n : ℝ) * ∑ r : Fin n, Kf (τ (some (some r))) (τ (some none))| +
        |(n : ℝ) * ((n : ℝ) + 1) / 2 * Kf (τ (some none)) (τ none)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
        · simp only [abs_neg, abs_mul, abs_of_nonneg hn]
          exact le_rfl
        · rw [abs_neg]
    _ ≤ _ := by
        have hc : |(n : ℝ) * ((n : ℝ) + 1) / 2| = (n : ℝ) * ((n : ℝ) + 1) / 2 :=
          abs_of_nonneg (by positivity)
        rw [abs_neg, abs_mul, abs_of_nonneg hn]
        rw [abs_mul, hc]
        exact add_le_add (add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hn)) le_rfl

/-- The cavity covariance has a constant diagonal, including at `N = 0`.
This is the exact hypothesis for `replica_covariance_combination_cancel_diagonal`. -/
theorem sk_cavity_covariance_diagonal (N : ℕ) (β q : ℝ)
    (a : Fin (N + 1) → ℤˣ) :
    β ^ 2 * (a (Fin.last N) : ℝ) * (a (Fin.last N) : ℝ) *
      (q - (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (a i.castSucc : ℝ))) =
    β ^ 2 * (q - (N : ℝ) / (N + 1 : ℝ)) := by
  rw [sk_cavity_self_overlap]
  have hs : (a (Fin.last N) : ℝ) ^ 2 = 1 := Int.cast_units_sq _
  calc
    _ = β ^ 2 * (a (Fin.last N) : ℝ) ^ 2 *
        (q - (N : ℝ) / (N + 1 : ℝ)) := by ring
    _ = _ := by rw [hs, mul_one]

/-- The cavity covariance is symmetric in its two spin configurations. -/
theorem sk_cavity_covariance_symmetric (N : ℕ) (β q : ℝ)
    (a b : Fin (N + 1) → ℤˣ) :
    β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      (q - (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (b i.castSucc : ℝ))) =
    β ^ 2 * (b (Fin.last N) : ℝ) * (a (Fin.last N) : ℝ) *
      (q - (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (b i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (a i.castSucc : ℝ))) := by
  rw [dotProduct_comm]
  ring

/-- Reversing the cavity covariance puts the overlap in Talagrand's
`R⁻ - q` convention. -/
theorem neg_sk_cavity_covariance (N : ℕ) (β q : ℝ)
    (a b : Fin (N + 1) → ℤˣ) :
    -(β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      (q - (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (b i.castSucc : ℝ)))) =
    β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (b i.castSucc : ℝ)) - q) := by
  ring

/-- The cavity kernel `β² ε ε' (R⁻ - q)` in the book's orientation is uniformly bounded. -/
theorem abs_sk_cavity_kernel_le (N : ℕ) (β q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (a b : Fin (N + 1) → ℤˣ) :
    |β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (b i.castSucc : ℝ)) - q)| ≤ 2 * β ^ 2 := by
  have h := abs_sk_cavity_covariance_le N β q hq a b
  rwa [← abs_neg, neg_sk_cavity_covariance] at h

/-- The kernel with the full overlap `R` differs from the one with the truncated overlap `R⁻` by
the constant `β² / (N + 1)`, since `ε² = 1`. -/
theorem sk_cavity_kernel_full_eq (N : ℕ) (β q : ℝ) (a b : Fin (N + 1) → ℤˣ) :
    β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (b i : ℝ)) - q) =
    β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (b i.castSucc : ℝ)) - q) + β ^ 2 / (N + 1 : ℝ) := by
  rw [sk_overlap_succ_eq_cavity]
  have ha : (a (Fin.last N) : ℝ) ^ 2 = 1 := Int.cast_units_sq _
  have hb : (b (Fin.last N) : ℝ) ^ 2 = 1 := Int.cast_units_sq _
  have : β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      ((N + 1 : ℝ)⁻¹ * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ)) =
      β ^ 2 / (N + 1 : ℝ) := by
    field_simp
    rw [ha, hb]; ring
  linear_combination this

/-- The absolute value of the full-overlap kernel is `β²` times the overlap deviation, since the
last spins have absolute value one. -/
theorem abs_sk_cavity_kernel_full (N : ℕ) (β q : ℝ) (a b : Fin (N + 1) → ℤˣ) :
    |β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (b i : ℝ)) - q)| =
    β ^ 2 * |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (b i : ℝ)) - q| := by
  simp only [abs_mul, abs_unit_intCast, abs_pow, sq_abs, mul_one]

end SpinGlasses
