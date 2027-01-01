/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Bernstein's moment condition and the entropy of exponentials

Bernstein's moment condition for a nonnegative variable `V` is `𝔼 V ^ q ≤ q! v c ^ (q - 2) / 2` for
all integers `q ≥ 2`. The entropy method needs the mean of `G (t V)` for the function
`G u = u exp u - exp u + 1`. The power series of `G` gives the bound `v t ^ 2 / (2 (1 - c t) ^ 2)`.

## Main results

* `Real.hasSum_mul_exp_sub_exp_add_one`: the power series of `G`.
* `Real.mul_exp_sub_exp_add_one_le_of_abs_le`: `G a ≤ G b` for `|a| ≤ b`.
* `ProbabilityTheory.sum_lintegral_mul_exp_sub_exp_add_one_le`: the bound for the mean of `G (t V)`.
* `ProbabilityTheory.integrable_exp_mul_of_moment_le`: exponential moments.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 2.8 and Exercise 12.5.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal NNReal Nat

/-- The power series of `u exp u - exp u + 1`. -/
theorem Real.hasSum_mul_exp_sub_exp_add_one (u : ℝ) :
    HasSum (fun k : ℕ ↦ (k + 1) * u ^ (k + 2) / (k + 2)!) (u * exp u - exp u + 1) := by
  have h1 : HasSum (fun n : ℕ ↦ u ^ n / n !) (exp u) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  have h3 := (hasSum_nat_add_iff' 1).2 ((h1.mul_left u).sub h2)
  convert h3 using 1
  · ext k
    have hf : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ (k + 1)]
    push_cast
    field_simp
    ring
  · simp
    ring

/-- The function `u exp u - exp u + 1` is nonnegative. -/
theorem Real.mul_exp_sub_exp_add_one_nonneg (u : ℝ) : 0 ≤ u * exp u - exp u + 1 := by
  have h := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg u) (exp_pos u).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

/-- The function `u exp u - exp u + 1` is at most its value at any bound for `|u|`. -/
theorem Real.mul_exp_sub_exp_add_one_le_of_abs_le {a b : ℝ} (hab : |a| ≤ b) :
    a * exp a - exp a + 1 ≤ b * exp b - exp b + 1 := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_mul_exp_sub_exp_add_one a)
    (hasSum_mul_exp_sub_exp_add_one b)
  have h := (le_abs_self (a ^ (k + 2))).trans_eq (abs_pow a _)
  have h2 := h.trans (pow_le_pow_left₀ (abs_nonneg a) hab (k + 2))
  gcongr

namespace ProbabilityTheory

section Moment

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {P : ∀ i, Measure (α i)}
  {V : ∀ i, α i → ℝ} {v c : ℝ≥0} {s : Finset ι} {t : ℝ}

/-- **Bernstein's moment condition and entropy.** For nonnegative functions `V i` let
`∑ i, 𝔼 (V i) ^ q ≤ q! v c ^ (q - 2) / 2` for all `q ≥ 2`. Then
`∑ i, 𝔼 (t V i exp (t V i) - exp (t V i) + 1) ≤ v t ^ 2 / (2 (1 - c t) ^ 2)` for `0 ≤ t < 1 / c`. -/
theorem sum_lintegral_mul_exp_sub_exp_add_one_le (hV : ∀ i ∈ s, AEMeasurable (V i) (P i))
    (hV0 : ∀ i ∈ s, 0 ≤ᵐ[P i] V i)
    (hq : ∀ q : ℕ, 2 ≤ q → ∑ i ∈ s, ∫⁻ y, ENNReal.ofReal (V i y ^ q) ∂P i ≤
      ENNReal.ofReal (q ! * v * c ^ (q - 2) / 2)) (ht : 0 ≤ t) (hct : c * t < 1) :
    ∑ i ∈ s, ∫⁻ y, ENNReal.ofReal (t * V i y * exp (t * V i y) - exp (t * V i y) + 1) ∂P i ≤
      ENNReal.ofReal (v * t ^ 2 / (2 * (1 - c * t) ^ 2)) := by
  have hterm (i : ι) (hi : i ∈ s) :
      ∫⁻ y, ENNReal.ofReal (t * V i y * exp (t * V i y) - exp (t * V i y) + 1) ∂P i =
        ∑' k : ℕ, ENNReal.ofReal ((k + 1) * t ^ (k + 2) / (k + 2)!) *
          ∫⁻ y, ENNReal.ofReal (V i y ^ (k + 2)) ∂P i := by
    have hm := hV i hi
    simp_rw [← lintegral_const_mul'' _ (hm.pow_const _).ennreal_ofReal]
    rw [← lintegral_tsum fun k ↦ ((hm.pow_const _).ennreal_ofReal.const_mul _)]
    refine lintegral_congr_ae ((hV0 i hi).mono fun y hy ↦ ?_)
    have hy : 0 ≤ V i y := hy
    have h := Real.hasSum_mul_exp_sub_exp_add_one (t * V i y)
    dsimp only
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) h.summable]
    refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
    ring_nf
  have hg : HasSum (fun k : ℕ ↦ (k + 1) * t ^ (k + 2) / (k + 2)! *
      ((k + 2)! * v * c ^ k / 2)) (v * t ^ 2 / (2 * (1 - c * t) ^ 2)) := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := c * t)
      (by rwa [Real.norm_of_nonneg (by positivity)])).mul_left (v * t ^ 2 / 2)
    convert h using 1
    · ext k
      have hf : ((k + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [Nat.choose_one_right]
      push_cast
      field_simp
      ring
    · rw [div_mul_div_comm, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable,
    ← hg.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hg.summable]
  refine tsum_le_tsum fun k ↦ ?_
  rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity)]
  gcongr
  simpa using hq (k + 2) (by omega)

/-- A nonnegative function with Bernstein's moment condition has the exponential moments of the
orders `t < 1 / c`. -/
theorem integrable_exp_mul_of_moment_le {i : ι} [IsFiniteMeasure (P i)]
    (hV : AEMeasurable (V i) (P i)) (hV0 : 0 ≤ᵐ[P i] V i)
    (hq : ∀ q : ℕ, 2 ≤ q → ∫⁻ y, ENNReal.ofReal (V i y ^ q) ∂P i ≤
      ENNReal.ofReal (q ! * v * c ^ (q - 2) / 2)) (ht : 0 ≤ t) (hct : c * t < 1) :
    Integrable (fun y ↦ exp (t * V i y)) (P i) := by
  have h := sum_lintegral_mul_exp_sub_exp_add_one_le (s := {i}) (by simpa using hV)
    (by simpa using hV0) (by simpa using hq) ht hct
  rw [Finset.sum_singleton] at h
  have hI : Integrable (fun y ↦ t * V i y * exp (t * V i y) - exp (t * V i y) + 1) (P i) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun y ↦ mul_exp_sub_exp_add_one_nonneg _)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine (hI.add (integrable_const (exp 2))).mono' (by fun_prop) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, Pi.add_apply]
  rcases le_total (t * V i y) 2 with h2 | h2
  · linarith [mul_exp_sub_exp_add_one_nonneg (t * V i y), exp_le_exp.2 h2]
  · nlinarith [exp_pos (t * V i y), exp_pos 2]

end Moment

end ProbabilityTheory
