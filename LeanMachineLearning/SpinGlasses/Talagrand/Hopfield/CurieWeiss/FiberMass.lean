/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Pressure
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinomialEntropy
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.SpinCounts

/-!
# The large deviation limit of one fibre of the Curie--Weiss model

The Gibbs weight of the fibre `{∑ σ i = 2 j - N}` of configurations with `j` plus spins is
`C(N, j) exp (c k² + h k)` with `k = 2 j - N`. Along any family of finite spin types and fibres
whose magnetization per spin `(2 j - N) / N` tends to `m`, its exponential growth rate is
`φ m = β m² / 2 + h m + binEntropy ((1 + m) / 2)`, and the Gibbs probability of the fibre has rate
`φ m - sup φ`. This is Theorem 1, (1.8), of Krzakala and Zdeborova, Chapter 1, and the
fibre form of the pressure limit (Talagrand, Section 4.1, (4.7)).

## Main declarations

* `SpinGlasses.sum_ite_eq_exp_sq_add_eq_choose_mul`: the weight of a fibre is
  `C(N, j) exp (c k² + h k)`; it is positive by `SpinGlasses.sum_ite_eq_exp_sq_add_pos`.
* `SpinGlasses.tendsto_inv_card_mul_log_sum_ite_eq`: the fibre weight has rate `φ m`.
* `SpinGlasses.tendsto_inv_card_mul_log_sum_ite_eq_div`: the fibre probability has rate
  `φ m - sup_{[-1, 1]} φ`.
-/

@[expose] public section

open Finset Filter Topology Set

namespace SpinGlasses

/-- **Weight of a fibre of the magnetization**: the sum of `exp (c M² + h M)` over the
configurations with total spin `M = 2 j - N` is `C(N, j) exp (c k² + h k)` for `k = 2 j - N`. -/
theorem sum_ite_eq_exp_sq_add_eq_choose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (c h : ℝ)
    {j : ℕ} (hj : j ≤ Fintype.card ι) :
    ∑ σ : ι → ℤˣ, (if ∑ i, ((σ i : ℤ)) = 2 * (j : ℤ) - Fintype.card ι then
        Real.exp (c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) else 0) =
      (Fintype.card ι).choose j * Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 +
        h * (2 * (j : ℝ) - Fintype.card ι)) := by
  have key := sum_apply_sum_spins (ι := ι) fun k : ℤ =>
    if k = 2 * (j : ℤ) - Fintype.card ι then Real.exp (c * (k : ℝ) ^ 2 + h * (k : ℝ)) else 0
  have hL : ∀ σ : ι → ℤˣ, (if ∑ i, ((σ i : ℤ)) = 2 * (j : ℤ) - Fintype.card ι then
      Real.exp (c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) else 0) =
      (fun k : ℤ => if k = 2 * (j : ℤ) - Fintype.card ι then
        Real.exp (c * (k : ℝ) ^ 2 + h * (k : ℝ)) else 0) (∑ i, ((σ i : ℤ))) := fun σ => by
    simp only [Int.cast_sum]
  rw [Finset.sum_congr rfl fun σ _ => hL σ, key, Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    have : ¬ (2 * (j' : ℤ) - Fintype.card ι = 2 * (j : ℤ) - Fintype.card ι) := by omega
    simp [this]
  · intro hj'
    exact absurd (mem_range.2 (Nat.lt_succ_of_le hj)) hj'

/-- The weight of a fibre of the magnetization is positive. -/
theorem sum_ite_eq_exp_sq_add_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (c h : ℝ) {j : ℕ}
    (hj : j ≤ Fintype.card ι) :
    0 < ∑ σ : ι → ℤˣ, (if ∑ i, ((σ i : ℤ)) = 2 * (j : ℤ) - Fintype.card ι then
      Real.exp (c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) else 0) := by
  rw [sum_ite_eq_exp_sq_add_eq_choose_mul _ _ hj]
  exact mul_pos (Nat.cast_pos.2 (Nat.choose_pos hj)) (Real.exp_pos _)

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

/-- **The fibre weight has exponential growth rate `φ m`** (Krzakala--Zdeborova, Theorem 1,
(1.8), in its unnormalized form). If `j n ≤ N n` and the magnetization per spin
`(2 j n - N n) / N n` tends to `m` while the number of spins `N n` tends to infinity, then
`N n⁻¹ log (weight of the fibre) → β m² / 2 + h m + binEntropy ((1 + m) / 2)`. -/
theorem tendsto_inv_card_mul_log_sum_ite_eq
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h : ℝ) {j : κ → ℕ}
    (hj : ∀ n, j n ≤ Fintype.card (ι n)) {m : ℝ}
    (hm : Tendsto (fun n => (2 * (j n : ℝ) - Fintype.card (ι n)) / Fintype.card (ι n)) l (𝓝 m)) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * Real.log (∑ σ : ι n → ℤˣ,
        if ∑ i, ((σ i : ℤ)) = 2 * (j n : ℤ) - Fintype.card (ι n) then
          Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h * ∑ i, ((σ i : ℤ) : ℝ)) else 0)) l
      (𝓝 (β * m ^ 2 / 2 + h * m + Real.binEntropy ((1 + m) / 2))) := by
  have hfrac : Tendsto (fun n => (j n : ℝ) / Fintype.card (ι n)) l (𝓝 ((1 + m) / 2)) := by
    refine ((hm.const_add 1).div_const 2).congr' ?_
    filter_upwards [hcard.eventually (eventually_gt_atTop 0)] with n hn
    have hNr : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
    ring
  have h := (((hm.pow 2).const_mul (β / 2)).add (hm.const_mul h)).add
    (Nat.tendsto_log_choose_div hcard hj hfrac)
  rw [div_mul_eq_mul_div] at h
  refine h.congr' ?_
  filter_upwards [hcard.eventually (eventually_gt_atTop 0)] with n hn
  have hNr : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [sum_ite_eq_exp_sq_add_eq_choose_mul _ _ (hj n),
    Real.log_mul (Nat.cast_ne_zero.2 (Nat.choose_pos (hj n)).ne') (Real.exp_pos _).ne',
    Real.log_exp]
  field_simp
  ring

/-- **The large deviation limit of one fibre** (Krzakala--Zdeborova, Theorem 1, (1.8)): under the
hypotheses of `tendsto_inv_card_mul_log_sum_ite_eq`, the Gibbs probability of the fibre
`{∑ σ i = 2 j n - N n}` satisfies
`N n⁻¹ log (probability) → φ m - sup_{[-1, 1]} φ`. -/
theorem tendsto_inv_card_mul_log_sum_ite_eq_div
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h : ℝ) {j : κ → ℕ}
    (hj : ∀ n, j n ≤ Fintype.card (ι n)) {m : ℝ}
    (hm : Tendsto (fun n => (2 * (j n : ℝ) - Fintype.card (ι n)) / Fintype.card (ι n)) l (𝓝 m)) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * Real.log ((∑ σ : ι n → ℤˣ,
        if ∑ i, ((σ i : ℤ)) = 2 * (j n : ℤ) - Fintype.card (ι n) then
          Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h * ∑ i, ((σ i : ℤ) : ℝ)) else 0) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)))) l
      (𝓝 (β * m ^ 2 / 2 + h * m + Real.binEntropy ((1 + m) / 2) -
        sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) ''
          Icc (-1 : ℝ) 1))) := by
  have h1 := tendsto_inv_card_mul_log_sum_ite_eq hcard β h hj hm
  have h2 := tendsto_inv_card_mul_log_sum_exp_sq_add hcard β h
  refine (h1.sub h2).congr fun n => ?_
  have hZ : 0 < ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) *
      (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [Real.log_div (sum_ite_eq_exp_sq_add_pos _ _ (hj n)).ne' hZ.ne', mul_sub]

end SpinGlasses
