/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ConstantSum
import LeanMachineLearning.SpinGlasses.MeanField
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Pressure
import LeanMachineLearning.ForMathlib.Order.Filter.Extr
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Bernoulli
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyQuadraticMax
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.GroupedBounds

/-!
# The variational ansatz for the Curie--Weiss model

The pairwise mean field bound of `SpinGlasses.MeanField` with constant interaction `β / (2 N)`,
constant field `h` (which already contains the factor `β`) and the same magnetization `m` at
every site (Krzakala--Zdeborová, Section 1.3, (1.15)--(1.17)).

The diagonal terms `σ i ^ 2 = 1` of `(∑ i, σ i) ^ 2` contribute `β (1 - m ^ 2) / (2 N)` to the
Gibbs functional per site, on top of `φ m = β m ^ 2 / 2 + h m + binEntropy ((1 + m) / 2)`.

* `SpinGlasses.integral_pi_bernoulliMeasure_sq_add_sum_spins`: the mean energy;
* `SpinGlasses.sq_add_binEntropy_add_le_inv_card_mul_log_sum_exp`: for every finite size,
  `φ m + β (1 - m ^ 2) / (2 N) ≤ N⁻¹ log Z_N`;
* `SpinGlasses.inv_card_mul_log_sum_exp_mem_Icc`: for `0 ≤ β`,
  `max φ ≤ N⁻¹ log Z_N ≤ max φ + log (N + 1) / N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The mean of `c M ^ 2 + h M`, `M` the total spin, when the spins are independent with the same
law `ℙ(σ i = 1) = p`; the magnetization is `2 p - 1`. -/
theorem integral_pi_bernoulliMeasure_sq_add_sum_spins (c h : ℝ) (p : unitInterval) :
    ∫ σ : ι → ℤˣ, (c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
        ∂Measure.pi (fun _ => Ber((1 : ℤˣ), -1, p)) =
      c * ((Fintype.card ι : ℝ) ^ 2 * (2 * (p : ℝ) - 1) ^ 2 +
          Fintype.card ι * (1 - (2 * (p : ℝ) - 1) ^ 2)) +
        h * (Fintype.card ι * (2 * (p : ℝ) - 1)) := by
  classical
  have key := integral_pi_bernoulliMeasure_pairwise (fun _ : ι => p) (fun _ _ => c) (fun _ => h)
  set m : ℝ := 2 * (p : ℝ) - 1
  have hsum : ∑ i : ι, ∑ j : ι, c * (if i = j then 1 else m * m) =
      c * ((Fintype.card ι : ℝ) ^ 2 * m ^ 2 + Fintype.card ι * (1 - m ^ 2)) := by
    have hsplit (i j : ι) : (if i = j then (1 : ℝ) else m * m) =
        m ^ 2 + if i = j then 1 - m ^ 2 else 0 := by
      split_ifs <;> ring
    simp only [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum, Fintype.sum_const_eq_card_mul, mul_left_comm] at key
  refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans key
  rw [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

/-- **The variational lower bound for the Curie--Weiss model**, at every finite size
(Krzakala--Zdeborová, (1.16)--(1.17), with the diagonal correction):
`φ m + β (1 - m ^ 2) / (2 N) ≤ N⁻¹ log Z_N`, for all real `β`, `h` and `m ∈ [-1, 1]`. -/
theorem sq_add_binEntropy_add_le_inv_card_mul_log_sum_exp (β h : ℝ) {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) (hN : 0 < Fintype.card ι) :
    β * m ^ 2 / 2 + h * m + binEntropy ((1 + m) / 2) +
        β * (1 - m ^ 2) / (2 * Fintype.card ι) ≤
      (Fintype.card ι : ℝ)⁻¹ * log (∑ σ : ι → ℤˣ,
        exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ))) := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  let p : unitInterval := ⟨(1 + m) / 2, by linarith [hm.1], by linarith [hm.2]⟩
  have hp : 2 * (p : ℝ) - 1 = m := by dsimp only [p]; ring
  have key := integral_pi_bernoulliMeasure_add_sum_binEntropy_le_log_sum_exp (fun _ : ι => p)
    (fun σ => β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      h * ∑ i, ((σ i : ℤ) : ℝ))
  rw [integral_pi_bernoulliMeasure_sq_add_sum_spins, hp, Fintype.sum_const_eq_card_mul] at key
  rw [inv_mul_eq_div, le_div_iff₀ hNr]
  refine le_of_eq_of_le ?_ key
  dsimp only [p]
  field_simp
  ring

/-- **Two-sided finite size bound** (Krzakala--Zdeborová, Lemma 2, (1.6), with a sharper lower
bound): for `0 ≤ β`, `max φ ≤ N⁻¹ log Z_N ≤ max φ + log (N + 1) / N`. -/
theorem inv_card_mul_log_sum_exp_mem_Icc {β : ℝ} (hβ : 0 ≤ β) (h : ℝ)
    (hN : 0 < Fintype.card ι) :
    (Fintype.card ι : ℝ)⁻¹ * log (∑ σ : ι → ℤˣ,
        exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ))) ∈
      Icc (sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + binEntropy ((1 + t) / 2)) ''
          Icc (-1 : ℝ) 1))
        (sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + binEntropy ((1 + t) / 2)) ''
          Icc (-1 : ℝ) 1) + log (Fintype.card ι + 1) / Fintype.card ι) := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  obtain ⟨t₀, ht₀, hmax⟩ := Real.exists_isMaxOn_sq_add_binEntropy β h
  rw [(hmax.isGreatest_image ht₀).csSup_eq]
  constructor
  · refine le_trans (le_add_of_nonneg_right ?_)
      (sq_add_binEntropy_add_le_inv_card_mul_log_sum_exp β h ht₀ hN)
    have : t₀ ^ 2 ≤ 1 := by nlinarith [ht₀.1, ht₀.2]
    exact div_nonneg (mul_nonneg hβ (by linarith)) (by positivity)
  · have hle := sum_exp_sq_add_le_card_add_one_mul_exp (ι := ι) (c := β / (2 * Fintype.card ι))
      (h := h) (b := Fintype.card ι * (β * t₀ ^ 2 / 2 + h * t₀ + binEntropy ((1 + t₀) / 2)))
      (fun j hj => by
        rw [sum_exp_sq_add_exponent_eq β h hN]
        exact mul_le_mul_of_nonneg_left (hmax (two_mul_sub_div_mem_Icc hN hj)) hNr.le)
    have hlog := log_le_log (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty) hle
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
    rw [inv_mul_eq_div, div_le_iff₀ hNr, add_mul, div_mul_cancel₀ _ hNr.ne']
    linarith

end SpinGlasses
