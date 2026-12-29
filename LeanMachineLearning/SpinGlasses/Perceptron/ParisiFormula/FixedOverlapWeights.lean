/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinomialEntropy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedLogPartition
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.SpinCounts
public import LeanMachineLearning.SpinGlasses.OverlapNotation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import LeanMachineLearning.SpinGlasses.Basic

/-!
# Weights and paths for a fixed overlap with a teacher

The overlap of `σ` with the configuration `1` is the magnetization per spin of `σ`. This file
collects the elementary facts about the configurations with a given magnetization that the
comparison argument for a fixed overlap needs, and the change of the path by the map
`x ↦ (x - s²) / (1 - s²)`, which relates overlaps to covariances of the fields that are orthogonal
to the field of the teacher.

## Main results

* `SpinGlasses.tendsto_inv_mul_log_card_filter_overlap_one`: the entropy of the configurations with
  a given magnetization.
* `SpinGlasses.exists_pos_sum_eq_one_overlap_one`: positive weights that are concentrated on these
  configurations.
* `SpinGlasses.le_exp_neg_log_card_add_of_overlap_one`: a bound of these weights by the exponential
  of a linear function of the configuration.
* `SpinGlasses.integral_stepPath_le_integral_max_sub_div`: the order of the tail integrals of two
  paths is preserved.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Finset Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The magnetization per spin of a configuration with `j` plus spins is `2 j / N - 1`. -/
theorem overlap_one_eq_card {N : ℕ} (hN : N ≠ 0) (σ : Fin N → ℤˣ) :
    overlap[N, (1 : Fin N → ℤˣ), σ] = 2 * (#{i | σ i = 1} / N : ℝ) - 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h : ∑ i, ((σ i : ℤ) : ℝ) = 2 * (#{i | σ i = 1} : ℝ) - N := by
    have h := congrArg (Int.cast (R := ℝ)) (sum_spins_eq σ)
    push_cast at h
    rwa [Fintype.card_fin] at h
  simp only [dotProduct, Pi.one_apply, Units.val_one, Int.cast_one, one_mul, h]
  field_simp

/-- The configurations with the same magnetization per spin as `σ` are counted by a binomial
coefficient. -/
theorem card_filter_overlap_one_eq {N : ℕ} (hN : N ≠ 0) (σ : Fin N → ℤˣ) :
    #{σ' : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ'] = overlap[N, (1 : Fin N → ℤˣ), σ]} =
      N.choose #{i | σ i = 1} := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hj : #{i | σ i = 1} ≤ N := by
    simpa using Finset.card_filter_le Finset.univ fun i => σ i = 1
  have hiff (σ' : Fin N → ℤˣ) : overlap[N, (1 : Fin N → ℤˣ), σ'] = overlap[N, (1 : Fin N → ℤˣ), σ] ↔
      #{i | σ' i = 1} = #{i | σ i = 1} := by
    simp only [overlap_one_eq_card hN, sub_left_inj]
    rw [mul_right_inj' two_ne_zero, div_left_inj₀ hN0, Nat.cast_inj]
  simp only [hiff, Finset.card_filter _ (Finset.univ : Finset (Fin N → ℤˣ))]
  rw [sum_apply_card_plus_spins fun k => if k = #{i | σ i = 1} then 1 else 0]
  simp [Nat.lt_succ_iff.2 hj]

/-- **The entropy of the configurations with a given magnetization.** If the magnetization per spin
`s N` is attained for all large `N` and tends to `s₀`, then the number of these configurations grows
at the rate `binEntropy ((1 + s₀) / 2)`. -/
theorem tendsto_inv_mul_log_card_filter_overlap_one {s : ℕ → ℝ} {s₀ : ℝ}
    (hlims : Tendsto s atTop (𝓝 s₀))
    (hs : ∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log
      (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s N} : ℝ))
      atTop (𝓝 (Real.binEntropy ((1 + s₀) / 2))) := by
  have hex (N : ℕ) : ∃ j ≤ N, N ≠ 0 → (∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) →
      #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s N} =
        N.choose j ∧ (j : ℝ) / N = (1 + s N) / 2 := by
    by_cases h : N ≠ 0 ∧ ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N
    · obtain ⟨hN, σ, hσ⟩ := h
      refine ⟨#{i | σ i = 1}, by
        simpa using Finset.card_filter_le Finset.univ fun i => σ i = 1, fun _ _ => ?_⟩
      rw [← hσ]
      exact ⟨card_filter_overlap_one_eq hN σ, by rw [overlap_one_eq_card hN]; ring⟩
    · exact ⟨0, N.zero_le, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose j hj hcard using hex
  have hgood := (eventually_ne_atTop 0).and hs
  refine (Nat.tendsto_log_choose_div tendsto_id hj (p := (1 + s₀) / 2) ?_).congr' ?_
  · refine ((hlims.const_add 1).div_const 2).congr' ?_
    filter_upwards [hgood] with N hN using (hcard N hN.1 hN.2).2.symm
  · filter_upwards [hgood] with N hN
    rw [(hcard N hN.1 hN.2).1, id, div_eq_inv_mul]

/-- **Positive weights for a fixed magnetization.** The configurations with the magnetization per
spin `s` have weights between `(2 n)⁻¹` and `n⁻¹`, where `n` is their number, and the other
configurations have weights at most `exp (-N²)`. -/
theorem exists_pos_sum_eq_one_overlap_one (N : ℕ) (s : ℝ) :
    ∃ w : (Fin N → ℤˣ) → ℝ, ((∀ σ, 0 < w σ) ∧ ∑ σ, w σ = 1) ∧
      ((∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s) →
        (∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] = s →
          (2 * (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} : ℝ))⁻¹ ≤ w σ ∧
            w σ ≤ (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} : ℝ)⁻¹) ∧
        ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] ≠ s → w σ ≤ Real.exp (-(N : ℝ) ^ 2)) := by
  by_cases hs : ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s
  · obtain ⟨σ₀, hσ₀⟩ := hs
    have hA : Finset.Nonempty {σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} :=
      ⟨σ₀, by simpa using hσ₀⟩
    obtain ⟨w, hw, hin, hout⟩ := Finset.exists_pos_sum_eq_one_of_nonempty hA
      (Real.exp_pos (-(N : ℝ) ^ 2))
    have hcard : (Fintype.card (Fin N → ℤˣ) : ℝ) * Real.exp (-(N : ℝ) ^ 2) ≤ 1 := by
      have h2 : (2 : ℝ) ^ N ≤ Real.exp ((N : ℝ) ^ 2) := by
        calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := by
              gcongr
              linarith [Real.add_one_le_exp (1 : ℝ)]
          _ = Real.exp N := by rw [← Real.exp_natCast_mul, mul_one]
          _ ≤ _ := Real.exp_le_exp.2 (by exact_mod_cast Nat.le_self_pow two_ne_zero N)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      simpa [Fintype.card_units_int] using h2
    have hA0 : (0 : ℝ) < #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} :=
      Nat.cast_pos.2 hA.card_pos
    refine ⟨w, hw, fun _ => ⟨fun σ hσ => ?_, fun σ hσ => hout σ (by simpa using hσ)⟩⟩
    obtain ⟨h1, h2⟩ := hin σ (by simpa using hσ)
    refine ⟨le_trans (inv_anti₀ (by positivity) ?_) h1, h2⟩
    rw [mul_comm 2]
    gcongr
    linarith
  · exact ⟨_, uniform_pos_and_sum_eq_one, fun h => absurd h hs⟩

/-- **Weights for a fixed magnetization are bounded by exponentials of the magnetization.** If the
weights are at most `n⁻¹` on the `n` configurations with the magnetization per spin `s`, and at most
`exp (-N²)` on the other ones, then they are at most `exp (lam ∑ i, σ i - lam N s) / n`. -/
theorem le_exp_neg_log_card_add_of_overlap_one {N : ℕ} (hN : N ≠ 0) {w : (Fin N → ℤˣ) → ℝ}
    {s lam : ℝ} (hs : ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s)
    (hlam : Real.log 2 + 2 * |lam| ≤ N)
    (hin : ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] = s → w σ ≤
      (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} : ℝ)⁻¹)
    (hout : ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] ≠ s → w σ ≤ Real.exp (-(N : ℝ) ^ 2))
    (σ : Fin N → ℤˣ) :
    w σ ≤ Real.exp ((-Real.log #{τ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), τ] = s} -
      N * (lam * s)) + ∑ i, lam * ((σ i : ℤ) : ℝ)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  obtain ⟨σ₀, hσ₀⟩ := hs
  have hn0 : (0 : ℝ) < #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨σ₀, by simpa using hσ₀⟩)
  have hsum : ∑ i, lam * ((σ i : ℤ) : ℝ) = N * (lam * overlap[N, (1 : Fin N → ℤˣ), σ]) := by
    simp only [dotProduct, Pi.one_apply, Units.val_one, Int.cast_one, one_mul, ← Finset.mul_sum]
    field_simp
  rw [hsum]
  by_cases hσ : overlap[N, (1 : Fin N → ℤˣ), σ] = s
  · rw [hσ, sub_add_cancel, Real.exp_neg, Real.exp_log hn0]
    exact hin σ hσ
  · have habs (σ : Fin N → ℤˣ) : |lam * overlap[N, (1 : Fin N → ℤˣ), σ]| ≤ |lam| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_inv_mul_units_dotProduct_le_one (by simp) 1 σ)
    have hlogn : Real.log #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} ≤
        N * Real.log 2 := by
      rw [← Real.log_pow]
      refine Real.log_le_log hn0 ?_
      exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_units_int])
    refine (hout σ hσ).trans (Real.exp_le_exp.2 ?_)
    have h1 := (abs_le.1 (habs σ)).1
    have h2 := (abs_le.1 (habs σ₀)).2
    rw [hσ₀] at h2
    have h3 := mul_le_mul_of_nonneg_left hlam hN0.le
    have h4 := mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) hN0.le
    linarith

/-- **The rescaled path of a step path has larger tail integrals.** If the tail integrals of `p` on
the partition are at least those of the step path `q ≥ c`, then the same holds for the images of
both paths under `x ↦ max ((x - c) / d) 0`. -/
theorem integral_stepPath_le_integral_max_sub_div {k : ℕ} {ζ q q' : ℕ → ℝ}
    (hq : IsStepPath k ζ q) (hq' : IsStepPath k ζ q') {c d : ℝ} (hd : 0 < d)
    (hqq' : ∀ i < k, q' (i + 1) = (q (i + 1) - c) / d) {p : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 1) {j : ℕ} (hj : j ≤ k)
    (hle : ∫ u in ζ j..1, stepPath k ζ q u ≤ ∫ u in ζ j..1, p u) :
    ∫ u in ζ j..1, stepPath k ζ q' u ≤ ∫ u in ζ j..1, max ((p u - c) / d) 0 := by
  have h0 := hq.weight_nonneg hj
  have h1 := hq.weight_le_one hj
  have hp' : IntervalIntegrable p volume (ζ j) 1 := hp.mono_set (by
    rw [uIcc_of_le h1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left h0)
  have hqi : IntervalIntegrable (stepPath k ζ q) volume (ζ j) 1 :=
    hq.monotone_stepPath.intervalIntegrable
  have hpi := (hp'.sub (intervalIntegrable_const (c := c))).div_const d
  calc ∫ u in ζ j..1, stepPath k ζ q' u
      = ∫ u in ζ j..1, (stepPath k ζ q u - c) / d := by
        refine intervalIntegral.integral_congr_ae ((Measure.ae_ne volume 1).mono fun u hu1 hu => ?_)
        rw [uIoc_of_le h1] at hu
        exact hq.stepPath_eq_comp hq' (θ := fun x => (x - c) / d) hqq'
          ⟨h0.trans hu.1.le, hu.2.lt_of_ne hu1⟩
    _ ≤ ∫ u in ζ j..1, (p u - c) / d := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
          intervalIntegral.integral_sub hqi intervalIntegrable_const,
          intervalIntegral.integral_sub hp' intervalIntegrable_const]
        gcongr
    _ ≤ ∫ u in ζ j..1, max ((p u - c) / d) 0 :=
        intervalIntegral.integral_mono_on h1 hpi
          ⟨hpi.1.pos_part, hpi.2.pos_part⟩ fun u _ => le_max_left _ _

end SpinGlasses
