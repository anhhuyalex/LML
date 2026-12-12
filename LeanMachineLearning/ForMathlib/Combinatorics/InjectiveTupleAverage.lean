/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import LeanMachineLearning.ForMathlib.Combinatorics.ClauseTupleComparison

/-!
# Averages over all tuples versus injective tuples

If a function of the tuples `S → ι` of sites is bounded by `M` and takes one and the same value
`c` on the injective tuples (tuples of distinct sites), then its average over all `|ι|^{|S|}`
tuples differs from `c` by at most `2 M |S| (|S| - 1) / |ι|`: the non-injective tuples are a
fraction `≤ |S| (|S| - 1) / |ι|` of all tuples (`Finset.pow_sub_descFactorial_le`). This is the
counting step (6.200) of Talagrand's proof of Theorem 6.7.8 (repeated sites cost `O(n²/N)`).

## Main declarations

* `Fintype.norm_inv_pow_smul_sum_sub_le`: the bound, for arbitrary finite types `S` and `ι`.
-/

@[expose] public section

open Finset

namespace Fintype

/-- **Averaging over all tuples versus injective tuples** (the counting step (6.200)). A function
`f` of the tuples `S → ι` with values in a real normed space, bounded by `M`, with the value `c`
(`‖c‖ ≤ M`) on every injective tuple has the average `|ι|^{-|S|} ∑_u f u` within
`2 M |S| (|S| - 1) / |ι|` of `c`, provided there are at least as many sites as slots. -/
theorem norm_inv_pow_smul_sum_sub_le {S ι E : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (S → ι) → E) {M : ℝ} {c : E}
    (hf : ∀ u, ‖f u‖ ≤ M) (hc : ‖c‖ ≤ M) (hfc : ∀ u, Function.Injective u → f u = c)
    (hn : card S ≤ card ι) :
    ‖((card ι : ℝ)⁻¹) ^ card S • ∑ u, f u - c‖ ≤
      2 * M * (card S * (card S - 1) / card ι) := by
  classical
  set n := card S with hn_def
  set N := card ι with hN_def
  have hM : 0 ≤ M := (norm_nonneg _).trans hc
  set A := univ.filter (fun u : S → ι => Function.Injective u)
  set B := univ.filter (fun u : S → ι => ¬ Function.Injective u)
  have hAc : (A.card : ℝ) = N.descFactorial n := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding S ι),
      Fintype.card_embedding_eq]
  have hcard : (A.card : ℝ) + B.card = (N : ℝ) ^ n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (S → ι)))
      (fun u : S → ι => Function.Injective u)
    have h2 : ((univ : Finset (S → ι)).card : ℝ) = (N : ℝ) ^ n := by simp [hN_def, hn_def]
    rw [← h2]; exact_mod_cast this
  have hsum : ∑ u, f u = (A.card : ℝ) • c + ∑ u ∈ B, f u := by
    rw [← sum_filter_add_sum_filter_not univ (fun u : S → ι => Function.Injective u) f]
    congr 1
    rw [Finset.sum_congr rfl (fun u hu => hfc u (mem_filter.1 hu).2), sum_const,
      Nat.cast_smul_eq_nsmul]
  rcases Nat.eq_zero_or_pos n with h0 | hn0
  · have hB0 : (B.card : ℝ) = 0 := by
      rw [h0, Nat.descFactorial_zero, Nat.cast_one] at hAc
      rw [h0, pow_zero] at hcard
      linarith
    have hB : B = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast hB0)
    have hA1 : A.card = 1 := by
      have : (A.card : ℝ) = 1 := by rw [hAc, h0]; simp
      exact_mod_cast this
    rw [hsum, hB, hA1, h0]
    simp
  · have hNpos : 0 < N := lt_of_lt_of_le hn0 hn
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
    have hBle : (B.card : ℝ) ≤ n * (n - 1) * (N : ℝ) ^ (n - 1) := by
      have := Finset.pow_sub_descFactorial_le N n hn
      linarith
    have hNpow : (0 : ℝ) < (N : ℝ) ^ n := by positivity
    have key : ((N : ℝ)⁻¹) ^ n • ∑ u, f u - c =
        ((N : ℝ)⁻¹) ^ n • ∑ u ∈ B, (f u - c) := by
      have h1 : ((N : ℝ)⁻¹) ^ n * (A.card : ℝ) = 1 - ((N : ℝ)⁻¹) ^ n * B.card := by
        have : (A.card : ℝ) = (N : ℝ) ^ n - B.card := by linarith
        rw [this, inv_pow]
        field_simp
      rw [hsum, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      linear_combination (norm := module) h1 • c
    have hB1 : ‖∑ u ∈ B, (f u - c)‖ ≤ B.card * (2 * M) := by
      calc ‖∑ u ∈ B, (f u - c)‖ ≤ ∑ u ∈ B, ‖f u - c‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ B, 2 * M := sum_le_sum fun u _ => by
            have := norm_sub_le (f u) c
            linarith [hf u]
        _ = B.card * (2 * M) := by rw [sum_const, nsmul_eq_mul]
    rw [key, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((N : ℝ)⁻¹) ^ n * ‖∑ u ∈ B, (f u - c)‖
        ≤ ((N : ℝ)⁻¹) ^ n * (B.card * (2 * M)) := by gcongr
      _ ≤ ((N : ℝ)⁻¹) ^ n * (n * (n - 1) * (N : ℝ) ^ (n - 1) * (2 * M)) := by gcongr
      _ = 2 * M * (n * (n - 1) / N) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
        rw [hm, inv_pow]
        simp only [Nat.succ_sub_one, pow_succ]
        field_simp

end Fintype
