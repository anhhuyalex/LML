/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Subadditive

/-!
# Fekete's lemma for superadditive sequences

Mathlib proves Fekete's lemma for subadditive sequences (`Subadditive.tendsto_lim`).  The
superadditive version, used for the Guerra–Toninelli thermodynamic limit
([Panchenko, 2013, Lemma 1.3]), follows by negation.  No definition of "superadditive" is
introduced: the hypothesis `u m + u n ≤ u (m + n)` is written out, and only for positive `m`, `n`.

## Main declarations

* `tendsto_div_atTop_sSup_of_superadditive`: if `u (m + n) ≥ u m + u n` and `u n ≤ n C`
  for positive `m`, `n`, then `u n / n → sup_{n ≥ 1} u n / n`.
* `exists_tendsto_div_atTop_of_superadditive_or_subadditive`: `u n / n` converges if `u` is
  superadditive or subadditive and `|u n| ≤ n C`.
* `exists_tendsto_div_atTop_of_mul_le`: `u n / n` converges if `u` is superadditive up to an error
  of order `n` in the smaller system and, up to `o(n)` in each block, along the multiples of `n`.
-/

@[expose] public section

open Set Filter
open scoped Topology

/-- **Fekete's lemma for superadditive sequences** ([Panchenko, 2013, Lemma 1.3, Eq. (1.37)]):
if `u m + u n ≤ u (m + n)` and `u n ≤ n C` for all positive `m`, `n`, then `u n / n` converges to
`sup_{n ≥ 1} u n / n`. Nothing is assumed about `u 0`. -/
theorem tendsto_div_atTop_sSup_of_superadditive {u : ℕ → ℝ} {C : ℝ}
    (h : ∀ m n, 0 < m → 0 < n → u m + u n ≤ u (m + n)) (hC : ∀ n, 0 < n → u n ≤ n * C) :
    Tendsto (fun n => u n / n) atTop (𝓝 (sSup ((fun n : ℕ => u n / n) '' Ici 1))) := by
  -- the subadditive sequence `v n = - u n`, with the value `0` at `n = 0`
  let v : ℕ → ℝ := fun n => if n = 0 then 0 else -u n
  have e : ∀ n : ℕ, v n / n = -(u n / n) := fun n => by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [v]
    · simp [v, hn.ne', neg_div]
  have hs : Subadditive v := fun m n => by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [v]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [v]
    simp only [v, hm.ne', hn.ne', (add_pos hm hn).ne', ite_false]
    linarith [h m n hm hn]
  have hb : BddBelow (range fun n : ℕ => v n / n) := by
    refine ⟨min (-C) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [e]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact min_le_of_left_le (neg_le_neg ((div_le_iff₀' (Nat.cast_pos.2 hn)).2 (hC n hn)))
  have hlim : hs.lim = -sSup ((fun n : ℕ => u n / n) '' Ici 1) := by
    rw [Subadditive.lim, ← Real.sInf_neg, ← image_neg_eq_neg, image_image]
    simp only [e]
  have := (hs.tendsto_lim hb).neg
  simpa only [hlim, e, neg_neg] using this

/-- If `u` is superadditive or subadditive on the positive integers and `|u n| ≤ n C`, then
`u n / n` converges. -/
theorem exists_tendsto_div_atTop_of_superadditive_or_subadditive {u : ℕ → ℝ} {C : ℝ}
    (h : (∀ m n, 0 < m → 0 < n → u m + u n ≤ u (m + n)) ∨
      ∀ m n, 0 < m → 0 < n → u (m + n) ≤ u m + u n)
    (hC : ∀ n, 0 < n → |u n| ≤ n * C) :
    ∃ L : ℝ, Tendsto (fun n => u n / n) atTop (𝓝 L) := by
  rcases h with h | h
  · exact ⟨_, tendsto_div_atTop_sSup_of_superadditive h fun n hn =>
      (le_abs_self _).trans (hC n hn)⟩
  · have := tendsto_div_atTop_sSup_of_superadditive (u := fun n => -u n)
      (fun m n hm hn => by linarith only [h m n hm hn]) fun n hn => (neg_le_abs _).trans (hC n hn)
    exact ⟨_, by simpa only [neg_div, neg_neg] using this.neg⟩

/-- **A Fekete lemma for sequences that are almost superadditive along multiples.**  Suppose that
`u n ≤ n C`, that `u m + u r ≤ u (m + r) + r K` for all positive `m`, `r`, and that for every
`ε > 0` and all large `n` one has `j (u n - n ε) ≤ u (j n)` for every `j ≥ 1`.  Then `u n / n`
converges. -/
theorem exists_tendsto_div_atTop_of_mul_le {u : ℕ → ℝ} {C K : ℝ}
    (hmul : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 0 < j → j * (u n - n * ε) ≤ u (j * n))
    (hadd : ∀ m r : ℕ, 0 < m → 0 < r → u m + u r ≤ u (m + r) + r * K)
    (hC : ∀ n : ℕ, 0 < n → u n ≤ n * C) :
    ∃ L : ℝ, Tendsto (fun n => u n / n) atTop (𝓝 L) := by
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, u n / n - ε ≤ u N / N := by
    intro ε hε
    filter_upwards [hmul (ε / 2) (half_pos hε), eventually_gt_atTop 0] with n hn hn0
    have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    set a : ℝ := u n / n - ε / 2 with ha
    have han : u n - n * (ε / 2) = n * a := by rw [ha]; field_simp
    obtain ⟨B, hB⟩ := ((Finset.range n).image fun r : ℕ =>
      r * a - if r = 0 then 0 else u r - r * K).exists_le
    have hlarge : ∀ᶠ N : ℕ in atTop, B ≤ N * (ε / 2) :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hε)).eventually_ge_atTop B
    filter_upwards [hlarge, eventually_ge_atTop n] with N hN hnN
    have hj : 0 < N / n := Nat.div_pos hnN hn0
    have hdiv : N / n * n + N % n = N := Nat.div_add_mod' N n
    have hcast : ((N / n : ℕ) : ℝ) * n + (N % n : ℕ) = N := by exact_mod_cast hdiv
    have h1 : ((N / n : ℕ) : ℝ) * (n * a) + (if N % n = 0 then 0 else u (N % n) - (N % n : ℕ) * K) ≤
        u N := by
      have h2 := hn _ hj
      rw [han] at h2
      split_ifs with h0
      · rwa [add_zero, ← show N / n * n = N by omega, Nat.mul_div_cancel _ hn0]
      · have h3 := hadd (N / n * n) (N % n) (Nat.mul_pos hj hn0) (Nat.pos_of_ne_zero h0)
        rw [hdiv] at h3
        linarith
    have h2 := hB _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt N hn0)))
    have h3 : ((N / n : ℕ) : ℝ) * (n * a) = N * a - (N % n : ℕ) * a := by rw [← hcast]; ring
    rw [le_div_iff₀ (Nat.cast_pos.2 (hn0.trans_le hnN)),
      show u n / n - ε = a - ε / 2 by rw [ha]; ring]
    linarith
  have hup : ∀ᶠ n : ℕ in atTop, u n / n ≤ C := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀' (Nat.cast_pos.2 hn)).2 (hC n hn)
  obtain ⟨n₀, hn₀⟩ := (key 1 one_pos).exists
  have hbelow : IsBoundedUnder (· ≥ ·) atTop fun n => u n / n := ⟨_, eventually_map.2 hn₀⟩
  have habove : IsBoundedUnder (· ≤ ·) atTop fun n => u n / n := ⟨C, eventually_map.2 hup⟩
  refine ⟨liminf (fun n => u n / n) atTop,
    tendsto_of_le_liminf_of_limsup_le le_rfl (le_of_forall_pos_le_add fun ε hε => ?_) habove hbelow⟩
  refine limsup_le_of_le hbelow.isCoboundedUnder_le ?_
  filter_upwards [key ε hε] with n hn
  exact sub_le_iff_le_add.1 (le_liminf_of_le habove.isCoboundedUnder_ge hn)
