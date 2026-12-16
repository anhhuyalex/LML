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
