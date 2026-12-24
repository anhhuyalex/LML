/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Functions whose derivatives vanish at a point and grow at most like factorials

Let `a 0, a 1, …` be functions on `ℝ` such that `a (k + 1)` is the derivative of `a k`.

* `norm_le_mul_pow_div_factorial_of_hasDerivAt_succ`: if `a k, …, a (k + j - 1)` vanish at `s` and
  `‖a (k + j)‖ ≤ M` on `[s, u]`, then `‖a k t‖ ≤ M * (t - s) ^ j / j!` on `[s, u]`.
* `eq_zero_of_hasDerivAt_succ_of_norm_le_factorial`: if `a 1, a 2, …` vanish at `s ≥ 0` and
  `‖a k t‖ ≤ C * (n + k)! * D ^ k` on `[0, T]`, then they vanish on `[s, s + 1 / (2 D)] ∩ [0, T]`.
* `eq_of_hasDerivAt_succ_of_norm_le_factorial`: if `a 1, a 2, …` vanish at `0` and
  `‖a k t‖ ≤ C * (n + k)! * L ^ k` on `[0, T]`, then `a 0` is constant on `[0, T]`.

The derivatives are given as a sequence, and not as iterated derivatives, because in the
applications each of them has an explicit formula.
-/

@[expose] public section

open Set Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ → ℝ → F}

/-- Taylor's bound for a sequence of successive derivatives that vanish at `s`. -/
theorem norm_le_mul_pow_div_factorial_of_hasDerivAt_succ
    (ha : ∀ k t, HasDerivAt (a k) (a (k + 1) t) t) {s u M : ℝ} (j : ℕ) {k : ℕ}
    (h0 : ∀ i < j, a (k + i) s = 0) (hM : ∀ t ∈ Icc s u, ‖a (k + j) t‖ ≤ M) {t : ℝ}
    (ht : t ∈ Icc s u) : ‖a k t‖ ≤ M * (t - s) ^ j / j.factorial := by
  induction j generalizing k t with
  | zero => simpa using hM t ht
  | succ j ih =>
    have hder : ∀ t ∈ Icc s u, ‖a (k + 1) t‖ ≤ M * (t - s) ^ j / j.factorial := fun t ht =>
      ih (fun i hi => by simpa [add_assoc, add_comm 1] using h0 (i + 1) (by omega))
        (fun t ht => by simpa [add_assoc, add_comm 1] using hM t ht) ht
    have hB : ∀ t, HasDerivAt (fun t : ℝ => M * (t - s) ^ (j + 1) / (j + 1).factorial)
        (M * (t - s) ^ j / j.factorial) t := fun t => by
      have := ((((hasDerivAt_id t).sub_const s).pow (j + 1)).const_mul M).div_const
        ((j + 1).factorial : ℝ)
      refine this.congr_deriv ?_
      have hj : (j.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ]
      push_cast
      simp only [id]
      field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := s) (b := u)
      (fun t _ => (ha k t).continuousAt.continuousWithinAt)
      (fun t _ => (ha k t).hasDerivWithinAt) ?_ hB (fun t ht => hder t ⟨ht.1, ht.2.le⟩) ht
    simp [show a k s = 0 from h0 0 (by omega)]

/-- The step of `eq_of_hasDerivAt_succ_of_norm_le_factorial`: if all derivatives `a 1, a 2, …`
vanish at `s ≥ 0` and `‖a k‖ ≤ C * (n + k)! * D ^ k` on `[0, T]`, then they vanish at all points of
`[s, T]` whose distance from `s` is at most `1 / (2 D)`, because Taylor's bound tends to zero with
the order. -/
theorem eq_zero_of_hasDerivAt_succ_of_norm_le_factorial
    (ha : ∀ k t, HasDerivAt (a k) (a (k + 1) t) t) {T C D : ℝ} (hC : 0 ≤ C) (hD : 0 < D) {n : ℕ}
    (hb : ∀ k, ∀ t ∈ Icc 0 T, ‖a k t‖ ≤ C * (n + k).factorial * D ^ k) {s : ℝ} (hs : 0 ≤ s)
    (h0 : ∀ k, a (k + 1) s = 0) {t : ℝ} (ht : t ∈ Icc s T) (hts : t ≤ s + 1 / (2 * D)) (k : ℕ) :
    a (k + 1) t = 0 := by
  set N := n + (k + 1)
  have hle : ∀ j : ℕ, ‖a (k + 1) t‖ ≤
      C * D ^ (k + 1) * 2 ^ N * (((j + N : ℕ) : ℝ) ^ N * (1 / 2) ^ (j + N)) := fun j => by
    have h1 := norm_le_mul_pow_div_factorial_of_hasDerivAt_succ ha (s := s) (u := T)
      (k := k + 1) j (fun i _ => by simpa [add_right_comm] using h0 (k + i))
      (fun t ht => hb _ t ⟨hs.trans ht.1, ht.2⟩) ht
    have h2 : ((n + (k + 1 + j)).factorial : ℝ) ≤ ((j + N : ℕ) : ℝ) ^ N * j.factorial := by
      have h := Nat.mul_le_mul_left j.factorial (Nat.ascFactorial_le_pow_add j N)
      rw [Nat.factorial_mul_ascFactorial, mul_comm] at h
      rw [show n + (k + 1 + j) = j + N by omega]
      exact_mod_cast h
    have h3 : (t - s) ^ j ≤ (1 / (2 * D)) ^ j :=
      pow_le_pow_left₀ (by linarith [ht.1]) (by linarith) j
    have hj : (0 : ℝ) < j.factorial := by positivity
    refine h1.trans ((div_le_iff₀ hj).2 ?_)
    calc C * (n + (k + 1 + j)).factorial * D ^ (k + 1 + j) * (t - s) ^ j
        ≤ C * (((j + N : ℕ) : ℝ) ^ N * j.factorial) * D ^ (k + 1 + j) *
          (1 / (2 * D)) ^ j :=
          mul_le_mul (by gcongr) h3 (pow_nonneg (by linarith [ht.1]) j) (by positivity)
      _ = _ := by
        simp only [pow_add, one_div, mul_inv, mul_pow, inv_pow]
        field_simp
  have hlim : Tendsto (fun j : ℕ => C * D ^ (k + 1) * 2 ^ N *
      (((j + N : ℕ) : ℝ) ^ N * (1 / 2) ^ (j + N))) atTop (𝓝 0) := by
    have := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one N (r := (1 / 2 : ℝ))
      (by rw [abs_of_pos] <;> norm_num)).comp (tendsto_add_atTop_nat N)).const_mul
      (C * D ^ (k + 1) * 2 ^ N)
    simpa using this
  refine norm_le_zero_iff.1 (ge_of_tendsto' hlim hle)

/-- **Vanishing derivatives of factorial growth.**  If all derivatives `a 1, a 2, …` of `a 0` vanish
at `0` and the `k`-th derivative is at most `C * (n + k)! * L ^ k` on `[0, T]`, then `a 0` is
constant on `[0, T]`.  On an interval of length `1 / (2 L)` Taylor's bound tends to zero with the
order, and finitely many such intervals cover `[0, T]`. -/
theorem eq_of_hasDerivAt_succ_of_norm_le_factorial
    (ha : ∀ k t, HasDerivAt (a k) (a (k + 1) t) t) (h0 : ∀ k, a (k + 1) 0 = 0) {T C L : ℝ} {n : ℕ}
    (hb : ∀ k, ∀ t ∈ Icc 0 T, ‖a k t‖ ≤ C * (n + k).factorial * L ^ k) {t : ℝ}
    (ht : t ∈ Icc 0 T) : a 0 t = a 0 0 := by
  -- one may assume that the constants are positive
  obtain ⟨D, hD, hb⟩ : ∃ D : ℝ, 0 < D ∧
      ∀ k, ∀ t ∈ Icc 0 T, ‖a k t‖ ≤ |C| * (n + k).factorial * D ^ k := by
    refine ⟨|L| + 1, by positivity, fun k t ht => (hb k t ht).trans ?_⟩
    have h1 : L ^ k ≤ (|L| + 1) ^ k := (le_abs_self _).trans
      ((abs_pow L k).le.trans (by gcongr; linarith))
    have h2 : |L ^ k| ≤ (|L| + 1) ^ k := (abs_pow L k).le.trans (by gcongr; linarith)
    calc C * (n + k).factorial * L ^ k ≤ |C * (n + k).factorial * L ^ k| := le_abs_self _
      _ = |C| * (n + k).factorial * |L ^ k| := by rw [abs_mul, abs_mul, Nat.abs_cast]
      _ ≤ _ := by gcongr
  have hδ : 0 < 1 / (2 * D) := by positivity
  have hall : ∀ m : ℕ, ∀ t ∈ Icc 0 T, t ≤ m * (1 / (2 * D)) → ∀ k, a (k + 1) t = 0 := fun m => by
    induction m with
    | zero =>
      intro t ht h k
      rw [le_antisymm (by simpa using h) ht.1, h0]
    | succ m ih =>
      intro t ht h k
      rcases le_total t (m * (1 / (2 * D))) with h' | h'
      · exact ih t ht h' k
      · refine eq_zero_of_hasDerivAt_succ_of_norm_le_factorial ha (abs_nonneg C) hD hb
          (by positivity) (ih _ ⟨by positivity, h'.trans ht.2⟩ le_rfl) ⟨h', ht.2⟩ ?_ k
        push_cast at h
        linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (T / (1 / (2 * D)))
  have hz : ∀ t ∈ Icc 0 T, a 1 t = 0 := fun t ht =>
    hall m t ht (ht.2.trans ((div_le_iff₀ hδ).1 hm)) 0
  refine constant_of_has_deriv_right_zero (a := 0) (b := T)
    (fun t _ => (ha 0 t).continuousAt.continuousWithinAt) (fun t ht => ?_) t ht
  simpa [hz t ⟨ht.1, ht.2.le⟩] using (ha 0 t).hasDerivWithinAt (s := Ici t)
