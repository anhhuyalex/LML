/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Perturbed contractions

A nonnegative sequence which contracts up to a vanishing error tends to zero.

## Main results

* `Real.tendsto_zero_of_le_mul_add`
* `Filter.eventually_eventually_lt_of_le_mul_add`: the same along a filter, for bounds which hold
  on sets depending on the time.

## References

The statement is elementary and is taken from none of the source texts of this library.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- If `u ≥ 0` satisfies `u (n + 1) ≤ q * u n + e n` eventually, with `q < 1` and `e → 0`, then
`u → 0`. -/
theorem tendsto_zero_of_le_mul_add {u e : ℕ → ℝ} {q : ℝ} (hu : ∀ n, 0 ≤ u n) (hq0 : 0 ≤ q)
    (hq : q < 1) (h : ∀ᶠ n in atTop, u (n + 1) ≤ q * u n + e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hq1 : 0 < 1 - q := sub_pos.2 hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (he.eventually_le_const
    (show 0 < (1 - q) * (ε / 2) by positivity)))
  have hbound (k : ℕ) : u (N + k) ≤ q ^ k * u N + ε / 2 := by
    induction k with
    | zero => simp only [Nat.add_zero, pow_zero, one_mul]; linarith
    | succ k ih =>
      obtain ⟨h1, h2⟩ := hN (N + k) (Nat.le_add_right N k)
      calc u (N + (k + 1)) ≤ q * u (N + k) + e (N + k) := h1
        _ ≤ q * (q ^ k * u N + ε / 2) + (1 - q) * (ε / 2) := by gcongr
        _ = q ^ (k + 1) * u N + ε / 2 := by ring
  have hlim : Tendsto (fun k => q ^ k * u N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (u N)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually_lt_const (half_pos hε))
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)]
  linarith [hbound k, hK k (Nat.le_of_add_le_add_left hn)]

end Real

namespace Filter

/-- **A perturbed contraction along a filter.** Let `d n s ≥ 0` satisfy
`d (n + 1) s ≤ q * d n s + e n` for `s` in a set of `F` which may depend on `n`, with `0 ≤ q < 1`
and `e n → 0`, and let `d 0` be bounded on a set of `F`. Then for large `n`, `d n s < ε` on a set
of `F`. For `F` the filter of asymptotically likely events this is the contraction argument "in
probability, then in time". -/
theorem eventually_eventually_lt_of_le_mul_add {S : Type*} {F : Filter S} {d : ℕ → S → ℝ}
    {e : ℕ → ℝ} {q B : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (he0 : ∀ n, 0 ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) (h0 : ∀ᶠ s in F, d 0 s ≤ B)
    (h : ∀ n, ∀ᶠ s in F, d (n + 1) s ≤ q * d n s + e n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ s in F, d n s < ε := by
  set v : ℕ → ℝ := fun n => Nat.rec (max B 0) (fun k x => q * x + e k) n with hv
  have hv0 (n : ℕ) : 0 ≤ v n := by
    induction n with
    | zero => exact le_max_right _ _
    | succ n ih => exact add_nonneg (mul_nonneg hq0 ih) (he0 n)
  have hdv (n : ℕ) : ∀ᶠ s in F, d n s ≤ v n := by
    induction n with
    | zero => exact h0.mono fun s hs => hs.trans (le_max_left _ _)
    | succ n ih =>
      filter_upwards [ih, h n] with s h1 h2
      exact h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left h1 hq0) _)
  have hlim : Tendsto v atTop (𝓝 0) :=
    Real.tendsto_zero_of_le_mul_add hv0 hq0 hq (Eventually.of_forall fun _ => le_rfl) he
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  exact (hdv n).mono fun s hs => hs.trans_lt hn

end Filter

