/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Asymptotics of the tails of convergent series

## Main results

* `Real.tendsto_tsum_nat_add_div`: if `b n / d n → L` with `d > 0` summable, the ratio of the
  tails also tends to `L` (the Stolz–Cesàro theorem for tails).
* `Real.tendsto_sqrt_mul_tsum_nat_add`: if `n ^ (3/2) b n → c`, then
  `√N ∑_{n > N} b n → 2 c`.

## References

* The Stolz–Cesàro theorem; see O. Furdui, *Limits, Series, and Fractional Part Integrals*,
  Springer (2013), Appendix.
-/

public section

open Filter
open scoped Topology

namespace Real

/-- **Stolz–Cesàro for tails**: if `b n / d n → L` and `d` is positive and summable, then the
ratio of the tails `∑_{k ≥ N} b k / ∑_{k ≥ N} d k` tends to `L`. -/
theorem tendsto_tsum_nat_add_div {b d : ℕ → ℝ} {L : ℝ} (hd0 : ∀ᶠ n in atTop, 0 < d n)
    (hd : Summable d) (h : Tendsto (fun n ↦ b n / d n) atTop (𝓝 L)) :
    Tendsto (fun N ↦ (∑' k, b (k + N)) / ∑' k, d (k + N)) atTop (𝓝 L) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (hd0.and (Metric.tendsto_nhds.1 h (ε / 2) (half_pos hε)))
  refine ⟨n₀, fun N hN ↦ ?_⟩
  have hpos (k : ℕ) : 0 < d (k + N) := (hn₀ _ (by omega)).1
  have hdN : Summable fun k ↦ d (k + N) := (summable_nat_add_iff N).2 hd
  have hD : 0 < ∑' k, d (k + N) := hdN.tsum_pos (fun k ↦ (hpos k).le) 0 (hpos 0)
  have hbound (k : ℕ) : ‖b (k + N) - L * d (k + N)‖ ≤ ε / 2 * d (k + N) := by
    have h1 := (hn₀ (k + N) (by omega)).2
    rw [dist_eq, div_sub' (hpos k).ne', abs_div, abs_of_pos (hpos k),
      div_lt_iff₀ (hpos k), mul_comm (d (k + N))] at h1
    exact h1.le
  have hsub : Summable fun k ↦ b (k + N) - L * d (k + N) :=
    (hdN.mul_left (ε / 2)).of_norm_bounded hbound
  have hbN : Summable fun k ↦ b (k + N) :=
    (hsub.add (hdN.mul_left L)).congr fun k ↦ by ring
  have htot : |(∑' k, b (k + N)) - L * ∑' k, d (k + N)| ≤ ε / 2 * ∑' k, d (k + N) := by
    rw [← tsum_mul_left, ← hbN.tsum_sub (hdN.mul_left L), ← norm_eq_abs, ← tsum_mul_left]
    exact tsum_of_norm_bounded (hdN.mul_left (ε / 2)).hasSum hbound
  rw [dist_eq, div_sub' hD.ne', abs_div, abs_of_pos hD, div_lt_iff₀ hD, mul_comm _ L]
  exact htot.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hD)

/-- The differences `1 / √n - 1 / √(n + 1)` behave like `n ^ (-3/2) / 2`. -/
private lemma tendsto_mul_sqrt_mul_sub_inv_sqrt :
    Tendsto (fun n : ℕ ↦ n * √n * ((√n)⁻¹ - (√(n + 1))⁻¹)) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun n : ℕ ↦ √(1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_add (1 : ℝ)).sqrt
  have h2 : Tendsto (fun n : ℕ ↦ 1 / ((√(1 + 1 / (n : ℝ)) + 1) * √(1 + 1 / (n : ℝ)))) atTop
      (𝓝 (1 / 2)) := by
    have := ((h1.add_const 1).mul h1).inv₀ (by norm_num : ((1 : ℝ) + 1) * 1 ≠ 0)
    norm_num at this ⊢
    exact this
  refine h2.congr' <| (eventually_gt_atTop 0).mono fun n hn ↦ ?_
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : √(1 + 1 / (n : ℝ)) = √(n + 1) / √n := by
    rw [← sqrt_div' _ hn'.le]
    congr 1
    field_simp
  have ha : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hb : 0 < √((n : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have ha2 : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
  have hb2 : √((n : ℝ) + 1) ^ 2 = n + 1 := sq_sqrt (by positivity)
  beta_reduce
  rw [hs]
  set a := √(n : ℝ)
  set b := √((n : ℝ) + 1)
  rw [← ha2]
  field_simp
  linear_combination ha2 - hb2

/-- **Tails of a series of order `n ^ (-3/2)`**: if `n √n b n → c`, then
`√N ∑_{n > N} b n → 2 c`. -/
theorem tendsto_sqrt_mul_tsum_nat_add {b : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ n * √n * b n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ √N * ∑' k, b (k + N + 1)) atTop (𝓝 (2 * c)) := by
  set d : ℕ → ℝ := fun n ↦ (√(n + 1))⁻¹ - (√(n + 1 + 1))⁻¹ with hddef
  have hd0 (n : ℕ) : 0 < d n :=
    sub_pos.2 <| inv_strictAnti₀ (sqrt_pos.2 (by positivity))
      (sqrt_lt_sqrt (by positivity) (by linarith))
  have hzero : Tendsto (fun n : ℕ ↦ (√(n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| tendsto_sqrt_atTop.comp <|
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsum (N : ℕ) : HasSum (fun k ↦ d (k + N)) (√(N + 1 : ℝ))⁻¹ := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (hd0 _).le) _).2 ?_
    have htel (m : ℕ) : ∑ k ∈ Finset.range m, d (k + N) =
        (√(N + 1 : ℝ))⁻¹ - (√((m + N : ℕ) + 1 : ℝ))⁻¹ := by
      have := Finset.sum_range_sub' (fun k : ℕ ↦ (√((k + N : ℕ) + 1 : ℝ))⁻¹) m
      simp only [zero_add] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hddef, Nat.cast_add, Nat.cast_one, add_right_comm (k : ℝ) 1]
    simp only [htel]
    simpa using (hzero.comp (tendsto_add_atTop_nat N)).const_sub (√(N + 1 : ℝ))⁻¹
  have hratio : Tendsto (fun n ↦ b (n + 1) / d n) atTop (𝓝 (2 * c)) := by
    have := (h.div tendsto_mul_sqrt_mul_sub_inv_sqrt (by norm_num)).comp (tendsto_add_atTop_nat 1)
    rw [show c / (1 / 2) = 2 * c by ring] at this
    refine this.congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n + 1 : ℕ) * √(n + 1 : ℕ) :=
      mul_pos (by positivity) (sqrt_pos.2 (by positivity))
    simp only [Function.comp_apply, Pi.div_apply, mul_div_mul_left _ _ hn.ne']
    simp only [hddef, Nat.cast_add, Nat.cast_one]
  have htail := tendsto_tsum_nat_add_div (.of_forall hd0) (by simpa using (hsum 0).summable) hratio
  have hsq : Tendsto (fun N : ℕ ↦ √N * (√(N + 1 : ℝ))⁻¹) atTop (𝓝 1) := by
    have h1 := (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
    rw [sqrt_one] at h1
    refine h1.congr fun N ↦ ?_
    rw [sqrt_div (Nat.cast_nonneg N), div_eq_mul_inv]
  have := hsq.mul htail
  rw [one_mul] at this
  refine this.congr fun N ↦ ?_
  rw [(hsum N).tsum_eq]
  have : √(N + 1 : ℝ) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  field_simp

end Real
