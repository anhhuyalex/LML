/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import Mathlib.Algebra.BigOperators.Field

/-!
# Lower bounds for the growth of a function of two integers along a ray

The free energy of a system with `n` sites and `m` interactions grows linearly along the rays
`m ≈ α n`. A cavity argument gives a lower bound for the sum of the increment for one more site and
`α` times the increment for one more interaction. This file deduces the lower bound for the growth
rate. The two increments are needed only for the same pair `(n, m)`, so no comparison of the systems
at successive steps is necessary.

## Main results

* `Filter.Eventually.sub_le_inv_mul_of_le_add_mul`: if `P ≤ ΔₙF + α ΔₘF` eventually, then
  `P - ε ≤ F n m / n` eventually, along the pairs with `n → ∞` and `m / n → α`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Filter

/-- A real sequence with increments of size at most `B` changes by at most `k B` in `k` steps. -/
private theorem abs_add_sub_le_mul {u : ℕ → ℝ} {B : ℝ} (h : ∀ j, |u (j + 1) - u j| ≤ B) (m k : ℕ) :
    |u (m + k) - u m| ≤ k * B := by
  rw [abs_sub_comm, ← Real.dist_eq]
  refine (dist_le_Ico_sum_of_dist_le (f := u) (d := fun _ => B) (m.le_add_right k)
    fun {j} _ _ => by rw [dist_comm, Real.dist_eq]; exact h j).trans_eq (by simp)

/-- The sum of `d` terms of a sequence with small increments that starts near `c`. -/
private theorem abs_sum_window_sub_mul_le {u : ℕ → ℝ} {c B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, |u (j + 1) - u j| ≤ B) (h0 : |u 0 - c| ≤ B) (d : ℕ) :
    |∑ j ∈ range d, u j - d * c| ≤ d ^ 2 * B := by
  have h1 (j : ℕ) : |u j - c| ≤ (j + 1) * B := by
    have h2 := abs_add_sub_le_mul h 0 j
    rw [zero_add] at h2
    linarith [abs_sub_le (u j) (u 0) c]
  have h2 : ∑ j ∈ range d, u j - d * c = ∑ j ∈ range d, (u j - c) := by simp
  rw [h2]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => d * B) fun j hj => ?_).trans ?_)
  · have : (j : ℝ) + 1 ≤ d := by exact_mod_cast mem_range.1 hj
    exact (h1 j).trans (mul_le_mul_of_nonneg_right this hB)
  · simp only [sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)

/-- **Growth along a ray from an inequality for the two increments.** Let `F n m` be real numbers
with increments of size at most `B` in `m`. Let `l` be the filter of the pairs `(n, m)` with
`n → ∞` and `m / n → α`, where `α ≥ 0`. Assume that eventually along `l` the increments in `n` are
bounded and
`P ≤ (F (n + 1) m - F n m) + α (F n (m + 1) - F n m)`.
Then `F n m / n` is eventually at least `P - ε`, for every `ε > 0`.

If `α` is an integer and the increments in `m` do not depend on `n` and `m`, this is a telescoping
sum along `m = α n`. In general, replace `F n m` by its mean over a window of `K` values of `m`. The
mean `V n m` of the increments in `m` over the window is `(F n (m + K) - F n m) / K`, so it changes
by `O(1 / K)` in every step. Hence `∑ n, (⌊α (n + 1)⌋ - ⌊α n⌋ - α) V n ⌊α n⌋` is small compared with
the number of terms, by summation by parts. -/
theorem Eventually.sub_le_inv_mul_of_le_add_mul {F : ℕ → ℕ → ℝ} {α P B C : ℝ} (hα : 0 ≤ α)
    {l : Filter (ℕ × ℕ)}
    (hl : l = Filter.comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α))
    (hB : ∀ n m, |F n (m + 1) - F n m| ≤ B)
    (hC : ∀ᶠ p in l, |F (p.1 + 1) p.2 - F p.1 p.2| ≤ C)
    (h : ∀ᶠ p in l, P ≤ F (p.1 + 1) p.2 - F p.1 p.2 + α * (F p.1 (p.2 + 1) - F p.1 p.2))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in l, P - ε ≤ (p.1 : ℝ)⁻¹ * F p.1 p.2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  let M : ℕ → ℕ := fun n => ⌊α * n⌋₊
  let e : ℕ → ℝ := fun n => M n - α * n
  have he (n : ℕ) : e n ∈ Set.Icc (-1) 0 := by
    have h1 := Nat.floor_le (mul_nonneg hα n.cast_nonneg)
    have h2 := Nat.lt_floor_add_one (α * n)
    exact ⟨by simp only [e, M]; linarith, by simp only [e, M]; linarith⟩
  have hdiag (k : ℕ) : Tendsto (fun n => (n, M n + k)) atTop l := by
    rw [hl]
    refine tendsto_comap_iff.2 (tendsto_id.prodMk ?_)
    have h1 := (tendsto_nat_floor_mul_div_atTop hα).comp tendsto_natCast_atTop_atTop
    have h2 := h1.add (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    simpa [Function.comp_def, M, add_div] using h2
  have hBk (n m k : ℕ) : |F n (m + k) - F n m| ≤ k * B := abs_add_sub_le_mul (hB n) m k
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := ((hdiag 0).eventually hC).exists
    exact (abs_nonneg _).trans hn
  -- the width of the window
  obtain ⟨E, hE⟩ : ∃ E, E = (α + 1) ^ 2 * (2 * (B + C)) +
      (α * (2 * C) + 2 * C + (α + 1) * (2 * B)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (E / (ε / 4))
  have hK0 : (0 : ℝ) < K := (by positivity : 0 ≤ E / (ε / 4)).trans_lt hK
  have hKE : E / K ≤ ε / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hK
    rw [div_le_iff₀ hK0]; linarith
  let V : ℕ → ℕ → ℝ := fun n m => (F n (m + K) - F n m) / K
  have hVB (n m : ℕ) : |V n m| ≤ B := by
    simp only [V, abs_div, Nat.abs_cast]
    rw [div_le_iff₀ hK0, mul_comm]; exact hBk n m K
  have hVm (n m : ℕ) : |V n (m + 1) - V n m| ≤ 2 * B / K := by
    simp only [V]
    rw [← sub_div, abs_div, Nat.abs_cast]
    gcongr
    have h1 := abs_le.1 (hB n (m + K))
    have h2 := abs_le.1 (hB n m)
    rw [show m + 1 + K = m + K + 1 by ring]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  let G : ℕ → ℝ := fun n => (∑ k ∈ range K, F n (M n + k)) / K - e n * V n (M n)
  have hstep : ∀ᶠ n in atTop, P - ε / 4 ≤ G (n + 1) - G n := by
    have h1 : ∀ᶠ n in atTop, ∀ k ∈ range (K + 1), |F (n + 1) (M n + k) - F n (M n + k)| ≤ C :=
      (eventually_all_finset _).2 fun k _ => (hdiag k).eventually hC
    have h2 : ∀ᶠ n in atTop, ∀ k ∈ range K, P ≤ F (n + 1) (M n + k) - F n (M n + k) +
        α * (F n (M n + k + 1) - F n (M n + k)) :=
      (eventually_all_finset _).2 fun k _ => (hdiag k).eventually h
    filter_upwards [h1, h2] with n h1 h2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show M n ≤ M (n + 1) by
      refine Nat.floor_le_floor ?_; push_cast; nlinarith)
    have hdα : (d : ℝ) = α + (e (n + 1) - e n) := by
      simp only [e, hd]; push_cast; ring
    have hd1 : (d : ℝ) ≤ α + 1 := by linarith [(he n).1, (he (n + 1)).2]
    -- the averaged pattern increment changes slowly
    have hVn : |V (n + 1) (M n) - V n (M n)| ≤ 2 * C / K := by
      simp only [V]
      rw [← sub_div, abs_div, Nat.abs_cast]
      gcongr
      have h3 := abs_le.1 (h1 K (by simp))
      have h4 := abs_le.1 (h1 0 (by simp))
      simp only [add_zero] at h4
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hsum := abs_le.1 (abs_sum_window_sub_mul_le (u := fun j => V (n + 1) (M n + j))
      (c := V n (M n)) (B := 2 * (B + C) / K) (by positivity) (fun j => (hVm _ _).trans (by
        gcongr; linarith)) (by
          simp only [add_zero]; exact hVn.trans (by gcongr; linarith)) d)
    have hV' : |V (n + 1) (M (n + 1)) - V n (M n)| ≤ (2 * C + (α + 1) * (2 * B)) / K := by
      have h3 := abs_add_sub_le_mul (hVm (n + 1)) (M n) d
      have h4 := abs_le.1 h3
      have h5 := abs_le.1 hVn
      have h6 : (d : ℝ) * (2 * B / K) ≤ (α + 1) * (2 * B / K) := by gcongr
      have h7 : (2 * C + (α + 1) * (2 * B)) / K = 2 * C / K + (α + 1) * (2 * B / K) := by ring
      rw [hd, h7]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    -- the two parts of the increment of the window mean
    have hA1 : (∑ k ∈ range K, F (n + 1) (M (n + 1) + k)) / K -
        (∑ k ∈ range K, F (n + 1) (M n + k)) / K = ∑ j ∈ range d, V (n + 1) (M n + j) := by
      rw [← sub_div, ← sum_div]
      congr 1
      have h3 := sum_range_add (fun k => F (n + 1) (M n + k)) d K
      have h4 := sum_range_add (fun k => F (n + 1) (M n + k)) K d
      rw [add_comm K d] at h4
      simp only [hd, sum_sub_distrib]
      have h5 : ∑ x ∈ range d, F (n + 1) (M n + x + K) =
          ∑ x ∈ range d, F (n + 1) (M n + (K + x)) :=
        sum_congr rfl fun x _ => by congr 1; ring
      simp only [add_assoc] at h3 h4 h5 ⊢
      linarith
    have hA2 : P ≤ (∑ k ∈ range K, F (n + 1) (M n + k)) / K - (∑ k ∈ range K, F n (M n + k)) / K +
        α * V n (M n) := by
      have h3 := sum_le_sum h2
      have h4 := sum_range_sub (fun k => F n (M n + k)) K
      simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum]
        at h3 h4
      simp only [V]
      rw [← sub_div, mul_div_assoc', ← add_div, le_div_iff₀ hK0]
      simp only [← add_assoc, add_zero] at h3 h4 ⊢
      rw [h4] at h3
      linarith
    have hd2 : (d : ℝ) ^ 2 * (2 * (B + C) / K) ≤ (α + 1) ^ 2 * (2 * (B + C)) / K := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.cast_nonneg hd1 2)
        (by positivity)).trans_eq (by ring)
    have he1 : |e (n + 1) * (V (n + 1) (M (n + 1)) - V n (M n))| ≤
        (2 * C + (α + 1) * (2 * B)) / K := by
      rw [abs_mul]
      have : |e (n + 1)| ≤ 1 := abs_le.2 ⟨(he _).1, (he _).2.trans zero_le_one⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) this).trans hV'
    have h8 : E / K = (α + 1) ^ 2 * (2 * (B + C)) / K + (2 * C + (α + 1) * (2 * B)) / K +
        α * (2 * C) / K := by rw [hE]; ring
    have h9 : 0 ≤ α * (2 * C) / K := by positivity
    have h10 := abs_le.1 he1
    have h11 : (d : ℝ) * V n (M n) = α * V n (M n) + (e (n + 1) - e n) * V n (M n) := by
      rw [hdα]; ring
    simp only [G]
    linarith [hsum.1]
  -- comparison of `G n` with `F n m`
  have hG := Eventually.sub_le_inv_mul_of_le_sub hstep (show 0 < ε / 4 by positivity)
  have hl' : Tendsto (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) l (atTop ×ˢ 𝓝 α) := by
    rw [hl]; exact tendsto_comap
  have hfst : Tendsto Prod.fst l atTop :=
    (tendsto_fst (f := atTop) (g := 𝓝 α)).comp hl'
  have hrat : Tendsto (fun p : ℕ × ℕ => (p.2 : ℝ) / p.1) l (𝓝 α) :=
    (tendsto_snd (f := atTop) (g := 𝓝 α)).comp hl'
  have h0 : Tendsto (fun p : ℕ × ℕ => B * |(p.2 : ℝ) / p.1 - α| +
      (K * B + 2 * B) * ((p.1 : ℝ))⁻¹) l (𝓝 0) := by
    have h1 := ((hrat.sub_const α).abs.const_mul B).add
      ((tendsto_inv_atTop_nhds_zero_nat.comp hfst).const_mul (K * B + 2 * B))
    simpa using h1
  filter_upwards [hfst.eventually hG, hfst.eventually (eventually_gt_atTop 0),
    h0.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with p hp hp0 hpe
  have hp0' : (0 : ℝ) < p.1 := by exact_mod_cast hp0
  have hBm (m m' : ℕ) : |F p.1 m - F p.1 m'| ≤ |(m : ℝ) - m'| * B := by
    rcases le_total m m' with hm | hm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [abs_sub_comm]
      simpa using hBk p.1 m k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      simpa using hBk p.1 m' k
  have h1 : G p.1 ≤ F p.1 (M p.1) + (K * B + B) := by
    have h2 : (∑ k ∈ range K, F p.1 (M p.1 + k)) / K ≤ F p.1 (M p.1) + K * B := by
      rw [div_le_iff₀ hK0]
      refine (sum_le_card_nsmul _ _ (F p.1 (M p.1) + K * B) fun k hk => ?_).trans_eq (by
        rw [card_range, nsmul_eq_mul, mul_comm])
      have h3 := (abs_le.1 (hBk p.1 (M p.1) k)).2
      have h4 : (k : ℝ) * B ≤ K * B := by
        gcongr; exact (mem_range.1 hk).le
      linarith
    have h3 : |e p.1 * V p.1 (M p.1)| ≤ B := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 ⟨(he _).1, (he _).2.trans zero_le_one⟩)).trans (hVB _ _)
    simp only [G]
    linarith [(abs_le.1 h3).1]
  have h2 : F p.1 (M p.1) - F p.1 p.2 ≤ (p.1 * |(p.2 : ℝ) / p.1 - α| + 1) * B := by
    refine (le_abs_self _).trans ((hBm _ _).trans (mul_le_mul_of_nonneg_right ?_ hB0))
    have h3 : (p.1 : ℝ) * |(p.2 : ℝ) / p.1 - α| = |(p.2 : ℝ) - α * p.1| := by
      rw [← abs_of_pos hp0', ← abs_mul, abs_of_pos hp0']; congr 1; field_simp
    have h4 := abs_le.2 ⟨(he p.1).1, (he p.1).2.trans zero_le_one⟩
    rw [h3, show (M p.1 : ℝ) - p.2 = e p.1 - (p.2 - α * p.1) by simp only [e]; ring]
    linarith [abs_sub (e p.1) ((p.2 : ℝ) - α * p.1)]
  have h3 : (p.1 : ℝ)⁻¹ * G p.1 ≤ (p.1 : ℝ)⁻¹ * F p.1 p.2 + (B * |(p.2 : ℝ) / p.1 - α| +
      (K * B + 2 * B) * ((p.1 : ℝ))⁻¹) := by
    have h4 : G p.1 ≤ F p.1 p.2 + ((p.1 * |(p.2 : ℝ) / p.1 - α| + 1) * B + (K * B + B)) := by
      linarith
    refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hp0'.le)).trans_eq ?_
    field_simp
    ring
  linarith

end Filter
