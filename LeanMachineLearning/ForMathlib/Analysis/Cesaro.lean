/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Cesàro averages and `liminf`

Mathlib proves that the Cesàro average of a convergent sequence converges to the same limit
(`Filter.Tendsto.cesaro`).  The Aizenman–Sims–Starr scheme
([Panchenko, 2013, §1.3, Eq. (1.49)]) needs only the one-sided statement for sequences that need
not converge: `liminf` of the averages is at least `liminf` of the sequence.

No definition of the Cesàro average is introduced: it is `(n : ℝ)⁻¹ * ∑ j ∈ range n, u j`.

## Main declarations

* `Filter.Eventually.sub_le_inv_mul_sum_range`: if `c ≤ u n` eventually, then for every `ε > 0` the
  averages are eventually at least `c - ε`; `Filter.Eventually.inv_mul_sum_range_le_add` is the
  upper-bound twin.
* `Filter.liminf_le_liminf_inv_mul_sum_range`: `liminf u ≤ liminf (n⁻¹ ∑_{j<n} u j)` for
  bounded `u`.
* `Filter.Eventually.sub_le_inv_mul_of_le_sub`, `Filter.liminf_sub_le_liminf_inv_mul`: the same
  for the increments `u (n + 1) - u n` and the average growth `n⁻¹ u n`.
* `Finset.eq_sum_Icc_sub_of_eq_zero`: telescoping `A N = ∑_{R=1}^{N} (A R - A (R - 1))` when
  `A 0 = 0`; `Filter.Tendsto.inv_mul_sum_Icc_one` is the Cesàro limit over `1, …, N`.
* `Filter.tendsto_inv_mul_sum_Icc_sum_range_of_abs_le`: blocks of `d R` terms that become
  uniformly small have vanishing averages when `∑_{R ≤ N} d R = O(N)`.
* `Filter.Tendsto.div_of_abs_sub_le`: a bounded change of `a` does not change the limit of `a / n`;
  `Filter.tendsto_natCast_div_of_le_add` is the version for natural numbers.
* `Filter.tendsto_of_abs_natCast_mul_sub_le_add_mul_sqrt`: if `|n u n - n l| ≤ B + C √n`, then
  `u n → l`.
* `Filter.Tendsto.div_natCast_of_tendsto_sub`: if `u (n+1) - u n → l`, then `u n / n → l`
  (Krzakala–Zdeborová, Chapter 1, (1.19), where `u n = log Z_n`).
* `Filter.exists_tendsto_atTop_and_tendsto_sq_sub_sq`: a sequence that grows faster than `n^{1/4}`
  and whose squares have increments that tend to `0`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Finset

/-- **Telescoping over `1, …, N`:** if `A 0 = 0`, then `A N = ∑_{R=1}^{N} (A R - A (R - 1))`. -/
theorem eq_sum_Icc_sub_of_eq_zero {G : Type*} [AddCommGroup G] {A : ℕ → G} (hA0 : A 0 = 0)
    (N : ℕ) : A N = ∑ R ∈ Icc 1 N, (A R - A (R - 1)) := by
  rw [sum_Icc_one_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_sub, hA0, sub_zero]

end Finset

namespace Filter

/-- **Cesàro averages inherit eventual lower bounds up to `ε`:** if `c ≤ u n` eventually, then for
every `ε > 0` eventually `c - ε ≤ n⁻¹ ∑_{j<n} u j`. -/
theorem Eventually.sub_le_inv_mul_sum_range {u : ℕ → ℝ} {c : ℝ} (h : ∀ᶠ n in atTop, c ≤ u n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c - ε ≤ (n : ℝ)⁻¹ * ∑ j ∈ range n, u j := by
  -- the negative part `min (u n - c) 0` vanishes eventually, so its averages tend to `0`
  have hw : Tendsto (fun n => min (u n - c) 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun n hn => (min_eq_right (sub_nonneg.2 hn)).symm)
  filter_upwards [(hw.cesaro).eventually (lt_mem_nhds (show -ε < 0 by linarith)),
    eventually_ge_atTop 1] with n hn hn1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hle : (n : ℝ)⁻¹ * ∑ j ∈ range n, min (u j - c) 0 ≤
      (n : ℝ)⁻¹ * ∑ j ∈ range n, u j - c := by
    have : (n : ℝ)⁻¹ * ∑ j ∈ range n, (u j - c) = (n : ℝ)⁻¹ * ∑ j ∈ range n, u j - c := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
    rw [← this]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => min_le_left _ _)
      (inv_nonneg.2 (Nat.cast_nonneg _))
  linarith

/-- **Cesàro averages inherit eventual upper bounds up to `ε`:** if `u n ≤ c` eventually, then for
every `ε > 0` eventually `n⁻¹ ∑_{j<n} u j ≤ c + ε`. -/
theorem Eventually.inv_mul_sum_range_le_add {u : ℕ → ℝ} {c : ℝ} (h : ∀ᶠ n in atTop, u n ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ j ∈ range n, u j ≤ c + ε := by
  filter_upwards [Eventually.sub_le_inv_mul_sum_range (u := fun n => -u n) (c := -c)
    (h.mono fun n hn => neg_le_neg hn) hε] with n hn
  simp only [sum_neg_distrib, mul_neg] at hn
  linarith

/-- **`liminf` of Cesàro averages** ([Panchenko, 2013, §1.3]): for a bounded sequence,
`liminf u ≤ liminf (n⁻¹ ∑_{j<n} u j)`. -/
theorem liminf_le_liminf_inv_mul_sum_range {u : ℕ → ℝ} (hu : IsBoundedUnder (· ≤ ·) atTop u)
    (hu' : IsBoundedUnder (· ≥ ·) atTop u) :
    liminf u atTop ≤ liminf (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, u j) atTop := by
  obtain ⟨C, hC⟩ := hu
  have hC' : ∀ᶠ n in atTop, u n ≤ C := hC
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, u j) :=
    ⟨C + 1, (Eventually.inv_mul_sum_range_le_add hC' one_pos)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : liminf u atTop - ε / 2 < liminf u atTop := by linarith
  have h2 := le_liminf_of_le hb.isCoboundedUnder_ge
    (Eventually.sub_le_inv_mul_sum_range (c := liminf u atTop - ε / 2)
      ((eventually_lt_of_lt_liminf h1 hu').mono fun n hn => hn.le) (half_pos hε))
  linarith

/-- **A lower bound for the increments is a lower bound for the average growth,** up to `ε`: if
`c ≤ u (n + 1) - u n` eventually, then for every `ε > 0` eventually `c - ε ≤ n⁻¹ u n`. -/
theorem Eventually.sub_le_inv_mul_of_le_sub {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ u (n + 1) - u n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c - ε ≤ (n : ℝ)⁻¹ * u n := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * u 0) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (u 0)
  filter_upwards [Eventually.sub_le_inv_mul_sum_range h (half_pos hε),
    h0.eventually (lt_mem_nhds (show -(ε / 2) < 0 by linarith))] with n hn hn0
  rw [sum_range_sub, mul_sub] at hn
  linarith

/-- **The `liminf` of the increments is at most the `liminf` of the average growth**
([Panchenko, 2013, §1.3]): if the increments of `u` are bounded, then
`liminf (u (n + 1) - u n) ≤ liminf (n⁻¹ u n)`. -/
theorem liminf_sub_le_liminf_inv_mul {u : ℕ → ℝ}
    (hu : IsBoundedUnder (· ≤ ·) atTop fun n => u (n + 1) - u n)
    (hu' : IsBoundedUnder (· ≥ ·) atTop fun n => u (n + 1) - u n) :
    liminf (fun n => u (n + 1) - u n) atTop ≤ liminf (fun n : ℕ => (n : ℝ)⁻¹ * u n) atTop := by
  obtain ⟨C, hC⟩ := hu
  have hC' : ∀ᶠ n in atTop, u (n + 1) - u n ≤ C := hC
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (n : ℝ)⁻¹ * u n) :=
    ⟨C + 1, (Eventually.sub_le_inv_mul_of_le_sub (u := fun n => -u n) (c := -C)
      (hC'.mono fun n hn => by linarith) one_pos).mono fun n hn => by
        rw [mul_neg] at hn
        exact neg_le_neg_iff.1 (by linarith)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : liminf (fun n => u (n + 1) - u n) atTop - ε / 2 <
    liminf (fun n => u (n + 1) - u n) atTop := by linarith
  have h2 := le_liminf_of_le hb.isCoboundedUnder_ge (Eventually.sub_le_inv_mul_of_le_sub
    ((eventually_lt_of_lt_liminf h1 hu').mono fun n hn => hn.le) (half_pos hε))
  linarith

/-- **Cesàro averages over `1, …, N`** (`Filter.Tendsto.cesaro` shifted by one). -/
theorem Tendsto.inv_mul_sum_Icc_one {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ R ∈ Icc 1 N, a R) atTop (𝓝 L) :=
  (ha.comp (tendsto_add_atTop_nat 1)).cesaro.congr fun N => by
    rw [Finset.sum_Icc_one_eq_sum_range]; rfl

/-- **Uniformly small blocks have vanishing averages.** If `∑_{R=1}^{N} d R ≤ C N` and the terms
`v R j`, `j < d R`, become uniformly small as `R → ∞`, then
`N⁻¹ ∑_{R=1}^{N} ∑_{j < d R} v R j → 0`. -/
theorem tendsto_inv_mul_sum_Icc_sum_range_of_abs_le {d : ℕ → ℕ} {C : ℝ}
    (hd : ∀ N, ∑ R ∈ Icc 1 N, (d R : ℝ) ≤ C * N) {v : ℕ → ℕ → ℝ}
    (hv : ∀ ε > 0, ∀ᶠ R in atTop, ∀ j < d R, |v R j| ≤ ε) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ R ∈ Icc 1 N, ∑ j ∈ range (d R), v R j) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (2 * (|C| + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hv δ hδ)
  let B : ℝ := ∑ R ∈ Icc 1 N₀, ∑ j ∈ range (d R), |v R j|
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * B / ε)
  filter_upwards [eventually_ge_atTop (max (N₀ + 1) (max N₁ 1))] with N hN
  have hN_gt : N₀ < N := lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_trans (le_max_left _ _) hN)
  have hN_ge1 : (N₁ : ℝ) ≤ N := by
    exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN0 : (0 : ℝ) < N :=
    Nat.cast_pos.2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hN0)]
  have hsum_le : |∑ R ∈ Icc 1 N, ∑ j ∈ range (d R), v R j| ≤ B + C * N * δ := by
    calc |∑ R ∈ Icc 1 N, ∑ j ∈ range (d R), v R j|
        ≤ ∑ R ∈ Icc 1 N, ∑ j ∈ range (d R), |v R j| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      _ = B + ∑ R ∈ Icc (N₀ + 1) N, ∑ j ∈ range (d R), |v R j| := by
          have hunion : Icc 1 N = Icc 1 N₀ ∪ Icc (N₀ + 1) N := by
            ext R; simp only [mem_Icc, mem_union]; omega
          rw [hunion, sum_union (disjoint_left.2 fun R h1 h2 => by
            simp only [mem_Icc] at h1 h2; omega)]
      _ ≤ B + ∑ R ∈ Icc (N₀ + 1) N, (d R : ℝ) * δ := by
          gcongr with R hR
          rw [mem_Icc] at hR
          calc ∑ j ∈ range (d R), |v R j| ≤ ∑ _j ∈ range (d R), δ :=
                sum_le_sum fun j hj => hN₀ R (by omega) j (mem_range.1 hj)
            _ = (d R : ℝ) * δ := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ B + ∑ R ∈ Icc 1 N, (d R : ℝ) * δ := by
          refine add_le_add_right ?_ B
          exact sum_le_sum_of_subset_of_nonneg (fun R hR => by
            simp only [mem_Icc] at hR ⊢; omega) (fun _ _ _ => by positivity)
      _ ≤ B + C * N * δ := by
          rw [← sum_mul]
          gcongr
          exact hd N
  have hB : (N : ℝ)⁻¹ * B < ε / 2 := by
    have h2 : 2 * B < N * ε := (div_lt_iff₀ hε).1 (hN₁.trans_le hN_ge1)
    rw [inv_mul_eq_div, div_lt_iff₀ hN0]; linarith
  have htail : (N : ℝ)⁻¹ * (C * N * δ) ≤ ε / 2 := by
    calc (N : ℝ)⁻¹ * (C * N * δ) = C * δ := by field_simp
      _ ≤ (|C| + 1) * δ := by gcongr; linarith [le_abs_self C]
      _ = ε / 2 := by rw [hδ_def]; field_simp
  calc (N : ℝ)⁻¹ * |∑ R ∈ Icc 1 N, ∑ j ∈ range (d R), v R j|
      ≤ (N : ℝ)⁻¹ * (B + C * N * δ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hN0.le)
    _ = (N : ℝ)⁻¹ * B + (N : ℝ)⁻¹ * (C * N * δ) := mul_add _ _ _
    _ < ε := by linarith

/-- A bounded change of the numerator does not change the limit of a quotient whose denominator
tends to infinity. -/
theorem Tendsto.div_of_abs_sub_le {ι : Type*} {l : Filter ι} {a b n : ι → ℝ} {c R : ℝ}
    (h : Tendsto (fun i => a i / n i) l (𝓝 c)) (hn : Tendsto n l atTop)
    (hab : ∀ i, |b i - a i| ≤ R) : Tendsto (fun i => b i / n i) l (𝓝 c) := by
  have h0 : Tendsto (fun i => (b i - a i) / n i) l (𝓝 0) := by
    refine squeeze_zero_norm' ((hn.eventually_gt_atTop 0).mono fun i hi => ?_)
      (hn.const_div_atTop R)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hi]
    exact div_le_div_of_nonneg_right (hab i) hi.le
  simpa [sub_div] using h0.add h

/-- A bounded change of the natural number `m i` does not change the limit of `m i / d i` if
`d i → ∞`. -/
theorem tendsto_natCast_div_of_le_add {ι : Type*} {l : Filter ι} {m m' : ι → ℕ} {d : ι → ℝ}
    {a : ℝ} {R : ℕ} (hd : Tendsto d l atTop) (hm : Tendsto (fun i => (m i : ℝ) / d i) l (𝓝 a))
    (h : ∀ i, m' i ≤ m i + R) (h' : ∀ i, m i ≤ m' i + R) :
    Tendsto (fun i => (m' i : ℝ) / d i) l (𝓝 a) := by
  refine hm.div_of_abs_sub_le hd (R := R) fun i => ?_
  have h1 : (m' i : ℝ) ≤ m i + R := by exact_mod_cast h i
  have h2 : (m i : ℝ) ≤ m' i + R := by exact_mod_cast h' i
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A constant added to a denominator that tends to infinity does not change the limit of the
quotient. -/
theorem Tendsto.div_add_const {ι : Type*} {l : Filter ι} {a n : ι → ℝ} {p : ℝ}
    (h : Tendsto (fun i => a i / n i) l (𝓝 p)) (hn : Tendsto n l atTop) (c : ℝ) :
    Tendsto (fun i => a i / (n i + c)) l (𝓝 p) := by
  have hnc := tendsto_atTop_add_const_right l c hn
  have h1 := h.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hnc.const_div_atTop c))
  rw [sub_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0, hnc.eventually_gt_atTop 0] with i h h'
  field_simp
  ring

/-- **Convergent increments give a convergent average** (Stolz–Cesàro): if `u (n+1) - u n → l`,
then `u n / n → l`. The converse fails: `u n = (-1) ^ n` has `u n / n → 0`. -/
theorem Tendsto.div_natCast_of_tendsto_sub {u : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 l) := by
  have := h.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (u 0))
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [sum_range_sub]
  ring

/-- **A sequence that grows faster than `N^{1/4}` and whose squares have vanishing increments**:
`s N = N^{1/3}`. This is the weight of the perturbation in the proof of the Parisi formula
(Panchenko, Section 3.6). The first property gives the Ghirlanda–Guerra identities, and the second
one makes the perturbation negligible in the increments of the free energy. -/
theorem exists_tendsto_atTop_and_tendsto_sq_sub_sq :
    ∃ s : ℕ → ℝ, (∀ N, 0 ≤ s N) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) / s N ^ 4) atTop (𝓝 0) ∧
      Tendsto (fun N => s (N + 1) ^ 2 - s N ^ 2) atTop (𝓝 0) := by
  have hc : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : ∀ N k : ℕ, ((N : ℝ) ^ (1 / 3 : ℝ)) ^ k = (N : ℝ) ^ ((k : ℝ) / 3) := fun N k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul N.cast_nonneg]
    ring_nf
  refine ⟨fun N => (N : ℝ) ^ (1 / 3 : ℝ), fun N => by positivity,
    (tendsto_rpow_atTop (by norm_num)).comp hc, ?_, ?_⟩
  · have h := ((tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).comp hc).const_mul 2
    rw [mul_zero] at h
    refine squeeze_zero' (.of_forall fun N => by positivity) ?_ h
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    have hN0 : (0 : ℝ) < N := by linarith
    rw [hp, div_le_iff₀ (by positivity), Function.comp_apply, mul_assoc, ← Real.rpow_add hN0]
    norm_num
    linarith
  · have h := ((tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).comp hc)
    refine squeeze_zero' (.of_forall fun N => sub_nonneg.2 ?_) ?_ h
    · push_cast
      gcongr
      linarith
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 := rpow_one_add_le_one_add_mul_self (s := (N : ℝ)⁻¹) (p := 2 / 3)
      (by linarith [inv_pos.2 hN0]) (by norm_num) (by norm_num)
    have h2 : ((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) =
        (N : ℝ) ^ (2 / 3 : ℝ) * (1 + (N : ℝ)⁻¹) ^ (2 / 3 : ℝ) := by
      rw [← Real.mul_rpow hN0.le (by positivity)]
      push_cast
      congr 1
      field_simp
    have h3 : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hN0]
      norm_num
    simp only [hp, Function.comp_apply]
    push_cast at h2 ⊢
    rw [h2]
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) by positivity)
    have h5 : 0 ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    nlinarith

/-- A sequence with increments that tend to `0` is `o(N)`, and its increments over `n` steps tend to
`0`. -/
theorem tendsto_add_sub_and_div_natCast_add {u : ℕ → ℝ}
    (hu : Tendsto (fun N => u (N + 1) - u N) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun N => u (N + n) - u N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => u N / (N + n)) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      have h := (hu.comp (tendsto_add_atTop_nat n)).add ih
      rw [add_zero] at h
      exact h.congr fun N => by simp only [Function.comp_apply, add_assoc]; ring
  · have h1 := Tendsto.div_natCast_of_tendsto_sub hu
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) / (N + n)) atTop (𝓝 1) := by
      exact tendsto_natCast_div_add_atTop (n : ℝ)
    have h := h1.mul h2
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp

/-- If `N u_N` is within `B + C √N` of `N l` for all large `N`, then `u_N → l`. -/
theorem tendsto_of_abs_natCast_mul_sub_le_add_mul_sqrt {u : ℕ → ℝ} {l B C : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, |N * u N - N * l| ≤ B + C * √N) : Tendsto u atTop (𝓝 l) := by
  have h1 : Tendsto (fun N : ℕ => B / N + C / √(N : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat B).add (Tendsto.div_atTop tendsto_const_nhds
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun N => dist_nonneg) ?_ h1)
  filter_upwards [h, eventually_gt_atTop 0] with N hN hN0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [← mul_sub, abs_mul, abs_of_pos hN0] at hN
  have heq : B / N + C / √(N : ℝ) = (B + C * √N) / N := by
    field_simp
    linear_combination (-C) * Real.mul_self_sqrt hN0.le
  rw [Real.dist_eq, heq, le_div_iff₀ hN0]
  linarith

end Filter
