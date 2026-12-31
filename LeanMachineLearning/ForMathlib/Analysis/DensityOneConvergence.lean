/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ConstantSum
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Convergence outside a set of density zero

A set `A` of natural numbers has density zero if `#(A ∩ {0, …, N - 1}) / N → 0`. If a real sequence
is asymptotically nonnegative and its Cesàro averages are small, then the sequence is small outside
a set of small upper density, by Markov's inequality for the averages. A diagonal argument then
gives one set of density one along which the sequence converges.

No definition of the density is introduced: it is written as `(A ∩ Set.Iio N).ncard / N`.

## Main results

* `Filter.eventually_ncard_le_mul_of_cesaro_le`: Markov's inequality for Cesàro averages.
* `Filter.eventually_ncard_le_mul_of_eventually_imp`: density bounds only depend on large elements.
* `Filter.exists_compl_density_zero_of_forall_ncard_le`: the diagonal argument.
* `Filter.exists_compl_density_zero_tendsto_of_le_of_cesaro`: a sequence that is asymptotically at
  least `c`, with averages that tend to `c`, converges to `c` outside a set of density zero.
* `Filter.infinite_inter_of_compl_density_zero`: a set that does not have density zero meets a set
  of density one in infinitely many points.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Filter

/-- The number of elements of `A` below `N` as a sum of indicators. -/
theorem sum_range_indicator_one_eq_ncard (A : Set ℕ) (N : ℕ) :
    ∑ n ∈ range N, A.indicator (fun _ => (1 : ℝ)) n = (A ∩ Set.Iio N).ncard := by
  classical
  have h : A ∩ Set.Iio N = ((range N).filter (· ∈ A) : Finset ℕ) := by
    ext n; simp [and_comm]
  rw [h, Set.ncard_coe_finset, card_filter]
  push_cast
  exact sum_congr rfl fun n _ => by simp [Set.indicator_apply]

/-- **Markov's inequality for Cesàro averages.** Let `u` be asymptotically nonnegative, with
averages that are eventually at most `c`. If eventually `u n ≥ η` for `n ∈ A`, then the upper
density of `A` is at most `c / η`. -/
theorem eventually_ncard_le_mul_of_cesaro_le {u : ℕ → ℝ} {A : Set ℕ} {c η δ : ℝ}
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ u n)
    (hc : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ n ∈ range N, u n ≤ c)
    (hA : ∀ᶠ n in atTop, n ∈ A → η ≤ u n) (hη : 0 < η) (hδ : c < δ * η) :
    ∀ᶠ N : ℕ in atTop, ((A ∩ Set.Iio N).ncard : ℝ) ≤ δ * N := by
  have hε : 0 < (δ * η - c) / 2 := by linarith
  have h1 : ∀ᶠ n in atTop, -((δ * η - c) / 2) ≤ u n - η * A.indicator (fun _ => (1 : ℝ)) n := by
    filter_upwards [hu _ hε, hA] with n h1 h2
    by_cases hn : n ∈ A
    · simpa [hn] using (neg_nonpos.2 hε.le).trans (sub_nonneg.2 (h2 hn))
    · simpa [hn] using h1
  filter_upwards [h1.sub_le_inv_mul_sum_range hε, hc, eventually_gt_atTop 0] with N h1 h2 hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [sum_sub_distrib, ← mul_sum, sum_range_indicator_one_eq_ncard, mul_sub] at h1
  have h3 : (N : ℝ)⁻¹ * (η * (A ∩ Set.Iio N).ncard) ≤ δ * η := by linarith
  rw [inv_mul_le_iff₀ hN'] at h3
  exact le_of_mul_le_mul_left (by linarith) hη

/-- An upper bound for the density of `A'` is one for the density of `A`, up to any `δ' - δ > 0`, if
all large elements of `A` are in `A'`. -/
theorem eventually_ncard_le_mul_of_eventually_imp {A A' : Set ℕ} {δ δ' : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, ((A' ∩ Set.Iio N).ncard : ℝ) ≤ δ * N)
    (hA : ∀ᶠ n in atTop, n ∈ A → n ∈ A') (hδ : δ < δ') :
    ∀ᶠ N : ℕ in atTop, ((A ∩ Set.Iio N).ncard : ℝ) ≤ δ' * N := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hA
  filter_upwards [h, (tendsto_natCast_atTop_atTop.const_mul_atTop
    (sub_pos.2 hδ)).eventually_ge_atTop (n₀ : ℝ)] with N h1 h2
  have hsub : A ∩ Set.Iio N ⊆ (A' ∩ Set.Iio N) ∪ Set.Iio n₀ := fun n hn =>
    (lt_or_ge n n₀).elim .inr fun h => .inl ⟨hn₀ n h hn.1, hn.2⟩
  have h3 : ((A ∩ Set.Iio N).ncard : ℝ) ≤ (A' ∩ Set.Iio N).ncard + n₀ := by
    exact_mod_cast (Set.ncard_le_ncard hsub (((Set.finite_Iio N).inter_of_right _).union
      (Set.finite_Iio n₀))).trans ((Set.ncard_union_le _ _).trans_eq (by
        rw [Set.ncard_eq_toFinset_card' (Set.Iio n₀)]; simp))
  linarith

/-- **One set of density one for countably many conditions.** If `{n | ε ≤ a n}` has density zero
for every `ε > 0`, then `a` is asymptotically at most zero along one set `J` whose complement has
density zero. -/
theorem exists_compl_density_zero_of_forall_ncard_le {a : ℕ → ℝ}
    (h : ∀ ε > 0, ∀ δ > 0, ∀ᶠ N : ℕ in atTop, (({n | ε ≤ a n} ∩ Set.Iio N).ncard : ℝ) ≤ δ * N) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ n in atTop ⊓ 𝓟 J, a n < ε := by
  obtain ⟨K, hK, hKN⟩ := extraction_forall_of_eventually' (P := fun k K => ∀ N ≥ K,
      (({n | 1 / ((k : ℝ) + 1) ≤ a n} ∩ Set.Iio N).ncard : ℝ) ≤ 1 / ((k : ℝ) + 1) * N) fun k => by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h _ (Nat.one_div_pos_of_nat (n := k)) _
      (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨K, fun K' hK' N hN => hK N (hK'.trans hN)⟩
  refine ⟨{n | ∀ k, K k ≤ n → a n < 1 / ((k : ℝ) + 1)}, ?_, fun ε hε => ?_⟩
  · refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
    refine ⟨K k₀ + 1, fun N hN => ?_⟩
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    -- the last threshold below `N`
    obtain ⟨k, hk, hk'⟩ : ∃ k, K k ≤ N ∧ N < K (k + 1) := by
      by_contra! hcon
      have hall (k : ℕ) : K k ≤ N := by
        induction k with
        | zero => exact (hK.monotone k₀.zero_le).trans (by omega)
        | succ k ih => exact hcon k ih
      exact absurd (hall (N + 1)) (not_le.2 (N.lt_succ_self.trans_le (hK.id_le _)))
    have hkk : k₀ ≤ k := Nat.lt_succ_iff.1 (hK.lt_iff_lt.1 (by omega : K k₀ < K (k + 1)))
    have hsub : {n | ∀ k, K k ≤ n → a n < 1 / ((k : ℝ) + 1)}ᶜ ∩ Set.Iio N ⊆
        {n | 1 / ((k : ℝ) + 1) ≤ a n} ∩ Set.Iio N := by
      rintro n ⟨hn, hnN⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hn
      obtain ⟨j, hj, hja⟩ := hn
      have hjk : j ≤ k :=
        Nat.lt_succ_iff.1 (hK.lt_iff_lt.1 (hj.trans_lt ((Set.mem_Iio.1 hnN).trans hk')))
      exact ⟨(Nat.one_div_le_one_div hjk).trans hja, hnN⟩
    have h1 := (Nat.cast_le (α := ℝ)).2
      (Set.ncard_le_ncard hsub ((Set.finite_Iio N).inter_of_right _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hN0]
    exact (h1.trans (hKN k N hk)).trans_lt
      (mul_lt_mul_of_pos_right ((Nat.one_div_le_one_div hkk).trans_lt hk₀) hN0)
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [mem_inf_of_left (eventually_ge_atTop (K k)),
      mem_inf_of_right (mem_principal_self _)] with n hn hnJ
    exact (hnJ k hn).trans hk

/-- **Asymptotic lower bounds that are tight on average.** If `u` is asymptotically at least `c` and
its Cesàro averages tend to `c`, then `u` converges to `c` along a set whose complement has density
zero. -/
theorem exists_compl_density_zero_tendsto_of_le_of_cesaro {u : ℕ → ℝ} {c : ℝ}
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, c - ε ≤ u n)
    (hc : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, u n) atTop (𝓝 c)) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      Tendsto u (atTop ⊓ 𝓟 J) (𝓝 c) := by
  obtain ⟨J, hJ, h⟩ := exists_compl_density_zero_of_forall_ncard_le (a := fun n => u n - c)
    fun ε hε δ hδ => by
      refine eventually_ncard_le_mul_of_cesaro_le (u := fun n => u n - c) (c := δ * ε / 2)
        (fun ε' hε' => (hu ε' hε').mono fun n hn => by linarith) ?_
        (.of_forall fun n hn => hn) hε (half_lt_self (mul_pos hδ hε))
      filter_upwards [hc.eventually_lt_const (lt_add_of_pos_right c (half_pos (mul_pos hδ hε))),
        eventually_ne_atTop 0] with N hN hN0
      have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
      rw [inv_natCast_mul_sum_sub_const (card_range N) hN0']
      linarith
  refine ⟨J, hJ, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [h ε hε, mem_inf_of_left (hu (ε / 2) (half_pos hε))] with n h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **A set that does not have density zero meets a set of density one in infinitely many
points.** -/
theorem infinite_inter_of_compl_density_zero {A J : Set ℕ}
    (hA : ¬ Tendsto (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0))
    (hJ : Tendsto (fun N : ℕ => ((Jᶜ ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0)) :
    (A ∩ J).Infinite := by
  refine fun hfin => hA ?_
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((A ∩ J).ncard : ℝ)).add hJ
  rw [add_zero] at h
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ N.cast_nonneg
  have hsub : A ∩ Set.Iio N ⊆ (A ∩ J) ∪ (Jᶜ ∩ Set.Iio N) := fun n hn => by
    by_cases h : n ∈ J
    · exact .inl ⟨hn.1, h⟩
    · exact .inr ⟨h, hn.2⟩
  exact_mod_cast (Set.ncard_le_ncard hsub (hfin.union ((Set.finite_Iio N).inter_of_right _))).trans
    (Set.ncard_union_le _ _)

/-- A set of density one does not have density zero. -/
theorem not_tendsto_ncard_of_compl_density_zero {J : Set ℕ}
    (hJ : Tendsto (fun N : ℕ => ((Jᶜ ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0)) :
    ¬ Tendsto (fun N : ℕ => ((J ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0) := fun h => by
  have h2 := h.add hJ
  refine zero_ne_one ((add_zero (0 : ℝ)).symm.trans (tendsto_nhds_unique h2
    (tendsto_const_nhds.congr' ?_)))
  filter_upwards [eventually_ne_atTop 0] with N hN
  have h3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iio N) J (Set.finite_Iio N)
  rw [Set.inter_comm, Set.sdiff_eq, Set.inter_comm _ Jᶜ, Set.ncard_eq_toFinset_card' (Set.Iio N),
    Set.toFinset_Iio, Nat.card_Iio] at h3
  rw [← add_div, ← Nat.cast_add, h3, div_self (Nat.cast_ne_zero.2 hN)]

end Filter
