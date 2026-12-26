/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinomialEntropy
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MultinomialEntropy
public import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
public import LeanMachineLearning.ForMathlib.Combinatorics.SetFamily.LogSupermodularCopies
public import LeanMachineLearning.ForMathlib.Data.Nat.Choose.MultinomialWords
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Bethe lower bound for log-supermodular binary graphical models

For a binary graphical model with positive log-supermodular factors, the Bethe functional of any
locally consistent pseudomarginals is at most `log Z` (N. Ruozzi, *The Bethe partition function of
log-supermodular graphical models*, NIPS 2012).  Configurations are sets `s : Finset ι` of the
variables equal to `1`, and the factor `a` depends on `s ∩ N a`.

The proof goes through lifts.  An `M`-lift of the model takes `M` copies of each variable and
factor, and joins the copy `c` of the factor `a` to the copy `τ a i c` of the variable `i`; in the
configuration `x` of the lift this copy of the factor sees `{i | i ∈ x (τ a i c)}`.

* Every `M`-lift has partition function at most `Z ^ M` (`Finset.sum_prod_perm_le_pow`), by
  Ruozzi's inequality, `Finset.sum_le_pow_sum_of_le_prod_filter_lt_card`.
* The mean partition function of a uniform `M`-lift is at least `exp (M Φ + o(M))`, where `Φ` is the
  Bethe functional: count the configurations in which the empirical laws of the copies are the
  pseudomarginals (P. Vontobel, *Counting in graph covers*, 2013).  This half holds for any positive
  factors.

## Main results

* `Finset.sum_prod_perm_le_pow`: the partition function of a lift;
* `Finset.bethe_le_log_sum_prod`: the Bethe lower bound.
-/

@[expose] public section

open Finset Filter Real
open scoped Nat Topology

namespace Finset

variable {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A]

/-- **The partition function of a lift** of a log-supermodular model is at most `Z ^ M`. -/
theorem sum_prod_perm_le_pow (w : A → Finset ι → ℝ) (h0 : ∀ a s, 0 < w a s)
    (h : ∀ a s t, w a s * w a t ≤ w a (s ∪ t) * w a (s ∩ t))
    (τ : A → ι → Equiv.Perm κ) :
    ∑ x : κ → Finset ι, ∏ a, ∏ c, w a {i | i ∈ x (τ a i c)} ≤
      (∑ s, ∏ a, w a s) ^ Fintype.card κ := by
  -- a lift permutes the copies of each variable, so it does not change the order statistics
  have hperm (σ : ι → Equiv.Perm κ) (x : κ → Finset ι) (j : ℕ) :
      (univ.filter fun i => j < #{c | i ∈ (univ.filter fun i' => i' ∈ x (σ i' c))}) =
        univ.filter fun i => j < #{c | i ∈ x c} := by
    refine filter_congr fun i _ => ?_
    rw [card_equiv (σ i) (t := {c | i ∈ x c}) fun c => by simp]
  have key := sum_le_pow_sum_of_le_prod_filter_lt_card (κ := κ) (univ : Finset ι)
    (fun s => ∏ a, w a s) (fun x => ∏ a, ∏ c, w a {i | i ∈ x (τ a i c)})
    (fun s _ => prod_pos fun a _ => h0 a s)
    (fun s _ t _ => by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun a _ => (mul_pos (h0 a s) (h0 a t)).le) fun a _ => h a s t)
    (fun x _ => prod_pos fun a _ => prod_pos fun c _ => h0 a _)
    (fun x y _ _ => by
      simp only [← prod_mul_distrib]
      refine prod_le_prod₀ (fun a _ => prod_nonneg fun c _ => (mul_pos (h0 a _) (h0 a _)).le)
        fun a _ => prod_le_prod₀ (fun c _ => (mul_pos (h0 a _) (h0 a _)).le) fun c _ => ?_
      convert h a {i | i ∈ x (τ a i c)} {i | i ∈ y (τ a i c)} using 3 <;> ext <;> simp)
    (fun x _ => by
      rw [prod_comm (s := range (Fintype.card κ))]
      refine prod_le_prod₀ (fun a _ => prod_nonneg fun c _ => (h0 a _).le) fun a _ => ?_
      have hsort := prod_le_prod_filter_lt_card (f := w a) (fun s => (h0 a s).le) (h a) univ
        fun c => (univ.filter fun i => i ∈ x (τ a i c))
      simp only [hperm, card_univ] at hsort
      exact hsort)
  rwa [powerset_univ, Fintype.piFinset_univ] at key

end Finset

namespace Finset

variable {ι : Type*} [DecidableEq ι] {N : Finset ι}

/-- A subset of `N` has at least two elements, or is a singleton, or is empty. -/
private theorem ite_two_le_card_add_sum_singleton_add_empty {G : Type*} [AddCommMonoid G]
    (g : Finset ι → G) {t : Finset ι} (ht : t ⊆ N) :
    (if 2 ≤ #t then g t else 0) + (∑ i ∈ N, if t = {i} then g {i} else 0) +
      (if t = ∅ then g ∅ else 0) = g t := by
  rcases eq_or_ne t ∅ with rfl | h0
  · simp [(singleton_nonempty _).ne_empty.symm]
  by_cases h2 : 2 ≤ #t
  · have hne : ∀ i ∈ N, t ≠ {i} := fun i _ h => by simp [h] at h2
    simp only [ite_eq_left h2, ite_eq_right h0, sum_eq_zero fun i hi => ite_eq_right (hne i hi),
      add_zero]
  · have h1 : #t = 1 := by
      have := card_pos.2 (ne_empty_iff_nonempty.1 h0)
      omega
    obtain ⟨j, rfl⟩ := card_eq_one.1 h1
    simp [singleton_subset_iff.1 ht]

private theorem sum_powerset_add_singletons_add_empty {G : Type*} [AddCommMonoid G]
    (high : Finset ι → G) (single : ι → G) (low : G) :
    ∑ t ∈ N.powerset,
        (high t + (∑ i ∈ N, if t = {i} then single i else 0) + if t = ∅ then low else 0) =
      ∑ t ∈ N.powerset, high t + ∑ i ∈ N, single i + low := by
  simp only [sum_add_distrib]
  rw [sum_comm, sum_ite_eq' N.powerset ∅, ite_eq_left (empty_mem_powerset N)]
  refine congrArg (fun x => _ + x + low) (sum_congr rfl fun i hi => ?_)
  rw [sum_ite_eq' N.powerset {i}, ite_eq_left (by simpa using hi)]

private theorem sum_filter_mem_add_singletons_add_empty {G : Type*} [AddCommMonoid G]
    (high : Finset ι → G) (single : ι → G) (low : G) {i : ι} (hi : i ∈ N) :
    ∑ t ∈ N.powerset with i ∈ t,
        (high t + (∑ j ∈ N, if t = {j} then single j else 0) + if t = ∅ then low else 0) =
      ∑ t ∈ N.powerset with i ∈ t, high t + single i := by
  simp only [sum_add_distrib]
  rw [sum_comm, sum_ite_eq' (N.powerset.filter (i ∈ ·)) ∅, ite_eq_right (by simp), add_zero]
  refine congrArg _ ?_
  rw [sum_eq_single_of_mem i hi fun j _ hj =>
      sum_eq_zero fun t ht => ite_eq_right fun h => hj ?_,
    sum_ite_eq' (N.powerset.filter (i ∈ ·)) {i}, ite_eq_left (by simp [hi])]
  rw [h, mem_filter, mem_singleton] at ht
  exact ht.2.symm

/-- If the frequencies `u M / M - v M / M` of two integer sequences have a positive limit, then
`v M ≤ u M` eventually and the frequencies of the natural-number difference have the same limit. -/
theorem _root_.Filter.Tendsto.eventually_le_and_natCast_sub_div {u v : ℕ → ℕ} {l : ℝ}
    (h : Tendsto (fun M => (u M : ℝ) / M - (v M : ℝ) / M) atTop (𝓝 l)) (hl : 0 < l) :
    (∀ᶠ M in atTop, v M ≤ u M) ∧ Tendsto (fun M => ((u M - v M : ℕ) : ℝ) / M) atTop (𝓝 l) := by
  have hle : ∀ᶠ M in atTop, v M ≤ u M := by
    filter_upwards [h.eventually_const_lt hl, eventually_gt_atTop 0] with M hM hM0
    rw [div_sub_div_same, div_pos_iff_of_pos_right (Nat.cast_pos.2 hM0), sub_pos] at hM
    exact_mod_cast hM.le
  exact ⟨hle, h.congr' (hle.mono fun M hM => by
    simp only [Nat.cast_sub hM, sub_div])⟩

private theorem tendsto_natCast_ite_div {c : Prop} [Decidable c] {u : ℕ → ℕ} {l : ℝ}
    (h : c → Tendsto (fun M => (u M : ℝ) / M) atTop (𝓝 l)) :
    Tendsto (fun M => ((if c then u M else 0 : ℕ) : ℝ) / M) atTop (𝓝 (if c then l else 0)) := by
  split_ifs with hc
  exacts [h hc, by simp]

/-- **Integer tables converging to pseudomarginals**: positive probabilities `b` on the subsets of
`N` with vertex marginals `p` are limits of frequencies `n M t / M` whose vertex marginals are
exactly `⌊M p i⌋`.

Informal proof: round down `M b t` on the sets with at least two elements; the singletons are then
determined by the marginals and the empty set by the total, and both are eventually nonnegative. -/
private theorem exists_tables (N : Finset ι) (b : Finset ι → ℝ) (p : ι → ℝ)
    (hb0 : ∀ t ⊆ N, 0 < b t) (hb1 : ∑ t ∈ N.powerset, b t = 1)
    (hbp : ∀ i ∈ N, ∑ t ∈ N.powerset with i ∈ t, b t = p i) (hp : ∀ i ∈ N, 0 ≤ p i) :
    ∃ n : ℕ → Finset ι → ℕ,
      (∀ᶠ M : ℕ in atTop, ∑ t ∈ N.powerset, n M t = M ∧
        ∀ i ∈ N, ∑ t ∈ N.powerset with i ∈ t, n M t = ⌊(M : ℝ) * p i⌋₊) ∧
      ∀ t ⊆ N, Tendsto (fun M => (n M t : ℝ) / M) atTop (𝓝 (b t)) := by
  set high : ℕ → Finset ι → ℕ := fun M t => if 2 ≤ #t then ⌊(M : ℝ) * b t⌋₊ else 0 with hhigh
  set single : ℕ → ι → ℕ := fun M i =>
    ⌊(M : ℝ) * p i⌋₊ - ∑ t ∈ N.powerset with i ∈ t, high M t with hsingle
  set low : ℕ → ℕ := fun M => M - (∑ t ∈ N.powerset, high M t + ∑ i ∈ N, single M i) with hlow
  have hsplit (g : Finset ι → ℝ) := sum_congr rfl fun t (ht : t ∈ N.powerset) =>
    ite_two_le_card_add_sum_singleton_add_empty (N := N) g (mem_powerset.1 ht)
  have hhighlim : ∀ t ⊆ N, Tendsto (fun M => (high M t : ℝ) / M) atTop
      (𝓝 (if 2 ≤ #t then b t else 0)) := fun t ht =>
    tendsto_natCast_ite_div fun _ => tendsto_natFloor_natCast_mul_div (hb0 t ht).le
  -- the singletons carry what the large sets leave of the marginals
  have hsingle' : ∀ i ∈ N, (∀ᶠ M : ℕ in atTop, ∑ t ∈ N.powerset with i ∈ t, high M t ≤
      ⌊(M : ℝ) * p i⌋₊) ∧ Tendsto (fun M => (single M i : ℝ) / M) atTop (𝓝 (b {i})) :=
    fun i hi => by
    have hmarg : p i - ∑ t ∈ N.powerset with i ∈ t, (if 2 ≤ #t then b t else 0) = b {i} := by
      rw [← hbp i hi, ← sum_filter_mem_add_singletons_add_empty
        (fun t => if 2 ≤ #t then b t else 0) (fun j => b {j}) (b ∅) hi |>.symm.trans
        (sum_congr rfl fun t ht => ite_two_le_card_add_sum_singleton_add_empty b
          (mem_powerset.1 (mem_filter.1 ht).1)), add_sub_cancel_left]
    refine Tendsto.eventually_le_and_natCast_sub_div ?_ (hb0 _ (singleton_subset_iff.2 hi))
    simp only [Nat.cast_sum, sum_div]
    exact hmarg ▸ (tendsto_natFloor_natCast_mul_div (hp i hi)).sub (tendsto_finsetSum _ fun t ht =>
      hhighlim t (mem_powerset.1 (mem_filter.1 ht).1))
  have hsingle_ok := (eventually_all_finset N).2 fun i hi => (hsingle' i hi).1
  have hsinglelim := fun i hi => (hsingle' i hi).2
  -- the empty set carries what is left of the total
  obtain ⟨hlow_ok, hlowlim⟩ : (∀ᶠ M in atTop,
      ∑ t ∈ N.powerset, high M t + ∑ i ∈ N, single M i ≤ M) ∧
      Tendsto (fun M => (low M : ℝ) / M) atTop (𝓝 (b ∅)) := by
    refine Tendsto.eventually_le_and_natCast_sub_div ?_ (hb0 ∅ (empty_subset _))
    have htot : 1 - (∑ t ∈ N.powerset, (if 2 ≤ #t then b t else 0) + ∑ i ∈ N, b {i}) = b ∅ := by
      rw [← hb1, ← hsplit b, sum_powerset_add_singletons_add_empty, add_sub_cancel_left]
    simp only [Nat.cast_add, Nat.cast_sum, add_div, sum_div]
    exact htot ▸ (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun M hM =>
      (div_self (Nat.cast_ne_zero.2 hM)).symm)).sub ((tendsto_finsetSum N.powerset fun t ht =>
        hhighlim t (mem_powerset.1 ht)).add (tendsto_finsetSum N hsinglelim))
  refine ⟨fun M t => high M t + (∑ i ∈ N, if t = {i} then single M i else 0) +
    if t = ∅ then low M else 0, ?_, fun t ht => ?_⟩
  · filter_upwards [hsingle_ok, hlow_ok] with M hs hl
    refine ⟨?_, fun i hi => ?_⟩
    · rw [sum_powerset_add_singletons_add_empty]
      simp only [hlow]
      omega
    · rw [sum_filter_mem_add_singletons_add_empty _ _ _ hi]
      exact Nat.add_sub_cancel' (hs i hi)
  have h := ((hhighlim t ht).add (tendsto_finsetSum N fun i hi =>
    tendsto_natCast_ite_div (c := t = {i}) fun _ => hsinglelim i hi)).add
      (tendsto_natCast_ite_div (c := t = ∅) fun _ => hlowlim)
  rw [ite_two_le_card_add_sum_singleton_add_empty b ht] at h
  refine h.congr fun M => ?_
  simp only [Nat.cast_add, Nat.cast_sum, add_div, sum_div]

variable [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The configurations of a lift in which `n i` copies of each variable `i` are equal to `1` are
counted by `∏ i, C(M, n i)`. -/
private theorem card_filter_copies (n : ι → ℕ) :
    #{x : κ → Finset ι | ∀ i, #{c | i ∈ x c} = n i} = ∏ i, (Fintype.card κ).choose (n i) := by
  have h : ∏ i, (Fintype.card κ).choose (n i) =
      #(Fintype.piFinset fun i => (univ : Finset κ).powersetCard (n i)) := by
    simp [Fintype.card_piFinset, card_powersetCard]
  rw [h]
  refine card_nbij' (fun x i => {c | i ∈ x c}) (fun S c => {i | c ∈ S i}) (fun x hx => ?_)
    (fun S hS => ?_) (fun x _ => ?_) fun S _ => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    simp only [mem_coe, Fintype.mem_piFinset, mem_powersetCard]
    exact fun i => ⟨subset_univ _, hx i⟩
  · simp only [mem_coe, Fintype.mem_piFinset, mem_powersetCard] at hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro i
    simpa using (hS i).2
  · funext c
    ext i
    simp
  · funext i
    ext c
    simp

omit [Fintype ι] [DecidableEq κ] in
/-- The vertex marginals of a family of subsets of `N` in which `n t` members are equal to `t`. -/
private theorem card_filter_mem_eq_sum {y : κ → N.powerset} {n : Finset ι → ℕ}
    (hy : ∀ t : N.powerset, #{c | y c = t} = n t.val) (i : ι) :
    #{c | i ∈ (y c).val} = ∑ t ∈ N.powerset with i ∈ t, n t := by
  have h : #{c | i ∈ (y c).val} = ∑ t : N.powerset with i ∈ t.val, #{c | y c = t} := by
    rw [card_eq_sum_card_fiberwise (f := y) (t := univ.filter fun t : N.powerset => i ∈ t.val)
      fun c hc => by simpa using hc]
    refine sum_congr rfl fun t ht => congrArg card ?_
    rw [filter_filter]
    refine filter_congr fun c _ => ⟨And.right, fun h => ⟨?_, h⟩⟩
    rw [h]
    exact (mem_filter.1 ht).2
  rw [h, sum_congr rfl fun t _ => hy t]
  simp only [sum_filter]
  exact sum_coe_sort N.powerset fun t => if i ∈ t then n t else 0

/-- **The lifts of a factor which show a given family.**  Let `x` be a configuration of a lift with
`m i` copies of `i ∈ N` equal to `1`, and `y c ⊆ N` a family with the same vertex marginals.  The
permutations for which the copy `c` of the factor sees `y c` are `1 / ∏ i ∈ N, C(M, m i)` of
all. -/
private theorem card_filter_perm_eq_mul_prod_choose (x : κ → Finset ι) (y : κ → N.powerset)
    {m : ι → ℕ} (hx : ∀ i ∈ N, #{c | i ∈ x c} = m i) (hy : ∀ i ∈ N, #{c | i ∈ (y c).val} = m i) :
    #{σ : ι → Equiv.Perm κ | ∀ c, (univ.filter fun i => i ∈ x (σ i c)) ∩ N = (y c).val} *
        ∏ i ∈ N, (Fintype.card κ).choose (m i) =
      (Fintype.card κ)! ^ Fintype.card ι := by
  set M := Fintype.card κ with hM
  set T : ι → Finset (Equiv.Perm κ) := fun i =>
    {g | i ∈ N → ∀ c, i ∈ x (g c) ↔ i ∈ (y c).val} with hT
  have hsplit : ({σ : ι → Equiv.Perm κ |
        ∀ c, (univ.filter fun i => i ∈ x (σ i c)) ∩ N = (y c).val} : Finset (ι → Equiv.Perm κ)) =
      Fintype.piFinset T := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hT, Finset.ext_iff, mem_inter]
    refine ⟨fun h i hi c => by simpa [hi] using h c i, fun h c i => ?_⟩
    by_cases hi : i ∈ N
    · simp [hi, h i hi c]
    · have : i ∉ (y c).val := fun hc => hi (mem_powerset.1 (y c).property hc)
      simp [hi, this]
  have hTcard (i : ι) : #(T i) * (if i ∈ N then M.choose (m i) else 1) = M ! := by
    by_cases hi : i ∈ N
    swap
    · rw [ite_eq_right hi, mul_one]
      simp [hT, hi, hM, Fintype.card_perm]
    have hTi : T i = ({g | ∀ c, g c ∈ ({c | i ∈ x c} : Finset κ) ↔
        c ∈ ({c | i ∈ (y c).val} : Finset κ)} : Finset (Equiv.Perm κ)) :=
      filter_congr fun g _ => by simp [hi]
    rw [ite_eq_left hi, hTi, ← hx i hi]
    exact card_filter_perm_mem_iff_mul_choose ((hy i hi).trans (hx i hi).symm)
  have hprod : ∏ i ∈ N, M.choose (m i) = ∏ i, if i ∈ N then M.choose (m i) else 1 := by
    rw [prod_ite_mem, univ_inter]
  calc _ = ∏ i, #(T i) * if i ∈ N then M.choose (m i) else 1 := by
        rw [hsplit, Fintype.card_piFinset, hprod, prod_mul_distrib]
    _ = _ := (prod_congr rfl fun i _ => hTcard i).trans (by rw [prod_const, card_univ])

/-- **The lifts of a factor with given empirical law.**  Let `x` be a configuration of a lift with
`m i` copies of `i ∈ N` equal to `1`, and let `n t`, `t ⊆ N`, be a table with these vertex marginals
and total `M`.  The permutations for which `n t` copies of the factor see `t` are
`multinomial n / ∏ i ∈ N, C(M, m i)` of all. -/
private theorem card_filter_perm_mul (x : κ → Finset ι) (n : Finset ι → ℕ) {m : ι → ℕ}
    (hm : ∀ i ∈ N, #{c | i ∈ x c} = m i) (hn : ∑ t ∈ N.powerset, n t = Fintype.card κ)
    (hnm : ∀ i ∈ N, ∑ t ∈ N.powerset with i ∈ t, n t = m i) :
    #{σ : ι → Equiv.Perm κ |
          ∀ t ⊆ N, #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N = t} = n t} *
        ∏ i ∈ N, (Fintype.card κ).choose (m i) =
      Nat.multinomial N.powerset n * (Fintype.card κ)! ^ Fintype.card ι := by
  set z : (ι → Equiv.Perm κ) → κ → N.powerset := fun σ c =>
    ⟨(univ.filter fun i => i ∈ x (σ i c)) ∩ N, mem_powerset.2 inter_subset_right⟩ with hz
  set Y : Finset (κ → N.powerset) := {y | ∀ t, #{c | y c = t} = n t.val} with hY
  have hntot : ∑ t : N.powerset, n t.val = Fintype.card κ := by rw [← hn, sum_coe_sort N.powerset n]
  have hYcard : #Y = Nat.multinomial N.powerset n := by
    rw [hY, card_filter_card_fiber_eq_multinomial (n := fun t : N.powerset => n t.val) hntot]
    simp only [Nat.multinomial, sum_coe_sort N.powerset n,
      prod_coe_sort N.powerset fun t => (n t)!]
  have hset : ({σ : ι → Equiv.Perm κ |
        ∀ t ⊆ N, #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N = t} = n t} :
      Finset (ι → Equiv.Perm κ)) = ({σ | z σ ∈ Y} : Finset (ι → Equiv.Perm κ)) := by
    refine filter_congr fun σ _ => ?_
    have hfib (t : N.powerset) : #{c | z σ c = t} =
        #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N = t.val} :=
      congrArg card (filter_congr fun c _ => Subtype.ext_iff)
    simp only [hY, mem_filter, mem_univ, true_and, hfib]
    exact ⟨fun h t => h t.val (mem_powerset.1 t.property), fun h t ht => h ⟨t, mem_powerset.2 ht⟩⟩
  have hfiber : ∀ y ∈ Y, #{σ ∈ ({σ | z σ ∈ Y} : Finset (ι → Equiv.Perm κ)) | z σ = y} *
      ∏ i ∈ N, (Fintype.card κ).choose (m i) = (Fintype.card κ)! ^ Fintype.card ι := fun y hy => by
    have hym : ∀ i ∈ N, #{c | i ∈ (y c).val} = m i := fun i hi => by
      rw [card_filter_mem_eq_sum (mem_filter.1 hy).2, hnm i hi]
    rw [← card_filter_perm_eq_mul_prod_choose x y hm hym, filter_filter]
    refine congrArg (card · * _) (filter_congr fun σ _ => ?_)
    have hzy : z σ = y ↔ ∀ c, (univ.filter fun i => i ∈ x (σ i c)) ∩ N = (y c).val := by
      simp only [funext_iff, hz, Subtype.ext_iff]
    exact ⟨fun h => hzy.1 h.2, fun h => ⟨(hzy.2 h).symm ▸ hy, hzy.2 h⟩⟩
  have hcount := card_eq_sum_card_fiberwise (f := z) (s := {σ | z σ ∈ Y}) (t := Y)
    fun σ hσ => (mem_filter.1 hσ).2
  rw [hset, hcount, sum_mul, sum_congr rfl hfiber]
  simp only [sum_const, smul_eq_mul, hYcard]

variable {A : Type*} [Fintype A] (N : A → Finset ι) (f : A → Finset ι → ℝ)

/-- **The lifts with given empirical laws at every factor**: `card_filter_perm_mul` for all factors.
If the tables `n a` of total `M` have the vertex marginals `m i`, the lifts `τ` for which `n a t`
copies of each factor `a` see `t` are `∏ a, multinomial (n a) / ∏ i, C(M, m i) ^ d i` of all. -/
private theorem card_piFinset_filter_perm_mul (x : κ → Finset ι)
    (n : A → Finset ι → ℕ) {m : ι → ℕ} (hm : ∀ i, #{c | i ∈ x c} = m i)
    (hn : ∀ a, ∑ t ∈ (N a).powerset, n a t = Fintype.card κ)
    (hnm : ∀ a, ∀ i ∈ N a, ∑ t ∈ (N a).powerset with i ∈ t, n a t = m i) :
    (∏ a, #{σ : ι → Equiv.Perm κ |
        ∀ t ⊆ N a, #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N a = t} = n a t}) *
        ∏ i, (Fintype.card κ).choose (m i) ^ #{a | i ∈ N a} =
      (∏ a, Nat.multinomial (N a).powerset (n a)) *
        ((Fintype.card κ)! ^ Fintype.card ι) ^ Fintype.card A := by
  have h := prod_congr (rfl : (univ : Finset A) = univ) fun a _ =>
    card_filter_perm_mul (N := N a) x (n a) (m := m) (fun i _ => hm i) (hn a) (hnm a)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ] at h
  rw [← h]
  refine congrArg _ ?_
  simp only [← prod_const]
  exact (prod_comm' fun a i => by simp).symm

omit [Fintype ι] [DecidableEq κ] in
/-- A product over a family of subsets of `N` in which `n t` members are equal to `t`. -/
private theorem prod_comp_eq_prod_powerset_pow {N : Finset ι} (g : Finset ι → ℝ)
    {y : κ → Finset ι} (hy : ∀ c, y c ⊆ N) {n : Finset ι → ℕ}
    (hn : ∀ t ⊆ N, #{c | y c = t} = n t) :
    ∏ c, g (y c) = ∏ t ∈ N.powerset, g t ^ n t := by
  rw [← prod_fiberwise_of_maps_to' (t := N.powerset) (fun c _ => mem_powerset.2 (hy c)) g]
  exact prod_congr rfl fun t ht => by rw [prod_const, hn t (mem_powerset.1 ht)]

/-- **The configurations with given empirical laws in a mean lift.**  If the tables `n a` of total
`M` have the vertex marginals `m i`, then
`∏ i, C(M, m i) * ∏ a, multinomial (n a) * ∏ a, ∏ t, f a t ^ n a t ≤
Z ^ M * ∏ i, C(M, m i) ^ d i`, where `d i` is the number of factors at `i`. -/
private theorem prod_choose_mul_prod_multinomial_le (hf0 : ∀ a, ∀ t ⊆ N a, 0 < f a t)
    (hf : ∀ a, ∀ s ⊆ N a, ∀ t ⊆ N a, f a s * f a t ≤ f a (s ∪ t) * f a (s ∩ t))
    (n : A → Finset ι → ℕ) (m : ι → ℕ) (M : ℕ) (hn : ∀ a, ∑ t ∈ (N a).powerset, n a t = M)
    (hnm : ∀ a, ∀ i ∈ N a, ∑ t ∈ (N a).powerset with i ∈ t, n a t = m i) :
    (∏ i, (M.choose (m i) : ℝ)) * (∏ a, (Nat.multinomial (N a).powerset (n a) : ℝ)) *
        ∏ a, ∏ t ∈ (N a).powerset, f a t ^ n a t ≤
      (∑ s : Finset ι, ∏ a, f a (s ∩ N a)) ^ M * ∏ i, (M.choose (m i) : ℝ) ^ #{a | i ∈ N a} := by
  classical
  set F : ℝ := ∏ a, ∏ t ∈ (N a).powerset, f a t ^ n a t with hF
  set C : ι → ℕ := fun i => M.choose (m i) with hC
  set X : Finset (Fin M → Finset ι) := {x | ∀ i, #{c | i ∈ x c} = m i} with hX
  set P : (Fin M → Finset ι) → Finset (A → ι → Equiv.Perm (Fin M)) := fun x =>
    Fintype.piFinset fun a => {σ | ∀ t ⊆ N a,
      #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N a = t} = n a t} with hP
  have hf0' (a : A) (s : Finset ι) : 0 ≤ f a (s ∩ N a) := (hf0 a _ inter_subset_right).le
  have hPF : ∀ x, ∀ τ ∈ P x,
      ∏ a, ∏ c, f a ((univ.filter fun i => i ∈ x (τ a i c)) ∩ N a) = F := fun x τ hτ => by
    refine prod_congr rfl fun a _ => prod_comp_eq_prod_powerset_pow (f a) (fun c => ?_)
      (mem_filter.1 (Fintype.mem_piFinset.1 hτ a)).2
    exact inter_subset_right
  have hPcard : ∀ x ∈ X, (#(P x) : ℝ) * ∏ i, (C i : ℝ) ^ #{a | i ∈ N a} =
      (∏ a, (Nat.multinomial (N a).powerset (n a) : ℝ)) *
        Fintype.card (A → ι → Equiv.Perm (Fin M)) := fun x hx => by
    have h := card_piFinset_filter_perm_mul N x n (mem_filter.1 hx).2 (by simpa using hn) hnm
    rw [Fintype.card_fin,
      show (M ! ^ Fintype.card ι) ^ Fintype.card A = Fintype.card (A → ι → Equiv.Perm (Fin M)) by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin],
      ← Fintype.card_piFinset] at h
    exact_mod_cast h
  have hsum : ∑ x ∈ X, (#(P x) : ℝ) * F ≤
      Fintype.card (A → ι → Equiv.Perm (Fin M)) * (∑ s : Finset ι, ∏ a, f a (s ∩ N a)) ^ M := by
    have hlift := sum_prod_perm_le_pow (κ := Fin M) (fun a s => f a (s ∩ N a))
      (fun a s => hf0 a _ inter_subset_right) fun a s t => by
        rw [union_inter_distrib_right, inter_inter_distrib_right]
        exact hf a _ inter_subset_right _ inter_subset_right
    rw [Fintype.card_fin] at hlift
    have h1 : ∀ x ∈ X, (#(P x) : ℝ) * F ≤ ∑ τ : A → ι → Equiv.Perm (Fin M),
        ∏ a, ∏ c, f a ((univ.filter fun i => i ∈ x (τ a i c)) ∩ N a) := fun x _ => by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl (hPF x)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun τ _ _ =>
        prod_nonneg fun a _ => prod_nonneg fun c _ => hf0' a _
    refine (sum_le_sum h1).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ X) fun x _ _ =>
      sum_nonneg fun τ _ => prod_nonneg fun a _ => prod_nonneg fun c _ => hf0' a _).trans ?_)
    rw [sum_comm]
    exact (sum_le_sum fun τ _ => hlift τ).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  have h := mul_le_mul_of_nonneg_right hsum (prod_nonneg fun i (_ : i ∈ univ) =>
    pow_nonneg (Nat.cast_nonneg (α := ℝ) (C i)) #{a | i ∈ N a})
  have h2 : ∀ x ∈ X, (#(P x) : ℝ) * F * ∏ i, (C i : ℝ) ^ #{a | i ∈ N a} =
      (∏ a, (Nat.multinomial (N a).powerset (n a) : ℝ)) *
        Fintype.card (A → ι → Equiv.Perm (Fin M)) * F := fun x hx => by
    rw [mul_right_comm, hPcard x hx]
  rw [sum_mul, sum_congr rfl h2, sum_const,
    show #X = ∏ i, C i by simpa using card_filter_copies (κ := Fin M) m] at h
  simp only [nsmul_eq_mul, Nat.cast_prod] at h
  refine le_of_mul_le_mul_left ?_
    (Nat.cast_pos.2 Fintype.card_pos : (0 : ℝ) < Fintype.card (A → ι → Equiv.Perm (Fin M)))
  exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))

/-- The logarithm of `prod_choose_mul_prod_multinomial_le`. -/
private theorem sum_log_choose_add_sum_log_multinomial_le (hf0 : ∀ a, ∀ t ⊆ N a, 0 < f a t)
    (hf : ∀ a, ∀ s ⊆ N a, ∀ t ⊆ N a, f a s * f a t ≤ f a (s ∪ t) * f a (s ∩ t))
    (n : A → Finset ι → ℕ) (m : ι → ℕ) (M : ℕ) (hmle : ∀ i, m i ≤ M)
    (hn : ∀ a, ∑ t ∈ (N a).powerset, n a t = M)
    (hnm : ∀ a, ∀ i ∈ N a, ∑ t ∈ (N a).powerset with i ∈ t, n a t = m i) :
    ∑ i, (1 - (#{a | i ∈ N a} : ℝ)) * log (M.choose (m i)) +
        ∑ a, (log (Nat.multinomial (N a).powerset (n a)) +
          ∑ t ∈ (N a).powerset, (n a t : ℝ) * log (f a t)) ≤
      M * log (∑ s : Finset ι, ∏ a, f a (s ∩ N a)) := by
  have hZ0 : 0 < ∑ s : Finset ι, ∏ a, f a (s ∩ N a) :=
    sum_pos (fun s _ => prod_pos fun a _ => hf0 a _ inter_subset_right) univ_nonempty
  have hC0 (i : ι) : (0 : ℝ) < M.choose (m i) := Nat.cast_pos.2 (Nat.choose_pos (hmle i))
  have hmult (a : A) : (0 : ℝ) < Nat.multinomial (N a).powerset (n a) :=
    Nat.cast_pos.2 (Nat.multinomial_pos _ _)
  have hfpow (a : A) : ∀ t ∈ (N a).powerset, f a t ^ n a t ≠ 0 := fun t ht =>
    (pow_pos (hf0 a t (mem_powerset.1 ht)) _).ne'
  have hF0 : 0 < ∏ a, ∏ t ∈ (N a).powerset, f a t ^ n a t := prod_pos fun a _ =>
    prod_pos fun t ht => pow_pos (hf0 a t (mem_powerset.1 ht)) _
  have h := log_le_log (mul_pos (mul_pos (prod_pos fun i _ => hC0 i)
    (prod_pos fun a _ => hmult a)) hF0)
    (prod_choose_mul_prod_multinomial_le N f hf0 hf n m M hn hnm)
  have hlogF : log (∏ a, ∏ t ∈ (N a).powerset, f a t ^ n a t) =
      ∑ a, ∑ t ∈ (N a).powerset, (n a t : ℝ) * log (f a t) := by
    rw [log_prod fun a _ => prod_ne_zero_iff.2 (hfpow a)]
    refine sum_congr rfl fun a _ => ?_
    rw [log_prod (hfpow a)]
    exact sum_congr rfl fun t _ => log_pow _ _
  have hC' := prod_pos fun i (_ : i ∈ univ) => hC0 i
  have hmult' := prod_pos fun a (_ : a ∈ univ) => hmult a
  have hpow' := prod_pos fun i (_ : i ∈ univ) => pow_pos (hC0 i) #{a | i ∈ N a}
  simp only [log_mul (mul_pos hC' hmult').ne' hF0.ne', log_mul hC'.ne' hmult'.ne',
    log_mul (pow_pos hZ0 M).ne' hpow'.ne', hlogF, log_pow,
    log_prod fun i (_ : i ∈ univ) => (hC0 i).ne', log_prod fun a (_ : a ∈ univ) => (hmult a).ne',
    log_prod fun i (_ : i ∈ univ) => (pow_pos (hC0 i) #{a | i ∈ N a}).ne'] at h
  simp only [sub_mul, one_mul, sum_sub_distrib, sum_add_distrib]
  linarith only [h]

/-- **The Bethe lower bound for log-supermodular binary models** (Ruozzi 2012).  Let the factors
`f a > 0` be log-supermodular on the subsets of their scopes `N a`, and let `b a` be positive
probabilities on the subsets of `N a` whose vertex marginals `p i ∈ (0, 1)` do not depend on the
factor.  Then the Bethe functional
`∑ a, ∑ t ⊆ N a, b a t log (f a t / b a t) - ∑ i, (d i - 1) H(p i)`, where `d i` is the number of
factors at `i` and `H` the binary entropy, is at most `log ∑ s, ∏ a, f a (s ∩ N a)`.

Informal proof: by `sum_prod_perm_le_pow` every `M`-lift has partition function at most `Z ^ M`.
Average over the lifts and keep the configurations whose empirical laws on the copies are the
pseudomarginals: there are `∏ i, C(M, M p i)` configurations, and for each, a fraction
`multinomial (M b a) / ∏ i ∈ N a, C(M, M p i)` of the lifts of the factor `a` see these laws.  Take
logarithms, divide by `M` and let `M → ∞`. -/
theorem bethe_le_log_sum_prod (b : A → Finset ι → ℝ) (p : ι → ℝ)
    (hf0 : ∀ a, ∀ t ⊆ N a, 0 < f a t)
    (hf : ∀ a, ∀ s ⊆ N a, ∀ t ⊆ N a, f a s * f a t ≤ f a (s ∪ t) * f a (s ∩ t))
    (hb0 : ∀ a, ∀ t ⊆ N a, 0 < b a t) (hb1 : ∀ a, ∑ t ∈ (N a).powerset, b a t = 1)
    (hbp : ∀ a, ∀ i ∈ N a, ∑ t ∈ (N a).powerset with i ∈ t, b a t = p i)
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ a, ∑ t ∈ (N a).powerset, (b a t * log (f a t) + negMulLog (b a t)) +
        ∑ i, (1 - (#{a | i ∈ N a} : ℝ)) * binEntropy (p i) ≤
      log (∑ s : Finset ι, ∏ a, f a (s ∩ N a)) := by
  choose n hn hnlim using fun a =>
    exists_tables (N a) (b a) p (hb0 a) (hb1 a) (hbp a) fun i _ => (hp i).1.le
  set m : ℕ → ι → ℕ := fun M i => ⌊(M : ℝ) * p i⌋₊ with hm
  have hmle (M : ℕ) (i : ι) : m M i ≤ M :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (hp i).2.le)
  have hlim := (tendsto_finsetSum univ fun i (_ : i ∈ univ) =>
      (Nat.tendsto_log_choose_div tendsto_id (fun M => hmle M i)
        (tendsto_natFloor_natCast_mul_div (hp i).1.le)).const_mul (1 - (#{a | i ∈ N a} : ℝ))).add
    (tendsto_finsetSum univ fun a (_ : a ∈ univ) =>
      (tendsto_log_multinomial_div (fun t ht => hb0 a t (mem_powerset.1 ht))
          ((hn a).mono fun M h => h.1) fun t ht => hnlim a t (mem_powerset.1 ht)).add
        (tendsto_finsetSum (N a).powerset fun t ht =>
          (hnlim a t (mem_powerset.1 ht)).mul_const (log (f a t))))
  have hle := le_of_tendsto hlim (b := log (∑ s : Finset ι, ∏ a, f a (s ∩ N a))) (by
    filter_upwards [eventually_all.2 hn, eventually_gt_atTop 0] with M hM hM0
    have h := sum_log_choose_add_sum_log_multinomial_le N f hf0 hf (fun a => n a M) (m M) M
      (hmle M) (fun a => (hM a).1) fun a => (hM a).2
    have hdiv := (div_le_iff₀' (Nat.cast_pos.2 hM0 : (0 : ℝ) < M)).2 h
    refine le_trans (le_of_eq ?_) hdiv
    simp only [add_div, sum_div, mul_div_assoc, div_mul_eq_mul_div, id])
  refine le_trans (le_of_eq ?_) hle
  rw [add_comm (∑ i, _ * binEntropy _)]
  exact congrArg (· + _) (sum_congr rfl fun a _ => by rw [sum_add_distrib, add_comm])

end Finset
