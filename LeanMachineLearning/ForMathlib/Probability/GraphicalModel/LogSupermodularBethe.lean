/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinomialEntropy
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MultinomialEntropy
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem tendsto_floor_natCast_mul_div {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun M : ℕ => (⌊(M : ℝ) * x⌋₊ : ℝ) / M) atTop (𝓝 x) :=
  ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop).congr fun M => by
    rw [Function.comp_apply, mul_comm]

omit [Fintype ι] in
/-- **Integer tables converging to pseudomarginals**: positive probabilities `b` on the subsets of
`N` with vertex marginals `p` are limits of frequencies `n M t / M` whose vertex marginals are
exactly `⌊M p i⌋`. -/
private theorem exists_tables (N : Finset ι) (b : Finset ι → ℝ) (p : ι → ℝ)
    (hb0 : ∀ t ⊆ N, 0 < b t) (hb1 : ∑ t ∈ N.powerset, b t = 1)
    (hbp : ∀ i ∈ N, ∑ t ∈ N.powerset with i ∈ t, b t = p i) (hp : ∀ i ∈ N, 0 ≤ p i) :
    ∃ n : ℕ → Finset ι → ℕ,
      (∀ᶠ M : ℕ in atTop, ∑ t ∈ N.powerset, n M t = M ∧
        ∀ i ∈ N, ∑ t ∈ N.powerset with i ∈ t, n M t = ⌊(M : ℝ) * p i⌋₊) ∧
      ∀ t ⊆ N, Tendsto (fun M => (n M t : ℝ) / M) atTop (𝓝 (b t)) := by
  -- the sets with at least two elements are rounded, the others are determined by the marginals
  set high : ℕ → Finset ι → ℕ := fun M t => if 2 ≤ #t then ⌊(M : ℝ) * b t⌋₊ else 0 with hhigh
  set single : ℕ → ι → ℕ := fun M i =>
    ⌊(M : ℝ) * p i⌋₊ - ∑ t ∈ N.powerset with i ∈ t, high M t with hsingle
  set low : ℕ → ℕ := fun M =>
    M - (∑ t ∈ N.powerset, high M t + ∑ i ∈ N, single M i) with hlow
  set n : ℕ → Finset ι → ℕ := fun M t =>
    high M t + (∑ i ∈ N, if t = {i} then single M i else 0) + if t = ∅ then low M else 0 with hn
  -- a set is large, or a singleton of `N`, or empty
  have hsplit (g : Finset ι → ℝ) (t : Finset ι) (ht : t ⊆ N) :
      (if 2 ≤ #t then g t else 0) + (∑ i ∈ N, if t = {i} then g {i} else 0) +
        (if t = ∅ then g ∅ else 0) = g t := by
    rcases eq_or_ne t ∅ with rfl | h0
    · simp [(singleton_ne_empty _).symm]
    by_cases h2 : 2 ≤ #t
    · have hne : ∀ i ∈ N, t ≠ {i} := fun i _ h => by simp [h] at h2
      rw [ite_eq_left h2, ite_eq_right h0, sum_eq_zero fun i hi => ite_eq_right (hne i hi),
        add_zero, add_zero]
    · have h1 : #t = 1 := by
        have := card_pos.2 (nonempty_iff_ne_empty.2 h0)
        omega
      obtain ⟨j, rfl⟩ := card_eq_one.1 h1
      simp [singleton_subset_iff.1 ht]
  -- limits
  have hhighlim : ∀ t ⊆ N, Tendsto (fun M => (high M t : ℝ) / M) atTop
      (𝓝 (if 2 ≤ #t then b t else 0)) := fun t ht => by
    simp only [hhigh]
    split_ifs
    · exact tendsto_floor_natCast_mul_div (hb0 t ht).le
    · simp
  -- the part of the marginal of `i` carried by the large sets
  have hmarg : ∀ i ∈ N, p i - ∑ t ∈ N.powerset with i ∈ t, (if 2 ≤ #t then b t else 0) =
      b {i} := fun i hi => by
    have hsing : ({i} : Finset ι) ∈ N.powerset.filter (i ∈ ·) := by simp [hi]
    rw [← hbp i hi, ← sum_sub_distrib, sum_eq_single_of_mem _ hsing]
    · simp
    · intro t ht hne
      have hit := (mem_filter.1 ht).2
      have h2 : 2 ≤ #t := by
        by_contra hc
        have h1 : #t = 1 := by
          have := card_pos.2 ⟨i, hit⟩
          omega
        obtain ⟨j, rfl⟩ := card_eq_one.1 h1
        exact hne (by rw [mem_singleton.1 hit])
      rw [ite_eq_left h2, sub_self]
  have hsum_lim : ∀ i ∈ N, Tendsto (fun M : ℕ => (⌊(M : ℝ) * p i⌋₊ : ℝ) / M -
      ∑ t ∈ N.powerset with i ∈ t, (high M t : ℝ) / M) atTop (𝓝 (b {i})) := fun i hi => by
    rw [← hmarg i hi]
    exact (tendsto_floor_natCast_mul_div (hp i hi)).sub (tendsto_finsetSum _ fun t ht =>
      hhighlim t (mem_powerset.1 (mem_filter.1 ht).1))
  have hsingle_ok : ∀ᶠ M in atTop, ∀ i ∈ N,
      ∑ t ∈ N.powerset with i ∈ t, high M t ≤ ⌊(M : ℝ) * p i⌋₊ := by
    refine (eventually_all_finset N).2 fun i hi => ?_
    filter_upwards [(hsum_lim i hi).eventually_const_lt (hb0 _ (singleton_subset_iff.2 hi)),
      eventually_gt_atTop 0] with M hM hM0
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM0
    rw [← sum_div, div_sub_div_same, div_pos_iff_of_pos_right hM', sub_pos] at hM
    exact_mod_cast hM.le
  have hsinglelim : ∀ i ∈ N, Tendsto (fun M => (single M i : ℝ) / M) atTop (𝓝 (b {i})) :=
    fun i hi => by
    refine (hsum_lim i hi).congr' ?_
    filter_upwards [hsingle_ok] with M hM
    simp only [hsingle]
    rw [Nat.cast_sub (hM i hi), Nat.cast_sum, sub_div, sum_div]
  -- the total of the nonempty sets
  have hbtotal : ∑ t ∈ N.powerset, (if 2 ≤ #t then b t else 0) + ∑ i ∈ N, b {i} = 1 - b ∅ := by
    have h := sum_congr rfl fun t ht => hsplit b t (mem_powerset.1 ht)
    rw [sum_add_distrib, sum_add_distrib, hb1, sum_ite_eq' N.powerset ∅,
      ite_eq_left (empty_mem_powerset N), sum_comm] at h
    have h' : ∑ i ∈ N, ∑ t ∈ N.powerset, (if t = {i} then b {i} else 0) = ∑ i ∈ N, b {i} :=
      sum_congr rfl fun i hi => by
        rw [sum_ite_eq' N.powerset {i}, ite_eq_left (by simpa using hi)]
    rw [h'] at h
    linarith
  have htot_lim : Tendsto (fun M => 1 - (∑ t ∈ N.powerset, (high M t : ℝ) / M +
      ∑ i ∈ N, (single M i : ℝ) / M)) atTop (𝓝 (b ∅)) := by
    have h := ((tendsto_finsetSum N.powerset fun t ht => hhighlim t (mem_powerset.1 ht)).add
      (tendsto_finsetSum N hsinglelim)).const_sub 1
    rwa [hbtotal, sub_sub_cancel] at h
  have hlow_ok : ∀ᶠ M in atTop, ∑ t ∈ N.powerset, high M t + ∑ i ∈ N, single M i ≤ M := by
    filter_upwards [htot_lim.eventually_const_lt (hb0 ∅ (empty_subset _)),
      eventually_gt_atTop 0] with M hM hM0
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM0
    rw [← sum_div, ← sum_div, ← add_div, sub_pos, div_lt_one hM'] at hM
    exact_mod_cast hM.le
  have hlowlim : Tendsto (fun M => (low M : ℝ) / M) atTop (𝓝 (b ∅)) := by
    refine htot_lim.congr' ?_
    filter_upwards [hlow_ok, eventually_gt_atTop 0] with M hM hM0
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM0.ne'
    simp only [hlow]
    rw [Nat.cast_sub hM, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, sub_div, add_div, sum_div,
      sum_div, div_self hM']
  refine ⟨n, ?_, fun t ht => ?_⟩
  · -- marginals
    filter_upwards [hsingle_ok, hlow_ok] with M hs hl
    constructor
    · simp only [hn]
      rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_ite_eq' N.powerset ∅,
        ite_eq_left (empty_mem_powerset N)]
      have h : ∑ i ∈ N, ∑ t ∈ N.powerset, (if t = {i} then single M i else 0) =
          ∑ i ∈ N, single M i := sum_congr rfl fun i hi => by
        rw [sum_ite_eq' N.powerset {i}, ite_eq_left (by simpa using hi)]
      rw [h]
      simp only [hlow]
      omega
    · intro i hi
      simp only [hn]
      rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_ite_eq' (N.powerset.filter (i ∈ ·)) ∅,
        ite_eq_right (by simp), add_zero]
      have h : ∑ j ∈ N, ∑ t ∈ N.powerset with i ∈ t, (if t = {j} then single M j else 0) =
          single M i := by
        rw [sum_eq_single_of_mem i hi fun j _ hj =>
            sum_eq_zero fun t ht => ite_eq_right fun h => hj ?_,
          sum_ite_eq' (N.powerset.filter (i ∈ ·)) {i}, ite_eq_left (by simp [hi])]
        rw [h, mem_filter, mem_singleton] at ht
        exact ht.2.symm
      rw [h]
      have := hs i hi
      simp only [hsingle]
      omega
  -- limits of the frequencies
  have h := ((hhighlim t ht).add (tendsto_finsetSum N fun i hi =>
    (show Tendsto (fun M => ((if t = {i} then single M i else 0 : ℕ) : ℝ) / M) atTop
        (𝓝 (if t = {i} then b {i} else 0)) by
      split_ifs
      · exact hsinglelim i hi
      · simp))).add (show Tendsto (fun M => ((if t = ∅ then low M else 0 : ℕ) : ℝ) / M) atTop
        (𝓝 (if t = ∅ then b ∅ else 0)) by
      split_ifs
      · exact hlowlim
      · simp)
  rw [hsplit b t ht] at h
  refine h.congr fun M => ?_
  simp only [hn]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, add_div, add_div, sum_div]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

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

/-- **The lifts of a factor with given empirical law.**  Let `x` be a configuration of a lift with
`m i` copies of `i ∈ N` equal to `1`, and let `n t`, `t ⊆ N`, be a table with these vertex marginals
and total `M`.  The permutations for which `n t` copies of the factor see `t` are
`multinomial n / ∏ i ∈ N, C(M, m i)` of all. -/
private theorem card_filter_perm_mul (N : Finset ι) (x : κ → Finset ι) (n : Finset ι → ℕ)
    (m : ι → ℕ) (hm : ∀ i ∈ N, #{c | i ∈ x c} = m i)
    (hn : ∑ t ∈ N.powerset, n t = Fintype.card κ)
    (hnm : ∀ i ∈ N, ∑ t ∈ N.powerset with i ∈ t, n t = m i) :
    #{σ : ι → Equiv.Perm κ | ∀ t ⊆ N, #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N = t} = n t} *
        ∏ i ∈ N, (Fintype.card κ).choose (m i) =
      Nat.multinomial N.powerset n * (Fintype.card κ)! ^ Fintype.card ι := by
  set M := Fintype.card κ with hM
  set z : (ι → Equiv.Perm κ) → κ → N.powerset := fun σ c =>
    ⟨(univ.filter fun i => i ∈ x (σ i c)) ∩ N, mem_powerset.2 inter_subset_right⟩ with hz
  set Y : Finset (κ → N.powerset) := {y | ∀ t, #{c | y c = t} = n t.1} with hY
  have hntot : ∑ t : N.powerset, n t.1 = M := by rw [← hn, sum_coe_sort N.powerset n]
  have hYcard : #Y = Nat.multinomial N.powerset n := by
    rw [hY, card_filter_card_fiber_eq_multinomial (n := fun t : N.powerset => n t.1) hntot,
      Nat.multinomial, Nat.multinomial, sum_coe_sort N.powerset n,
      prod_coe_sort N.powerset fun t => (n t)!]
  have hfib (σ : ι → Equiv.Perm κ) (t : N.powerset) :
      #{c | z σ c = t} = #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N = t.1} :=
    congrArg card (filter_congr fun c _ => Subtype.ext_iff)
  have hset : ({σ : ι → Equiv.Perm κ |
        ∀ t ⊆ N, #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N = t} = n t} :
      Finset (ι → Equiv.Perm κ)) = ({σ | z σ ∈ Y} : Finset (ι → Equiv.Perm κ)) := by
    refine filter_congr fun σ _ => ?_
    simp only [hY, mem_filter, mem_univ, true_and, hfib]
    exact ⟨fun h t => h t.1 (mem_powerset.1 t.2), fun h t ht => h ⟨t, mem_powerset.2 ht⟩⟩
  -- the permutations giving a prescribed `y`
  have hfiber : ∀ y ∈ Y, #{σ : ι → Equiv.Perm κ | z σ = y} * ∏ i ∈ N, M.choose (m i) =
      M ! ^ Fintype.card ι := fun y hy => by
    have hy' : ∀ t : N.powerset, #{c | y c = t} = n t.1 := (mem_filter.1 hy).2
    -- the marginals of `y`
    have hym : ∀ i ∈ N, #{c | i ∈ (y c).1} = m i := fun i hi => by
      have h : #{c | i ∈ (y c).1} =
          ∑ t : N.powerset with i ∈ t.1, #{c | y c = t} := by
        rw [card_eq_sum_card_fiberwise (f := y) (t := univ.filter fun t : N.powerset => i ∈ t.1)
          fun c hc => by simpa using hc]
        refine sum_congr rfl fun t ht => congrArg card ?_
        rw [filter_filter]
        refine filter_congr fun c _ => ⟨And.right, fun h => ⟨?_, h⟩⟩
        rw [h]
        exact (mem_filter.1 ht).2
      rw [h, sum_congr rfl fun t _ => hy' t, ← hnm i hi, sum_filter, sum_filter,
        ← sum_coe_sort N.powerset fun t => if i ∈ t then n t else 0]
    set T : ι → Finset (Equiv.Perm κ) := fun i =>
      {g | i ∈ N → ∀ c, i ∈ x (g c) ↔ i ∈ (y c).1} with hT
    have hsplit : ({σ : ι → Equiv.Perm κ | z σ = y} : Finset (ι → Equiv.Perm κ)) =
        Fintype.piFinset T := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hT, funext_iff, hz,
        Subtype.ext_iff, Finset.ext_iff, mem_inter, mem_filter]
      constructor
      · intro h i hi c
        simpa [hi] using h c i
      · intro h c i
        by_cases hi : i ∈ N
        · simp [hi, h i hi c]
        · have : i ∉ (y c).1 := fun hc => hi (mem_powerset.1 (y c).2 hc)
          simp [hi, this]
    have hTcard (i : ι) : #(T i) * (if i ∈ N then M.choose (m i) else 1) = M ! := by
      by_cases hi : i ∈ N
      swap
      · rw [ite_eq_right hi, mul_one]
        simp [hT, hi, hM, Fintype.card_perm]
      rw [ite_eq_left hi]
      set y₀ : κ → Bool := fun c => decide (i ∈ x c) with hy₀
      set y₁ : κ → Bool := fun c => decide (i ∈ (y c).1) with hy₁
      have hTi : T i = ({g | y₀ ∘ g = y₁} : Finset (Equiv.Perm κ)) := by
        refine filter_congr fun g _ => ?_
        simp [hi, funext_iff, hy₀, hy₁]
      have htrue (w : κ → Finset ι) (hw : #{c | i ∈ w c} = m i) (b : Bool) :
          #{c | decide (i ∈ w c) = b} = if b then m i else M - m i := by
        cases b
        · have h := card_filter_add_card_filter_not (s := univ) (fun c => i ∈ w c)
          rw [hw, card_univ] at h
          simp only [decide_eq_false_iff_not, Bool.false_eq_true, ite_false]
          omega
        · simp only [decide_eq_true_eq, ite_true, hw]
      have hle : m i ≤ M := by
        rw [← hm i hi]
        exact card_le_univ _
      have h0 := htrue x (hm i hi)
      have h1 := htrue (fun c => (y c).1) (hym i hi)
      rw [hTi, card_filter_perm_comp_eq y₀ y₁ fun b => by rw [hy₀, hy₁, h0, h1],
        Fintype.prod_bool]
      simp only [hy₀, h0, ite_true, Bool.false_eq_true, ite_false]
      rw [mul_comm, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hle
    have hprod : ∏ i ∈ N, M.choose (m i) = ∏ i, if i ∈ N then M.choose (m i) else 1 := by
      rw [prod_ite_mem, univ_inter]
    rw [hsplit, Fintype.card_piFinset, hprod, ← prod_mul_distrib,
      prod_congr rfl fun i _ => hTcard i, prod_const, card_univ]
  have hsum := card_eq_sum_card_fiberwise (f := z) (s := {σ | z σ ∈ Y}) (t := Y)
    fun σ hσ => (mem_filter.1 hσ).2
  rw [hset, hsum, sum_mul, sum_congr rfl fun y hy => ?_, sum_const, smul_eq_mul, hYcard]
  rw [← hfiber y hy]
  congr 2
  rw [filter_filter]
  exact filter_congr fun σ _ => ⟨And.right, fun h => ⟨h ▸ hy, h⟩⟩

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
theorem bethe_le_log_sum_prod {A : Type*} [Fintype A] (N : A → Finset ι) (f b : A → Finset ι → ℝ)
    (p : ι → ℝ) (hf0 : ∀ a, ∀ t ⊆ N a, 0 < f a t)
    (hf : ∀ a, ∀ s ⊆ N a, ∀ t ⊆ N a, f a s * f a t ≤ f a (s ∪ t) * f a (s ∩ t))
    (hb0 : ∀ a, ∀ t ⊆ N a, 0 < b a t) (hb1 : ∀ a, ∑ t ∈ (N a).powerset, b a t = 1)
    (hbp : ∀ a, ∀ i ∈ N a, ∑ t ∈ (N a).powerset with i ∈ t, b a t = p i)
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ a, ∑ t ∈ (N a).powerset, (b a t * log (f a t) + negMulLog (b a t)) +
        ∑ i, (1 - (#{a | i ∈ N a} : ℝ)) * binEntropy (p i) ≤
      log (∑ s : Finset ι, ∏ a, f a (s ∩ N a)) := by
  classical
  set Z := ∑ s : Finset ι, ∏ a, f a (s ∩ N a) with hZ
  have hZ0 : 0 < Z :=
    sum_pos (fun s _ => prod_pos fun a _ => hf0 a _ inter_subset_right) univ_nonempty
  -- the tables
  have htab (a : A) := exists_tables (N a) (b a) p (hb0 a) (hb1 a) (hbp a) fun i _ => (hp i).1.le
  choose n hn hnlim using htab
  set m : ℕ → ι → ℕ := fun M i => ⌊(M : ℝ) * p i⌋₊ with hm
  have hmle (M : ℕ) (i : ι) : m M i ≤ M :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (hp i).2.le)
  set d : ι → ℕ := fun i => #{a | i ∈ N a} with hd
  -- the lower bound for the mean over the lifts
  have key : ∀ᶠ M : ℕ in atTop,
      (∑ i, (1 - (d i : ℝ)) * log (M.choose (m M i))) +
        ∑ a, (log (Nat.multinomial (N a).powerset (n a M)) +
          ∑ t ∈ (N a).powerset, (n a M t : ℝ) * log (f a t)) ≤ M * log Z := by
    filter_upwards [eventually_all.2 hn] with M hM
    set F : ℝ := ∏ a, ∏ t ∈ (N a).powerset, f a t ^ n a M t with hF
    set C : ι → ℕ := fun i => M.choose (m M i) with hC
    set X : Finset (Fin M → Finset ι) := {x | ∀ i, #{c | i ∈ x c} = m M i} with hX
    have hC0 (i : ι) : 0 < C i := Nat.choose_pos (hmle M i)
    have hF0 : 0 < F := prod_pos fun a _ => prod_pos fun t ht =>
      pow_pos (hf0 a t (mem_powerset.1 ht)) _
    set P : (Fin M → Finset ι) → Finset (A → ι → Equiv.Perm (Fin M)) := fun x =>
      Fintype.piFinset fun a =>
        {σ | ∀ t ⊆ N a, #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N a = t} = n a M t} with hP
    have hPF : ∀ x, ∀ τ ∈ P x,
        ∏ a, ∏ c, f a ((univ.filter fun i => i ∈ x (τ a i c)) ∩ N a) = F := fun x τ hπ => by
      refine prod_congr rfl fun a _ => ?_
      have hπa := (mem_filter.1 (Fintype.mem_piFinset.1 hπ a)).2
      rw [← prod_fiberwise_of_maps_to' (t := (N a).powerset)
        (g := fun c => (univ.filter fun i => i ∈ x (τ a i c)) ∩ N a)
        (fun c _ => mem_powerset.2 inter_subset_right) (f a)]
      exact prod_congr rfl fun t ht => by rw [prod_const, hπa t (mem_powerset.1 ht)]
    have hPcard : ∀ x ∈ X, (#(P x) : ℝ) * ∏ i, (C i : ℝ) ^ d i =
        (∏ a, (Nat.multinomial (N a).powerset (n a M) : ℝ)) *
          Fintype.card (A → ι → Equiv.Perm (Fin M)) := fun x hx => by
      have hxm := (mem_filter.1 hx).2
      have h (a : A) := card_filter_perm_mul (N a) x (n a M) (m M) (fun i _ => hxm i)
        (by rw [Fintype.card_fin]; exact (hM a).1) (hM a).2
      have h' := prod_congr (rfl : (univ : Finset A) = univ) fun a _ => h a
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ] at h'
      have hdeg : ∏ a, ∏ i ∈ N a, C i = ∏ i, C i ^ d i := by
        have h1 (a : A) : ∏ i ∈ N a, C i = ∏ i, if i ∈ N a then C i else 1 := by
          rw [prod_ite_mem, univ_inter]
        simp only [h1]
        rw [prod_comm]
        exact prod_congr rfl fun i _ => by rw [prod_ite, prod_const, prod_const_one, mul_one]
      simp only [Fintype.card_fin] at h'
      rw [show ∏ a, ∏ i ∈ N a, M.choose (m M i) = ∏ i, C i ^ d i from hdeg] at h'
      have hcard : Fintype.card (A → ι → Equiv.Perm (Fin M)) =
          (M ! ^ Fintype.card ι) ^ Fintype.card A := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
      have hPx : #(P x) = ∏ a, #{σ : ι → Equiv.Perm (Fin M) |
          ∀ t ⊆ N a, #{c | (univ.filter fun i => i ∈ x (σ i c)) ∩ N a = t} = n a M t} :=
        Fintype.card_piFinset _
      rw [hPx, hcard]
      exact_mod_cast h'
    have hXcard : #X = ∏ i, C i := by
      have h := card_filter_copies (κ := Fin M) (m M)
      rwa [Fintype.card_fin] at h
    have hlift (τ : A → ι → Equiv.Perm (Fin M)) :
        ∑ x : Fin M → Finset ι, ∏ a, ∏ c, f a ((univ.filter fun i => i ∈ x (τ a i c)) ∩ N a) ≤
          Z ^ M := by
      have h := sum_prod_perm_le_pow (κ := Fin M) (fun a s => f a (s ∩ N a))
        (fun a s => hf0 a _ inter_subset_right) (fun a s t => by
          rw [union_inter_distrib_right, inter_inter_distrib_right]
          exact hf a _ inter_subset_right _ inter_subset_right) τ
      rwa [Fintype.card_fin] at h
    have hsum : ∑ x ∈ X, (#(P x) : ℝ) * F ≤
        Fintype.card (A → ι → Equiv.Perm (Fin M)) * Z ^ M := by
      have h1 : ∀ x ∈ X, (#(P x) : ℝ) * F ≤
          ∑ τ : A → ι → Equiv.Perm (Fin M),
            ∏ a, ∏ c, f a ((univ.filter fun i => i ∈ x (τ a i c)) ∩ N a) := fun x _ => by
        rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl (hPF x)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun τ _ _ =>
          prod_nonneg fun a _ => prod_nonneg fun c _ => (hf0 a _ inter_subset_right).le
      refine (sum_le_sum h1).trans ?_
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun x _ _ => sum_nonneg fun τ _ =>
        prod_nonneg fun a _ => prod_nonneg fun c _ => (hf0 a _ inter_subset_right).le).trans ?_
      rw [sum_comm]
      exact (sum_le_sum fun τ _ => hlift τ).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
    have hmain : (∏ i, (C i : ℝ)) * (∏ a, (Nat.multinomial (N a).powerset (n a M) : ℝ)) * F ≤
        Z ^ M * ∏ i, (C i : ℝ) ^ d i := by
      have hcard0 : (0 : ℝ) < Fintype.card (A → ι → Equiv.Perm (Fin M)) :=
        Nat.cast_pos.2 Fintype.card_pos
      refine le_of_mul_le_mul_left ?_ hcard0
      have h := mul_le_mul_of_nonneg_right hsum
        (prod_nonneg fun i (_ : i ∈ univ) => pow_nonneg (Nat.cast_nonneg (α := ℝ) (C i)) (d i))
      rw [sum_mul] at h
      have h2 : ∀ x ∈ X, (#(P x) : ℝ) * F * ∏ i, (C i : ℝ) ^ d i =
          (∏ a, (Nat.multinomial (N a).powerset (n a M) : ℝ)) *
            Fintype.card (A → ι → Equiv.Perm (Fin M)) * F := fun x hx => by
        rw [mul_right_comm, hPcard x hx]
      rw [sum_congr rfl h2, sum_const, hXcard, nsmul_eq_mul, Nat.cast_prod] at h
      exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))
    have hmult (a : A) : (0 : ℝ) < Nat.multinomial (N a).powerset (n a M) :=
      Nat.cast_pos.2 (Nat.multinomial_pos _ _)
    have hC0' (i : ι) : (0 : ℝ) < C i := Nat.cast_pos.2 (hC0 i)
    have h := log_le_log (mul_pos (mul_pos (prod_pos fun i _ => hC0' i)
      (prod_pos fun a _ => hmult a)) hF0) hmain
    have hlogF : log F = ∑ a, ∑ t ∈ (N a).powerset, (n a M t : ℝ) * log (f a t) := by
      rw [hF, log_prod fun a _ => (prod_pos fun t ht =>
        pow_pos (hf0 a t (mem_powerset.1 ht)) _).ne']
      refine sum_congr rfl fun a _ => ?_
      rw [log_prod fun t ht => (pow_pos (hf0 a t (mem_powerset.1 ht)) _).ne']
      exact sum_congr rfl fun t _ => log_pow _ _
    rw [log_mul (mul_pos (prod_pos fun i _ => hC0' i) (prod_pos fun a _ => hmult a)).ne' hF0.ne',
      log_mul (prod_pos fun i _ => hC0' i).ne' (prod_pos fun a _ => hmult a).ne',
      log_mul (pow_pos hZ0 _).ne' (prod_pos fun i _ => pow_pos (hC0' i) _).ne',
      log_prod fun i _ => (hC0' i).ne', log_prod fun a _ => (hmult a).ne', hlogF, log_pow,
      log_prod fun i _ => (pow_pos (hC0' i) _).ne'] at h
    simp only [log_pow] at h
    have hsplit : ∑ i, (1 - (d i : ℝ)) * log (C i) =
        ∑ i, log (C i) - ∑ i, (d i : ℝ) * log (C i) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_add_distrib]
    simp only [hC] at h hsplit
    linarith
  -- growth rates
  have hmult (a : A) : Tendsto (fun M : ℕ => log (Nat.multinomial (N a).powerset (n a M)) / M)
      atTop (𝓝 (∑ t ∈ (N a).powerset, negMulLog (b a t))) := by
    refine (tendsto_log_factorial_sub_sum_div (fun t ht => hb0 a t (mem_powerset.1 ht))
      ((hn a).mono fun M h => h.1) fun t ht => hnlim a t (mem_powerset.1 ht)).congr' ?_
    filter_upwards [hn a] with M hM
    have h := congrArg (fun k : ℕ => log k) (Nat.multinomial_spec (N a).powerset (n a M))
    simp only [hM.1, Nat.cast_mul, Nat.cast_prod] at h
    rw [log_mul (prod_pos fun t _ => Nat.cast_pos.2 (Nat.factorial_pos _)).ne'
      (Nat.cast_pos.2 (Nat.multinomial_pos _ _)).ne',
      log_prod fun t _ => (Nat.cast_pos.2 (Nat.factorial_pos _)).ne'] at h
    rw [← h, add_sub_cancel_left]
  have hchoose (i : ι) : Tendsto (fun M : ℕ => log (M.choose (m M i)) / M) atTop
      (𝓝 (binEntropy (p i))) :=
    Nat.tendsto_log_choose_div tendsto_id (fun M => hmle M i)
      (tendsto_floor_natCast_mul_div (hp i).1.le)
  -- the frequencies of the factors
  have henergy (a : A) : Tendsto (fun M : ℕ => ∑ t ∈ (N a).powerset,
      (n a M t : ℝ) / M * log (f a t)) atTop (𝓝 (∑ t ∈ (N a).powerset, b a t * log (f a t))) :=
    tendsto_finsetSum _ fun t ht => (hnlim a t (mem_powerset.1 ht)).mul_const _
  have hlim := (tendsto_finsetSum univ fun i (_ : i ∈ univ) =>
      (hchoose i).const_mul (1 - (d i : ℝ))).add
    (tendsto_finsetSum univ fun a (_ : a ∈ univ) => (hmult a).add (henergy a))
  have hle := le_of_tendsto hlim (b := log Z) (by
    filter_upwards [key, eventually_gt_atTop 0] with M hM hM0
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM0
    have h : ∑ i, (1 - (d i : ℝ)) * (log (M.choose (m M i)) / M) +
        ∑ a, (log (Nat.multinomial (N a).powerset (n a M)) / M +
          ∑ t ∈ (N a).powerset, (n a M t : ℝ) / M * log (f a t)) =
        (∑ i, (1 - (d i : ℝ)) * log (M.choose (m M i)) +
          ∑ a, (log (Nat.multinomial (N a).powerset (n a M)) +
            ∑ t ∈ (N a).powerset, (n a M t : ℝ) * log (f a t))) / M := by
      rw [add_div, sum_div, sum_div]
      congr 1
      · exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
      · refine sum_congr rfl fun a _ => ?_
        rw [add_div, sum_div]
        exact congrArg _ (sum_congr rfl fun t _ => div_mul_eq_mul_div _ _ _)
    rw [h, div_le_iff₀' hM']
    exact hM)
  refine le_trans (le_of_eq ?_) hle
  rw [add_comm (∑ i, _ * binEntropy _)]
  congr 1
  · exact sum_congr rfl fun a _ => by rw [sum_add_distrib, add_comm]

end Finset
