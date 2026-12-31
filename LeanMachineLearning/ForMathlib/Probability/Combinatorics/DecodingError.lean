/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.PivotalIsoperimetry

/-!
# The sharp threshold of the decoding error of a binary code

A word of a binary code is sent through a channel which changes each letter independently with
probability `p`, and the received word is decoded to a nearest word of the code. The probability of
an error goes from nearly `0` to nearly `1` in a short interval of `p` if the distances between the
words are large.

We identify the words with subsets of a finite set `u`. After subtraction of the word that was sent
an error is an increasing event. It is the union, over the differences `c` of the words, of the
events that the random set `s` has at least a given number of elements of `c`. If `s` is no error
and becomes one by adding an element of `c`, then this holds for every element of `c \ s`. So
Margulis' theorem for the outer boundary applies, and it gives a bound in terms of `1 - p`.

## Main results

* `ProbabilityTheory.setBernoulli_real_decoding_le_cdf`,
  `ProbabilityTheory.cdf_le_setBernoulli_real_decoding`: the bounds below and above the parameter at
  which the probability of an error is `1 / 2`.
* `ProbabilityTheory.exists_ncard_mem_pivotalSet_decoding_lt`: the inner boundary of the event of an
  error does not have the property which Margulis' theorem needs.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 10.9.
-/

public section

open MeasureTheory Set unitInterval

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι] {u : Finset ι}

omit [Countable ι] in
/-- A union of threshold events is increasing. -/
private theorem isUpperSet_setOf_exists_ncard_inter {𝒞 : Set (Set ι)}
    (h𝒞 : ∀ c ∈ 𝒞, c ⊆ (u : Set ι)) (r : ℕ) :
    IsUpperSet {s : Set ι | ∃ c ∈ 𝒞, c.ncard + r ≤ 2 * (s ∩ c).ncard} := by
  rintro s t hst ⟨c, hc, h⟩
  exact ⟨c, hc, h.trans (Nat.mul_le_mul_left 2 (ncard_le_ncard (inter_subset_inter_left c hst)
    (u.finite_toSet.subset (inter_subset_right.trans (h𝒞 c hc)))))⟩

omit [Countable ι] in
/-- If a set `s` becomes an element of a union of threshold events by adding one element, then this
holds for all elements of `c \ s` for one of the sets `c`. -/
theorem le_ncard_mem_pivotalSet_threshold {𝒞 : Set (Set ι)} (h𝒞 : ∀ c ∈ 𝒞, c ⊆ (u : Set ι))
    {r k : ℕ} (hk : ∀ c ∈ 𝒞, 2 * k + r ≤ c.ncard + 2) {s : Set ι} {i : ι}
    (hi : i ∈ (u : Set ι) \ s)
    (h : s ∈ pivotalSet {s | ∃ c ∈ 𝒞, c.ncard + r ≤ 2 * (s ∩ c).ncard} i) :
    k ≤ {j ∈ (u : Set ι) \ s |
      s ∈ pivotalSet {s | ∃ c ∈ 𝒞, c.ncard + r ≤ 2 * (s ∩ c).ncard} j}.ncard := by
  have hfin (t : Set ι) (c : Set ι) (hc : c ∈ 𝒞) : (t ∩ c).Finite :=
    u.finite_toSet.subset (inter_subset_right.trans (h𝒞 c hc))
  have hS := isUpperSet_setOf_exists_ncard_inter h𝒞 r
  rw [hS.pivotalSet_eq] at h
  obtain ⟨⟨c, hc, hic⟩, hn⟩ := h
  rw [Set.mem_ofPred_eq, sdiff_singleton_eq_self hi.2] at hn
  have hsc : 2 * (s ∩ c).ncard < c.ncard + r := not_le.1 fun hle => hn ⟨c, hc, hle⟩
  have hins (j : ι) (hj : j ∈ c \ s) : (insert j s ∩ c).ncard = (s ∩ c).ncard + 1 := by
    have hjs : j ∉ s ∩ c := fun h => hj.2 h.1
    rw [insert_inter_of_mem hj.1, ncard_insert_of_notMem hjs (hfin s c hc)]
  have hic' : i ∈ c := by
    by_contra h
    rw [insert_inter_of_notMem h] at hic
    exact hsc.not_ge hic
  rw [hins i ⟨hic', hi.2⟩] at hic
  have hsub : c \ s ⊆ {j ∈ (u : Set ι) \ s |
      s ∈ pivotalSet {s | ∃ c ∈ 𝒞, c.ncard + r ≤ 2 * (s ∩ c).ncard} j} := fun j hj => by
    refine ⟨⟨h𝒞 c hc hj.1, hj.2⟩, ?_⟩
    rw [hS.pivotalSet_eq]
    refine ⟨⟨c, hc, (hins j hj).symm ▸ hic⟩, ?_⟩
    rwa [Set.mem_ofPred_eq, sdiff_singleton_eq_self hj.2]
  refine le_trans ?_ (ncard_le_ncard hsub (u.finite_toSet.subset fun j hj => hj.1.1))
  have hcs := ncard_inter_add_ncard_sdiff_eq_ncard c s (u.finite_toSet.subset (h𝒞 c hc))
  rw [inter_comm] at hcs
  have := hk c hc
  omega

omit [Countable ι] in
/-- A word `s` is at least `r` closer to `c` than to `∅` if and only if it has enough elements of
`c`. -/
private theorem ncard_symmDiff_add_le_iff {s c : Set ι} (hs : s.Finite) (hc : c.Finite) (r : ℕ) :
    (symmDiff s c).ncard + r ≤ s.ncard ↔ c.ncard + r ≤ 2 * (s ∩ c).ncard := by
  have h1 := ncard_inter_add_ncard_sdiff_eq_ncard s c hs
  have h2 := ncard_inter_add_ncard_sdiff_eq_ncard c s hc
  have h3 : (symmDiff s c).ncard = (s \ c).ncard + (c \ s).ncard :=
    ncard_union_eq disjoint_sdiff_sdiff hs.sdiff hc.sdiff
  rw [inter_comm] at h2
  omega

/-- The decoding error as a union of threshold events. -/
private theorem setBernoulli_real_decoding_eq {C : Set (Set ι)} (hC : ∀ w ∈ C, w ⊆ (u : Set ι))
    {v : Set ι} (hv : v ⊆ (u : Set ι)) (r : ℕ) (p : I) :
    setBer((u : Set ι), p).real {s | ∃ w ∈ C, w ≠ v ∧
        (symmDiff (symmDiff v s) w).ncard + r ≤ (symmDiff (symmDiff v s) v).ncard} =
      setBer((u : Set ι), p).real
        {s | ∃ c ∈ symmDiff v '' (C \ {v}), c.ncard + r ≤ 2 * (s ∩ c).ncard} := by
  refine measureReal_congr <| Filter.eventuallyEqSet_iff.2 <|
    setBernoulli_ae_subset.mono fun s hs => ?_
  have hfin {t : Set ι} (ht : t ⊆ (u : Set ι)) : t.Finite := u.finite_toSet.subset ht
  have h1 : symmDiff (symmDiff v s) v = s := by
    rw [symmDiff_comm v s, symmDiff_symmDiff_cancel_right]
  have h2 (w : Set ι) : symmDiff (symmDiff v s) w = symmDiff s (symmDiff v w) := by
    rw [symmDiff_comm v s, symmDiff_assoc]
  simp only [Set.mem_ofPred_eq, exists_mem_image, Set.mem_sdiff, Set.mem_singleton_iff, h1, h2,
    and_assoc]
  refine exists_congr fun w => and_congr_right fun hw => and_congr_right fun _ => ?_
  exact ncard_symmDiff_add_le_iff (hfin hs)
    ((hfin hv).union (hfin (hC w hw)) |>.subset symmDiff_subset_union) r

omit [Countable ι] in
/-- The family of threshold events of a code satisfies the hypothesis of Margulis' theorem. -/
private theorem isUpperSet_and_le_ncard_decoding {C : Set (Set ι)}
    (hC : ∀ w ∈ C, w ⊆ (u : Set ι)) {v : Set ι} (hv : v ⊆ (u : Set ι)) {r k : ℕ}
    (hk : ∀ w ∈ C, w ≠ v → 2 * k + r ≤ (symmDiff v w).ncard + 2) :
    IsUpperSet {s | ∃ c ∈ symmDiff v '' (C \ {v}), c.ncard + r ≤ 2 * (s ∩ c).ncard} ∧
      ∀ s ⊆ (u : Set ι), ∀ i ∈ (u : Set ι) \ s,
        s ∈ pivotalSet {s | ∃ c ∈ symmDiff v '' (C \ {v}), c.ncard + r ≤ 2 * (s ∩ c).ncard} i →
        (k : ℝ) ≤ {j ∈ (u : Set ι) \ s | s ∈ pivotalSet
          {s | ∃ c ∈ symmDiff v '' (C \ {v}), c.ncard + r ≤ 2 * (s ∩ c).ncard} j}.ncard := by
  have h𝒞 : ∀ c ∈ symmDiff v '' (C \ {v}), c ⊆ (u : Set ι) := by
    rintro _ ⟨w, hw, rfl⟩
    exact symmDiff_subset_union.trans (union_subset hv (hC w hw.1))
  refine ⟨isUpperSet_setOf_exists_ncard_inter h𝒞 r, fun s hs i hi h => Nat.cast_le.2 ?_⟩
  refine le_ncard_mem_pivotalSet_threshold h𝒞 ?_ hi h
  rintro _ ⟨w, hw, rfl⟩
  exact hk w hw.1 hw.2

/-- **The sharp threshold of the decoding error, below the threshold** (Boucheron, Lugosi and
Massart, Exercise 10.9, with `1 - p` in place of `p`). A word is a subset of `u`, and `C` is a code,
that is, any family of words. The word `v` is sent, and the received word is `v ∆ s` for the random
subset `s` of `u` with parameter `p`. An error is that some other word `w` of `C` satisfies
`d (v ∆ s, w) + r ≤ d (v ∆ s, v)` for the Hamming distance `d`. For `r = 0` a tie is an error, and
for `r = 1` it is not. Let the probability of an error be `1 / 2` at `c`, and let the distances
between `v` and the other words of `C` be at least `2 k + r - 2`. For `p ≤ c` the probability of an
error is at most `Φ (√(2 k) (√(log (1 / (1 - p))) - √(log (1 / (1 - c)))))`.

If all distances are at least `2 Δ`, then `k = Δ` is possible for `r = 1`, and `k = Δ + 1` for
`r = 0`. The code need not be linear. -/
theorem setBernoulli_real_decoding_le_cdf {C : Set (Set ι)} (hC : ∀ w ∈ C, w ⊆ (u : Set ι))
    {v : Set ι} (hv : v ⊆ (u : Set ι)) {r k : ℕ}
    (hk : ∀ w ∈ C, w ≠ v → 2 * k + r ≤ (symmDiff v w).ncard + 2) {p c : I}
    (hc : setBer((u : Set ι), c).real {s | ∃ w ∈ C, w ≠ v ∧
      (symmDiff (symmDiff v s) w).ncard + r ≤ (symmDiff (symmDiff v s) v).ncard} = 1 / 2)
    (hpc : p ≤ c) :
    setBer((u : Set ι), p).real {s | ∃ w ∈ C, w ≠ v ∧
        (symmDiff (symmDiff v s) w).ncard + r ≤ (symmDiff (symmDiff v s) v).ncard} ≤
      cdf (gaussianReal 0 1)
        (√(2 * k) * (√(Real.log (1 / (1 - p))) - √(Real.log (1 / (1 - c))))) := by
  rw [setBernoulli_real_decoding_eq hC hv] at hc ⊢
  obtain ⟨hS, h⟩ := isUpperSet_and_le_ncard_decoding hC hv hk
  exact hS.setBernoulli_real_le_cdf_of_sdiff h hc hpc

/-- **The sharp threshold of the decoding error, above the threshold** (Boucheron, Lugosi and
Massart, Exercise 10.9, with `1 - p` in place of `p`): for `c ≤ p < 1` the bound of
`setBernoulli_real_decoding_le_cdf` is a lower bound for the probability of an error. -/
theorem cdf_le_setBernoulli_real_decoding {C : Set (Set ι)} (hC : ∀ w ∈ C, w ⊆ (u : Set ι))
    {v : Set ι} (hv : v ⊆ (u : Set ι)) {r k : ℕ}
    (hk : ∀ w ∈ C, w ≠ v → 2 * k + r ≤ (symmDiff v w).ncard + 2) {p c : I}
    (hc : setBer((u : Set ι), c).real {s | ∃ w ∈ C, w ≠ v ∧
      (symmDiff (symmDiff v s) w).ncard + r ≤ (symmDiff (symmDiff v s) v).ncard} = 1 / 2)
    (hcp : c ≤ p) (hp : (p : ℝ) < 1) :
    cdf (gaussianReal 0 1)
        (√(2 * k) * (√(Real.log (1 / (1 - p))) - √(Real.log (1 / (1 - c))))) ≤
      setBer((u : Set ι), p).real {s | ∃ w ∈ C, w ≠ v ∧
        (symmDiff (symmDiff v s) w).ncard + r ≤ (symmDiff (symmDiff v s) v).ncard} := by
  rw [setBernoulli_real_decoding_eq hC hv] at hc ⊢
  obtain ⟨hS, h⟩ := isUpperSet_and_le_ncard_decoding hC hv hk
  exact hS.cdf_le_setBernoulli_real_of_sdiff h hc hcp hp

/-- **An error word with few pivotal elements.** Theorem 10.11 of Boucheron, Lugosi and Massart
cannot be applied directly to the errors of a linear code with minimal distance `2 Δ`. It needs that
each error `s` from which the removal of one element gives a correctly decoded word has at least `Δ`
such elements. In this linear code with four words and minimal distance `6` the error `{0, 3, 4, 6}`
has only two of them, `3` and `4`. Ties are errors here. -/
theorem exists_ncard_mem_pivotalSet_decoding_lt :
    ∃ C : Set (Set (Fin 9)), ∅ ∈ C ∧ (∀ v ∈ C, ∀ w ∈ C, symmDiff v w ∈ C) ∧
      (∀ v ∈ C, ∀ w ∈ C, v ≠ w → 2 * 3 ≤ (symmDiff v w).ncard) ∧
      ∃ s : Set (Fin 9), ∃ i ∈ s,
        s ∈ pivotalSet {s | ∃ w ∈ C, w ≠ ∅ ∧ (symmDiff s w).ncard ≤ s.ncard} i ∧
        {j ∈ s | s ∈ pivotalSet
          {s | ∃ w ∈ C, w ≠ ∅ ∧ (symmDiff s w).ncard ≤ s.ncard} j}.ncard < 3 := by
  let D : Finset (Finset (Fin 9)) :=
    {∅, {0, 1, 2, 3, 4, 5}, {3, 4, 5, 6, 7, 8}, {0, 1, 2, 6, 7, 8}}
  let t : Finset (Fin 9) := {0, 3, 4, 6}
  have hE (a : Finset (Fin 9)) : (a : Set (Fin 9)) ∈ {s : Set (Fin 9) |
      ∃ w ∈ (fun b : Finset (Fin 9) => (b : Set (Fin 9))) '' D, w ≠ ∅ ∧
        (symmDiff s w).ncard ≤ s.ncard} ↔ ∃ b ∈ D, b ≠ ∅ ∧ (symmDiff a b).card ≤ a.card := by
    simp only [Set.mem_ofPred_eq, exists_mem_image, ← Finset.coe_symmDiff, ncard_coe_finset, ne_eq,
      Finset.coe_eq_empty, Finset.mem_coe]
  have hpiv (j : Fin 9) : (t : Set (Fin 9)) ∈ pivotalSet {s : Set (Fin 9) |
      ∃ w ∈ (fun b : Finset (Fin 9) => (b : Set (Fin 9))) '' D, w ≠ ∅ ∧
        (symmDiff s w).ncard ≤ s.ncard} j ↔
      ¬((∃ b ∈ D, b ≠ ∅ ∧ (symmDiff (insert j t) b).card ≤ (insert j t).card) ↔
        ∃ b ∈ D, b ≠ ∅ ∧ (symmDiff (t \ {j}) b).card ≤ (t \ {j}).card) := by
    simp only [mem_pivotalSet, ← hE, Finset.coe_insert j t, Finset.coe_sdiff,
      Finset.coe_singleton]
  refine ⟨(fun b : Finset (Fin 9) => (b : Set (Fin 9))) '' D, ⟨∅, by decide, by simp⟩, ?_, ?_,
    t, 3, by decide, (hpiv 3).2 (by decide), ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h : ∀ a ∈ D, ∀ b ∈ D, symmDiff a b ∈ D := by decide +kernel
    exact ⟨_, h a ha b hb, Finset.coe_symmDiff⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → 2 * 3 ≤ (symmDiff a b).card := by decide +kernel
    dsimp only
    rw [← Finset.coe_symmDiff, ncard_coe_finset]
    exact h a ha b hb fun h => hab (congrArg _ h)
  · simp only [hpiv]
    refine (ncard_le_ncard (t := (({3, 4} : Finset (Fin 9)) : Set (Fin 9))) ?_
      (Finset.finite_toSet _)).trans_lt (by rw [ncard_coe_finset]; decide)
    rintro j ⟨hj, h⟩
    revert j
    decide

end ProbabilityTheory
