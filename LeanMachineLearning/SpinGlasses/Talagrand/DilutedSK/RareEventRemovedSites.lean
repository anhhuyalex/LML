/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.BlockCountEvents
public import LeanMachineLearning.ForMathlib.Data.Nat.ChooseLowerBound

/-!
# The rare event of the cavity method with `k` removed sites

Section 6.4 of Talagrand's book removes a set `A` of `k` sites. The clauses that meet `A` give the
terms `θ_j(σ_{I_j}, ε_ℓ)` of (6.73) and (6.84), where `I_j = I \ A` and `ℓ` is the removed site of
the clause. The cavity argument needs that every clause carrying a term has exactly one site in `A`,
that no clause carries two terms, and that the sets `I_j` of different terms are disjoint. The
exceptional event `Ω` (6.78) has probability `O(k² / N)` (6.79). In the per-clause representation
of Exercise 6.2.3 (a Poisson count `r I` of mean `lam` for each `p`-subset `I`), `Ω` is the union
of three events: some clause with two sites in `A` carries a term, some clause meeting `A` carries
two terms, or two different clauses meeting `A` carry terms and share a site outside `A`.

## Main declarations

* `SpinGlasses.card_filter_not_disjoint_le`: at most `k binom(N - 1, p - 1)` clauses meet `A`.
* `SpinGlasses.measure_removedSites_bad_le`: `(N - 1) P(Ω) ≤ k²(p-1)γ + kγ² + k²(p-1)²γ²`, with
  `γ = lam binom(N - 1, p - 1)`; for `2 ≤ p < N`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.78), (6.79).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [DecidableEq ι]

section Counting

variable (p : ℕ) (A : Finset ι)

/-- At most `k binom(N - 1, p - 1)` clauses meet a set `A` of `k` sites. -/
theorem card_filter_not_disjoint_le :
    #{I : {I : Finset ι // I.card = p} | ¬ Disjoint I.val A} ≤
      A.card * (Fintype.card ι - 1).choose (p - 1) := by
  have hsub : ({I : {I : Finset ι // I.card = p} | ¬ Disjoint I.val A} : Finset _) ⊆
      A.biUnion fun a => {I : {I : Finset ι // I.card = p} | ({a} : Finset ι) ⊆ I.val} := by
    intro I hI
    simp only [mem_filter, mem_univ, true_and, Finset.not_disjoint_iff] at hI
    obtain ⟨a, haI, haA⟩ := hI
    exact mem_biUnion.2 ⟨a, haA, by simpa using haI⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  have := card_filter_subset_clause_le p ({a} : Finset ι)
  rwa [card_singleton] at this

/-- The clauses that meet a set `A` of `k` sites have total rate at most
`k lam binom(N - 1, p - 1)`. -/
theorem sum_rate_not_disjoint_le (lam : ℝ≥0) :
    ((∑ _I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, lam : ℝ≥0) : ℝ) ≤
      A.card * ((lam : ℝ) * (Fintype.card ι - 1).choose (p - 1)) := by
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_subtype]
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (card_filter_not_disjoint_le p A))
    (NNReal.coe_nonneg lam)
  push_cast at h ⊢
  exact h.trans_eq (by ring)

/-- Clauses with two sites in `A`:
`(N - 1) · #{I | 2 ≤ |I ∩ A|} ≤ k² (p - 1) binom(N - 1, p - 1)`. -/
theorem card_mul_card_filter_two_le_card_inter_le :
    (Fintype.card ι - 1) * #{I : {I : Finset ι // I.card = p} | 2 ≤ #(I.val ∩ A)} ≤
      A.card ^ 2 * ((p - 1) * (Fintype.card ι - 1).choose (p - 1)) := by
  have hsub : ({I : {I : Finset ι // I.card = p} | 2 ≤ #(I.val ∩ A)} : Finset _) ⊆
      A.offDiag.biUnion fun x => {I : {I : Finset ι // I.card = p} | {x.1, x.2} ⊆ I.val} := by
    intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hI
    refine mem_biUnion.2 ⟨(a, b), ?_, ?_⟩
    · simp only [mem_offDiag]
      exact ⟨(mem_inter.1 ha).2, (mem_inter.1 hb).2, hab⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (mem_inter.1 ha).1
      · exact (mem_inter.1 hb).1
  calc (Fintype.card ι - 1) * #{I : {I : Finset ι // I.card = p} | 2 ≤ #(I.val ∩ A)}
      ≤ (Fintype.card ι - 1) * ∑ x ∈ A.offDiag,
          #{I : {I : Finset ι // I.card = p} | {x.1, x.2} ⊆ I.val} :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ x ∈ A.offDiag, (Fintype.card ι - 1) *
          #{I : {I : Finset ι // I.card = p} | {x.1, x.2} ⊆ I.val} := mul_sum _ _ _
    _ ≤ ∑ _x ∈ A.offDiag, (p - 1) * (Fintype.card ι - 1).choose (p - 1) :=
        sum_le_sum fun x hx => card_mul_card_filter_pair_subset_clause_le p
          (mem_offDiag.1 hx).2.2
    _ = A.offDiag.card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1)) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := by
        refine Nat.mul_le_mul_right _ ?_
        rw [offDiag_card, sq]
        exact Nat.sub_le _ _

/-- For a clause `I` meeting `A`, the clauses `I'` that meet `A`, differ from `I` and share a site
with `I` outside `A` number at most `(p-1)² k binom(N-1, p-1) / (N - 1)`. -/
theorem card_mul_card_filter_share_le {I : {I : Finset ι // I.card = p}}
    (hI : ¬ Disjoint I.val A) :
    (Fintype.card ι - 1) * #{I' : {I : Finset ι // I.card = p} | ¬ Disjoint I'.val A ∧
        ¬ Disjoint (I.val \ A) (I'.val \ A)} ≤
      (p - 1) * (A.card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1))) := by
  have hsub : ({I' : {I : Finset ι // I.card = p} | ¬ Disjoint I'.val A ∧
        ¬ Disjoint (I.val \ A) (I'.val \ A)} : Finset _) ⊆
      (I.val \ A).biUnion fun x => A.biUnion fun a =>
        {I' : {I : Finset ι // I.card = p} | {x, a} ⊆ I'.val} := by
    intro I' hI'
    simp only [mem_filter, mem_univ, true_and, Finset.not_disjoint_iff] at hI'
    obtain ⟨⟨a, haI', haA⟩, x, hx, hx'⟩ := hI'
    refine mem_biUnion.2 ⟨x, hx, mem_biUnion.2 ⟨a, haA, ?_⟩⟩
    simp only [mem_filter, mem_univ, true_and]
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (mem_sdiff.1 hx').1
    · exact haI'
  have hcard : (I.val \ A).card ≤ p - 1 := by
    have : (I.val \ A).card < I.val.card := by
      refine card_lt_card ⟨sdiff_subset, fun h => ?_⟩
      obtain ⟨a, haI, haA⟩ := Finset.not_disjoint_iff.1 hI
      exact (mem_sdiff.1 (h haI)).2 haA
    have := I.property
    omega
  calc _ ≤ (Fintype.card ι - 1) * ∑ x ∈ I.val \ A, ∑ a ∈ A,
        #{I' : {I : Finset ι // I.card = p} | {x, a} ⊆ I'.val} := by
        refine Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_biUnion_le.trans ?_))
        exact sum_le_sum fun x _ => card_biUnion_le
    _ = ∑ x ∈ I.val \ A, ∑ a ∈ A, (Fintype.card ι - 1) *
        #{I' : {I : Finset ι // I.card = p} | {x, a} ⊆ I'.val} := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => mul_sum _ _ _
    _ ≤ ∑ _x ∈ I.val \ A, ∑ _a ∈ A, (p - 1) * (Fintype.card ι - 1).choose (p - 1) := by
        refine sum_le_sum fun x hx => sum_le_sum fun a ha => ?_
        refine card_mul_card_filter_pair_subset_clause_le p ?_
        rintro rfl
        exact (mem_sdiff.1 hx).2 ha
    _ = (I.val \ A).card * (A.card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1))) := by
        simp only [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- Pairs of different clauses that meet `A` and share a site outside `A`:
`(N - 1) · #pairs ≤ k² (p - 1)² binom(N - 1, p - 1)²`. -/
theorem card_mul_card_filter_pairs_le :
    (Fintype.card ι - 1) * #{x : {I : Finset ι // I.card = p} × {I : Finset ι // I.card = p} |
        x.1 ≠ x.2 ∧ ¬ Disjoint x.1.val A ∧ ¬ Disjoint x.2.val A ∧ ¬ Disjoint (x.1.val \ A)
            (x.2.val \ A)} ≤
      (A.card * (Fintype.card ι - 1).choose (p - 1)) *
        ((p - 1) * (A.card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1)))) := by
  set P3 := ({x : {I : Finset ι // I.card = p} × {I : Finset ι // I.card = p} |
        x.1 ≠ x.2 ∧ ¬ Disjoint x.1.val A ∧ ¬ Disjoint x.2.val A ∧
          ¬ Disjoint (x.1.val \ A) (x.2.val \ A)} : Finset _) with hP3
  set M := ({I : {I : Finset ι // I.card = p} | ¬ Disjoint I.val A} : Finset _) with hM
  have hmaps : ∀ x ∈ P3, x.1 ∈ M := fun x hx => by
    simp only [hP3, hM, mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2.1
  have hfiber := card_eq_sum_card_fiberwise (f := Prod.fst) hmaps
  have hbound : ∀ I ∈ M, (Fintype.card ι - 1) * #{x ∈ P3 | x.1 = I} ≤
      (p - 1) * (A.card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1))) := by
    intro I hI
    have hI' : ¬ Disjoint I.val A := by simpa [hM] using hI
    refine le_trans (Nat.mul_le_mul_left _ ?_) (card_mul_card_filter_share_le p A hI')
    refine card_le_card_of_injOn Prod.snd (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · simp only [hP3, Finset.mem_coe, mem_filter, mem_univ, true_and] at hx
      obtain ⟨⟨_, h2, h3, h4⟩, h5⟩ := hx
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨h3, ?_⟩
      rw [← h5]; exact h4
    · simp only [hP3, Finset.mem_coe, mem_filter, mem_univ, true_and] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
  calc (Fintype.card ι - 1) * #P3
      = (Fintype.card ι - 1) * ∑ I ∈ M, #{x ∈ P3 | x.1 = I} := by rw [← hfiber]
    _ = ∑ I ∈ M, (Fintype.card ι - 1) * #{x ∈ P3 | x.1 = I} := mul_sum _ _ _
    _ ≤ ∑ _I ∈ M, (p - 1) * (A.card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1))) :=
        sum_le_sum hbound
    _ = M.card * ((p - 1) * (A.card * ((p - 1) * (Fintype.card ι - 1).choose (p - 1)))) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_not_disjoint_le p A)

end Counting

section Probability

variable [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν] (p : ℕ) (A : Finset ι)
  (lam : ℝ≥0)

/-- **The rare event (6.78)–(6.79) for `k` removed sites, per-clause form.** For `2 ≤ p < N` and
independent counts `Po(lam)` of the `p`-clauses, the probability of the event `Ω` that (a) a clause
with two sites in `A` carries a term, or (b) a clause meeting `A` carries two terms, or (c) two
different clauses meeting `A` carry terms and share a site outside `A`, satisfies
`(N - 1) P(Ω) ≤ k² (p - 1) γ + k γ² + k² (p - 1)² γ²` with `γ = lam binom(N - 1, p - 1)`. -/
theorem measure_removedSites_bad_le (hp : 2 ≤ p) (hpN : p < Fintype.card ι) :
    (Fintype.card ι - 1 : ℕ) *
      dilutedDisorder ι p ν lam
        {ω | (∃ I, (ω I).1 ≠ 0 ∧ 2 ≤ #(I.val ∩ A)) ∨ (∃ I, 2 ≤ (ω I).1 ∧ ¬ Disjoint I.val A) ∨
          ∃ I I', I ≠ I' ∧ (ω I).1 ≠ 0 ∧ (ω I').1 ≠ 0 ∧ ¬ Disjoint I.val A ∧
            ¬ Disjoint I'.val A ∧ ¬ Disjoint (I.val \ A) (I'.val \ A)} ≤
      (A.card ^ 2 * (p - 1) : ℕ) * (lam * (Fintype.card ι - 1).choose (p - 1)) +
        A.card * (lam * (Fintype.card ι - 1).choose (p - 1)) ^ 2 +
        (A.card ^ 2 * (p - 1) ^ 2 : ℕ) * (lam * (Fintype.card ι - 1).choose (p - 1)) ^ 2 := by
  set P := dilutedDisorder ι p ν lam with hP
  set C : ℕ := (Fintype.card ι - 1).choose (p - 1) with hC
  set 𝒞₁ := ({I : {I : Finset ι // I.card = p} | 2 ≤ #(I.val ∩ A)} : Finset _) with h𝒞₁
  set M := ({I : {I : Finset ι // I.card = p} | ¬ Disjoint I.val A} : Finset _) with hM
  set P₃ := ({x : {I : Finset ι // I.card = p} × {I : Finset ι // I.card = p} |
        x.1 ≠ x.2 ∧ ¬ Disjoint x.1.val A ∧ ¬ Disjoint x.2.val A ∧
          ¬ Disjoint (x.1.val \ A) (x.2.val \ A)} : Finset _) with hP₃
  have hNC : Fintype.card ι - 1 ≤ C := Nat.le_choose_of_pos_of_lt (by omega) (by omega)
  -- the three events
  have hsub : {ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) |
      (∃ I, (ω I).1 ≠ 0 ∧ 2 ≤ #(I.val ∩ A)) ∨ (∃ I, 2 ≤ (ω I).1 ∧ ¬ Disjoint I.val A) ∨
        ∃ I I', I ≠ I' ∧ (ω I).1 ≠ 0 ∧ (ω I').1 ≠ 0 ∧ ¬ Disjoint I.val A ∧
          ¬ Disjoint I'.val A ∧ ¬ Disjoint (I.val \ A) (I'.val \ A)} ⊆
      ({ω | ∃ I ∈ 𝒞₁, (ω I).1 ≠ 0} ∪ {ω | ∃ I ∈ M, 2 ≤ (ω I).1}) ∪
        ⋃ x ∈ P₃, {ω | (ω x.1).1 ≠ 0 ∧ (ω x.2).1 ≠ 0} := by
    intro ω hω
    rcases hω with ⟨I, h1, h2⟩ | ⟨I, h1, h2⟩ | ⟨I, I', h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl (Or.inl ⟨I, by simpa [h𝒞₁] using h2, h1⟩)
    · exact Or.inl (Or.inr ⟨I, by simpa [hM] using h2, h1⟩)
    · refine Or.inr (Set.mem_iUnion₂.2 ⟨(I, I'), ?_, h2, h3⟩)
      simp only [hP₃, mem_filter, mem_univ, true_and]
      exact ⟨h1, h4, h5, h6⟩
  have hP₁ : P {ω | ∃ I ∈ 𝒞₁, (ω I).1 ≠ 0} ≤ 𝒞₁.card * lam := by
    have := measure_exists_count_ne_zero_le ν (fun _ => lam) 𝒞₁
    simpa [hP, dilutedDisorder] using this
  have hP₂ : P {ω | ∃ I ∈ M, 2 ≤ (ω I).1} ≤ M.card * (lam : ℝ≥0∞) ^ 2 := by
    have := measure_exists_count_two_le_le ν (fun _ => lam) M
    simpa [hP, dilutedDisorder] using this
  have hP₃ : P (⋃ x ∈ P₃, {ω | (ω x.1).1 ≠ 0 ∧ (ω x.2).1 ≠ 0}) ≤ P₃.card * (lam * lam) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _x ∈ P₃, (lam : ℝ≥0∞) * lam := by
          refine sum_le_sum fun x hx => ?_
          have hne : x.1 ≠ x.2 := by
            simp only [hP₃, mem_filter, mem_univ, true_and] at hx; exact hx.1
          exact measure_pair_count_ne_zero_le ν (fun _ => lam) hne
      _ = P₃.card * ((lam : ℝ≥0∞) * lam) := by rw [sum_const, nsmul_eq_mul]
  have hc₁ : ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * 𝒞₁.card ≤ (A.card ^ 2 * ((p - 1) * C) : ℕ) := by
    exact_mod_cast card_mul_card_filter_two_le_card_inter_le p A
  have hc₂ : (M.card : ℝ≥0∞) ≤ (A.card * C : ℕ) := by
    exact_mod_cast card_filter_not_disjoint_le p A
  have hc₃ : ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * P₃.card ≤
      ((A.card * C) * ((p - 1) * (A.card * ((p - 1) * C))) : ℕ) := by
    exact_mod_cast card_mul_card_filter_pairs_le p A
  have hNC' : ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) ≤ C := by exact_mod_cast hNC
  calc ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * P _
      ≤ ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * (P {ω | ∃ I ∈ 𝒞₁, (ω I).1 ≠ 0} +
          P {ω | ∃ I ∈ M, 2 ≤ (ω I).1} +
          P (⋃ x ∈ P₃, {ω | (ω x.1).1 ≠ 0 ∧ (ω x.2).1 ≠ 0})) := by
        gcongr
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
          gcongr; exact measure_union_le _ _))
    _ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * (𝒞₁.card * lam + M.card * (lam : ℝ≥0∞) ^ 2 +
          P₃.card * (lam * lam)) := by gcongr
    _ = (((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * 𝒞₁.card) * lam +
          (M.card * ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * lam) * lam +
          (((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * P₃.card) * (lam * lam) := by ring
    _ ≤ ((A.card ^ 2 * ((p - 1) * C) : ℕ) : ℝ≥0∞) * lam +
          ((A.card * C : ℕ) * C * lam) * lam +
          (((A.card * C) * ((p - 1) * (A.card * ((p - 1) * C))) : ℕ) : ℝ≥0∞) * (lam * lam) := by
        gcongr
    _ = _ := by push_cast; ring

/-- **The rare event (6.78)-(6.79) for `k` removed sites, as a real inequality.** This is
`measure_removedSites_bad_le` for real numbers, with `γ = lam binom(N - 1, p - 1)`. -/
theorem toReal_measure_removedSites_bad_le (hp : 2 ≤ p) (hpN : p < Fintype.card ι) :
    ((Fintype.card ι : ℝ) - 1) *
      (dilutedDisorder ι p ν lam
        {ω | (∃ I, (ω I).1 ≠ 0 ∧ 2 ≤ #(I.val ∩ A)) ∨ (∃ I, 2 ≤ (ω I).1 ∧ ¬ Disjoint I.val A) ∨
          ∃ I I', I ≠ I' ∧ (ω I).1 ≠ 0 ∧ (ω I').1 ≠ 0 ∧ ¬ Disjoint I.val A ∧
            ¬ Disjoint I'.val A ∧ ¬ Disjoint (I.val \ A) (I'.val \ A)}).toReal ≤
      (A.card : ℝ) ^ 2 * (p - 1) * ((lam : ℝ) * (Fintype.card ι - 1).choose (p - 1)) +
        A.card * ((lam : ℝ) * (Fintype.card ι - 1).choose (p - 1)) ^ 2 +
        (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
          ((lam : ℝ) * (Fintype.card ι - 1).choose (p - 1)) ^ 2 := by
  have h := ENNReal.toReal_mono (by finiteness) (measure_removedSites_bad_le ν p A lam hp hpN)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.coe_toReal,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ p by omega),
    Nat.cast_sub (show 1 ≤ Fintype.card ι by omega), Nat.cast_one] using h

end Probability

end SpinGlasses
