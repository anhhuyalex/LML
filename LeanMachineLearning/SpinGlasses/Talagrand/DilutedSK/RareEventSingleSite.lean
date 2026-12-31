/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.RareEventTotalCount
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventRemovedSites
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization

/-!
# The total count on the rare event for one removed site

For one removed site `a` the rare event `Ω` of (6.78) says that a clause containing `a` carries two
terms or that two clauses containing `a` carry terms and share another site. An additional term on
a clause `I` creates `Ω` only if a clause that shares a site other than `a` with `I` carries a term.
By size bias the total number `R` of terms on the clauses containing `a` therefore satisfies
`E[R 1_Ω] ≤ C / (N - 1)`.

## Main declaration

* `SpinGlasses.integral_indicator_removedSitesBad_singleton_le`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.78)-(6.79).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

variable {T ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ} {a : ι}

/-- The clauses of `q + 1` sites that contain `a`. -/
local notation "𝓒[" q ", " a "]" =>
  {I : {I : Finset _ // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset _)}

omit [Fintype ι] in
/-- The rare event for one removed site in terms of the counts. -/
theorem mem_removedSitesBad_singleton_iff (d : ℕ × (ℕ → T)) (n : 𝓒[q, a] → ℕ) :
    glueDisorder (q + 1) {a} (fun _ => d) (fun I : 𝓒[q, a] => (n I, d.2)) ∈
        removedSitesBad (q + 1) {a} ↔
      (∃ I, 2 ≤ n I) ∨ ∃ I J, I ≠ J ∧ n I ≠ 0 ∧ n J ≠ 0 ∧
        ¬ Disjoint (I.val.val \ {a}) (J.val.val \ {a}) := by
  have hn (I : 𝓒[q, a]) :
      (glueDisorder (q + 1) {a} (fun _ => d) (fun I => (n I, d.2)) I.val).1 = n I := by
    rw [glueDisorder_of_not_disjoint _ _ _ _ I.val I.property]
  constructor
  · rintro (⟨I, _, hI⟩ | ⟨I, hI, hIa⟩ | ⟨I, J, hIJ, hI, hJ, hIa, hJa, hshare⟩)
    · have hc := card_le_card (inter_subset_right (s₁ := I.val) (s₂ := ({a} : Finset ι)))
      rw [card_singleton] at hc
      omega
    · exact Or.inl ⟨⟨I, hIa⟩, by rwa [← hn ⟨I, hIa⟩]⟩
    · exact Or.inr ⟨⟨I, hIa⟩, ⟨J, hJa⟩, fun e => hIJ (congrArg Subtype.val e),
        by rwa [← hn ⟨I, hIa⟩], by rwa [← hn ⟨J, hJa⟩], hshare⟩
  · rintro (⟨I, hI⟩ | ⟨I, J, hIJ, hI, hJ, hshare⟩)
    · exact Or.inr (Or.inl ⟨I.val, (hn I).symm ▸ hI, I.property⟩)
    · exact Or.inr (Or.inr ⟨I.val, J.val, fun e => hIJ (Subtype.ext e),
        (hn I).symm ▸ hI, (hn J).symm ▸ hJ, I.property, J.property, hshare⟩)

omit [Fintype ι] in
/-- An additional term on the clause `I` creates the rare event only if a clause that shares a site
other than `a` with `I` carries a term. -/
theorem mem_removedSitesBad_singleton_of_add_single (hq : 1 ≤ q) (d : ℕ × (ℕ → T)) (I : 𝓒[q, a])
    (n : 𝓒[q, a] → ℕ) (hshift : glueDisorder (q + 1) {a} (fun _ => d)
      (fun J : 𝓒[q, a] => ((n + Pi.single I 1 : 𝓒[q, a] → ℕ) J, d.2)) ∈
        removedSitesBad (q + 1) {a}) :
    glueDisorder (q + 1) {a} (fun _ => d) (fun J : 𝓒[q, a] => (n J, d.2)) ∈
        removedSitesBad (q + 1) {a} ∨
      ∃ J, ¬ Disjoint (I.val.val \ {a}) (J.val.val \ {a}) ∧ n J ≠ 0 := by
  have hself : ¬ Disjoint (I.val.val \ {a}) (I.val.val \ {a}) := by
    rw [disjoint_self]
    intro hempty
    have hc := card_le_card (sdiff_eq_empty_iff_subset.1 hempty)
    rw [I.val.property, card_singleton] at hc
    omega
  rw [mem_removedSitesBad_singleton_iff] at hshift ⊢
  rcases hshift with ⟨J, hJ⟩ | ⟨J, K, hJK, hJ, hK, hshare⟩
  · by_cases hJI : J = I
    · subst J
      simp only [Pi.add_apply, Pi.single_eq_same] at hJ
      exact Or.inr ⟨I, hself, by omega⟩
    · exact Or.inl (Or.inl ⟨J, by simpa [Pi.single_eq_of_ne hJI] using hJ⟩)
  · by_cases hJI : J = I
    · subst J
      exact Or.inr ⟨K, hshare, by simpa [Pi.single_eq_of_ne hJK.symm] using hK⟩
    · by_cases hKI : K = I
      · subst K
        exact Or.inr ⟨J, fun h => hshare h.symm, by simpa [Pi.single_eq_of_ne hJI] using hJ⟩
      · exact Or.inl (Or.inr ⟨J, K, hJK, by simpa [Pi.single_eq_of_ne hJI] using hJ,
          by simpa [Pi.single_eq_of_ne hKI] using hK, hshare⟩)

/-- The clauses that share a site other than `a` with the clause `I` have total rate at most
`q² γ / (N - 1)`. -/
theorem sum_rate_share_singleton_le (hN : 2 ≤ Fintype.card ι) {lam γ : ℝ≥0}
    (hlam : (lam : ℝ) * ((Fintype.card ι - 1).choose q) = γ) (I : 𝓒[q, a]) :
    ∑ J : 𝓒[q, a] with ¬ Disjoint (I.val.val \ {a}) (J.val.val \ {a}),
      (lam : ℝ) ≤ q ^ 2 * γ / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have hc : #{J : 𝓒[q, a] | ¬ Disjoint (I.val.val \ {a}) (J.val.val \ {a})} ≤
      #{J : {I : Finset ι // I.card = q + 1} | ¬ Disjoint J.val ({a} : Finset ι) ∧
        ¬ Disjoint (I.val.val \ {a}) (J.val \ {a})} :=
    card_le_card_of_injOn Subtype.val (fun J hJ => mem_coe.2 (mem_filter.2
      ⟨mem_univ _, J.property, (mem_filter.1 hJ).2⟩)) Subtype.val_injective.injOn
  have hcomb := (Nat.mul_le_mul_left (Fintype.card ι - 1) hc).trans
    (card_mul_card_filter_share_le (q + 1) ({a} : Finset ι) I.property)
  rw [card_singleton, Nat.add_sub_cancel, one_mul] at hcomb
  rw [sum_const, nsmul_eq_mul, le_div_iff₀ (Nat.cast_pos.2 (by omega)), ← hlam]
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hcomb) (NNReal.coe_nonneg lam)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h
  calc _ = (lam : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) *
        #{J : 𝓒[q, a] | ¬ Disjoint (I.val.val \ {a}) (J.val.val \ {a})}) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- **The total count on the rare event for one removed site.** For independent counts `Po(lam)` of
the clauses containing `a`, with `γ = lam C(N - 1, q)`, the total count `R` satisfies
`E[R 1_Ω] ≤ γ (q γ + γ² + q² γ² + q² γ) / (N - 1)`. -/
theorem integral_indicator_removedSitesBad_singleton_le [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] (hq : 1 ≤ q) (hN : q + 2 ≤ Fintype.card ι) (d : ℕ × (ℕ → T))
    {lam γ : ℝ≥0} (hlam : (lam : ℝ) * ((Fintype.card ι - 1).choose q) = γ)
    (hΛ : ∑ _C : 𝓒[q, a], lam = γ) :
    ∫ n, {n : 𝓒[q, a] → ℕ | glueDisorder (q + 1) {a} (fun _ => d) (fun I => (n I, d.2)) ∈
          removedSitesBad (q + 1) {a}}.indicator (fun n => ((∑ I, n I : ℕ) : ℝ)) n
        ∂Measure.pi (fun _ : 𝓒[q, a] => poissonMeasure lam) ≤
      γ * (q * γ + γ ^ 2 + q ^ 2 * γ ^ 2 + q ^ 2 * γ) / (Fintype.card ι - 1 : ℕ) := by
  have hPB : (Measure.pi fun _ : 𝓒[q, a] => poissonMeasure lam).real
      {n | glueDisorder (q + 1) {a} (fun _ => d) (fun I => (n I, d.2)) ∈
        removedSitesBad (q + 1) {a}} ≤
      (q * γ + γ ^ 2 + q ^ 2 * γ ^ 2) / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀' (Nat.cast_pos.2 (by omega)), Measure.real,
      ← measure_removedSitesBad_eq_counts q ({a} : Finset ι) d lam ν, Nat.cast_pred (by omega)]
    have h := toReal_measure_removedSites_bad_le ν (q + 1) ({a} : Finset ι) lam (by omega)
      (by omega)
    simp only [card_singleton, Nat.add_sub_cancel, hlam, Nat.cast_succ, add_sub_cancel_right,
      Nat.cast_zero, zero_add, one_pow, one_mul] at h
    exact h
  have h := (integral_indicator_total_count_le_of_add_single (fun _ : 𝓒[q, a] => lam) _
    (fun I => {J | ¬ Disjoint (I.val.val \ {a}) (J.val.val \ {a})}) fun I n hn => by
      simpa only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] using
        mem_removedSitesBad_singleton_of_add_single hq d I n hn).trans
    (sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
      (add_le_add hPB (sum_rate_share_singleton_le (by omega) hlam I)) lam.val_nonneg)
  have hsum : ∑ _C : 𝓒[q, a], (lam : ℝ) = γ := by exact_mod_cast hΛ
  rw [← sum_mul, hsum, ← add_div, mul_div_assoc'] at h
  exact h

end SpinGlasses
