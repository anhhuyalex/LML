/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Moments.Bernstein.Basic

/-!
# Bernstein's inequality for symmetric variables, with truncation

Let `X i` be independent real variables, each with a symmetric law. No moment is assumed. Cut the
variables at a level `B`: the truncated variables are again symmetric, hence centered, and
Bernstein's inequality applies to them. Therefore
`P (ε ≤ ∑ X i) ≤ ∑ P (B < |X i|) + exp (-ε² / (2 (V + B ε / 3)))`, where `V` is the sum of the
second moments of the truncated variables. This is an inequality of Fuk–Nagaev type.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_symmetric`: the inequality.

## References

* D. Kh. Fuk and S. V. Nagaev, *Probability inequalities for sums of independent random variables*,
  Theory Probab. Appl. 16 (1971), 643–660.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A symmetric variable that is cut to zero outside `[-B, B]` has mean zero. -/
theorem integral_indicator_abs_le_eq_zero_of_identDistrib_neg {X : Ω → ℝ}
    (hX : IdentDistrib X (fun ω => -X ω) P P) (B : ℝ) :
    ∫ ω, {x : ℝ | |x| ≤ B}.indicator id (X ω) ∂P = 0 := by
  have hm : Measurable ({x : ℝ | |x| ≤ B}.indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator (measurableSet_le (by fun_prop) measurable_const)
  have h := (hX.comp hm).integral_eq
  have hneg (ω : Ω) : {x : ℝ | |x| ≤ B}.indicator id (-X ω) =
      -{x : ℝ | |x| ≤ B}.indicator id (X ω) := by
    simp only [indicator, mem_ofPred_eq, abs_neg, id_eq]
    split_ifs <;> simp
  simp only [Function.comp_def, hneg, integral_neg] at h
  linarith

/-- **Bernstein's inequality for independent symmetric variables, with truncation at the level
`B`.** The variables need not have any moment. -/
theorem iIndepFun.measureReal_sum_ge_le_of_symmetric {ι : Type*} {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, IdentDistrib (X i) (fun ω => -X i ω) P P) {B ε : ℝ} (hB : 0 ≤ B)
    (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ ∑ i ∈ s, P.real {ω | B < |X i ω|} +
      Real.exp (-ε ^ 2 /
        (2 * (∑ i ∈ s, ∫ ω, {x : ℝ | |x| ≤ B}.indicator (· ^ 2) (X i ω) ∂P + B * ε / 3))) := by
  have := hind.isProbabilityMeasure
  set g : ℝ → ℝ := {x : ℝ | |x| ≤ B}.indicator id with hg
  have hgm : Measurable g :=
    measurable_id.indicator (measurableSet_le (by fun_prop) measurable_const)
  have hgB (x : ℝ) : |g x| ≤ B := by
    simp only [hg, indicator, mem_ofPred_eq, id_eq]
    split_ifs with h
    · exact h
    · simpa using hB
  have hg2 (x : ℝ) : g x ^ 2 = {x : ℝ | |x| ≤ B}.indicator (· ^ 2) x := by
    simp only [hg, indicator, id_eq]
    split_ifs <;> simp
  have hb := (hind.comp (fun _ => g) fun _ => hgm).measureReal_sum_ge_le_of_ae_le (s := s) (b := B)
    (fun i hi => .of_bound (hgm.comp_aemeasurable (hX i hi).aemeasurable_fst).aestronglyMeasurable
      B (ae_of_all _ fun ω => hgB (X i ω)))
    (fun i hi => integral_indicator_abs_le_eq_zero_of_identDistrib_neg (hX i hi) B)
    (fun i _ => ae_of_all _ fun ω => (le_abs_self _).trans (hgB (X i ω))) hε
  simp only [Function.comp_apply, hg2] at hb
  have hsub : {ω | ε ≤ ∑ i ∈ s, X i ω} ⊆
      (⋃ i ∈ s, {ω | B < |X i ω|}) ∪ {ω | ε ≤ ∑ i ∈ s, g (X i ω)} := by
    intro ω hω
    by_cases h : ∃ i ∈ s, B < |X i ω|
    · exact Or.inl (by simpa using h)
    · push Not at h
      refine Or.inr (hω.trans_eq (Finset.sum_congr rfl fun i hi => ?_))
      exact (indicator_of_mem (s := {x : ℝ | |x| ≤ B}) (h i hi) id).symm
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_biUnion_finset_le _ _) hb))

end ProbabilityTheory
