/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.Basic

/-!
# Padding a finite independent family by a constant

An independent family indexed by `Fin K` stays independent when it is extended to all of `ℕ` by a
constant value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}

/-- Independent variables indexed by `Fin K`, extended by a constant to all of `ℕ`, stay
independent. -/
theorem iIndepFun_dite_const [IsProbabilityMeasure P] {K : ℕ} {X : Fin K → Ω → E}
    (hX : iIndepFun X P) (c : E) :
    iIndepFun (fun (n : ℕ) ω => if h : n < K then X ⟨n, h⟩ ω else c) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hc : ∀ n ∈ S, K ≤ n → c ∈ sets n
  · set S₁ : Finset (Fin K) := Finset.univ.filter fun i => (i : ℕ) ∈ S with hS₁
    have hS : S.filter (· < K) = S₁.map Fin.valEmbedding := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_map, Fin.valEmbedding_apply, hS₁,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨n, h2⟩, h1, rfl⟩
      · rintro ⟨i, h1, rfl⟩; exact ⟨h1, i.2⟩
    have hset : (⋂ n ∈ S, (fun (n : ℕ) ω => if h : n < K then X ⟨n, h⟩ ω else c) n ⁻¹' sets n) =
        ⋂ i ∈ S₁, X i ⁻¹' sets i := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, hS₁, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h i hi
        have := h i hi
        simpa [i.2] using this
      · intro h n hn
        by_cases hnK : n < K
        · simpa [hnK] using h ⟨n, hnK⟩ hn
        · simpa [hnK] using hc n hn (not_lt.1 hnK)
    have hprod : ∏ n ∈ S, P ((fun (n : ℕ) ω => if h : n < K then X ⟨n, h⟩ ω else c) n ⁻¹' sets n)
        = ∏ i ∈ S₁, P (X i ⁻¹' sets i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· < K)]
      have h1 : ∏ n ∈ S.filter (¬ · < K),
          P ((fun (n : ℕ) ω => if h : n < K then X ⟨n, h⟩ ω else c) n ⁻¹' sets n) = 1 := by
        refine Finset.prod_eq_one fun n hn => ?_
        simp only [Finset.mem_filter] at hn
        have : (fun ω => if h : n < K then X ⟨n, h⟩ ω else c) ⁻¹' sets n = Set.univ := by
          ext ω; simpa [hn.2] using hc n hn.1 (not_lt.1 hn.2)
        simp [this]
      rw [h1, mul_one, hS, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      ext ω; simp [i.2]
    rw [hset, hprod]
    exact hX.measure_inter_preimage_eq_mul S₁ (sets := fun i => sets i) fun i hi =>
      hsets i (by simpa [hS₁] using hi)
  · push Not at hc
    obtain ⟨n, hn, hKn, hcn⟩ := hc
    have hemp : (fun ω => if h : n < K then X ⟨n, h⟩ ω else c) ⁻¹' sets n = ∅ := by
      ext ω; simpa [not_lt.2 hKn] using hcn
    have h0 : P ((fun (n : ℕ) ω => if h : n < K then X ⟨n, h⟩ ω else c) n ⁻¹' sets n) = 0 := by
      simp [hemp]
    rw [Finset.prod_eq_zero hn h0]
    refine measure_mono_null ?_ (measure_empty (μ := P))
    intro ω hω
    simp only [Set.mem_iInter] at hω
    have := hω n hn
    simp only [Set.mem_preimage, not_lt.2 hKn, dite_false] at this
    exact hcn this

end ProbabilityTheory
