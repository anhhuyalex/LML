/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesIndependentMeans

/-!
# The magnetizations `w_ℓ` of the removed sites as a function of the cavity means

For the clause data `ω₁` of the clauses meeting the removed set `A` and means `x ∈ ℝ^{ι∖A}`,
`removedSitesField` is Talagrand's `w_ℓ` of (6.82): the ratio (6.77) under the product measure with
the means `x` (clamped to `[-1, 1]`, which changes nothing for means in `[-1, 1]` and makes the
function defined, and 1-Lipschitz coordinatewise, for all real `x`).

## Main declarations

* `SpinGlasses.removedSitesField`: `w_ℓ`.
* `SpinGlasses.exists_label_of_not_mem_removedSitesBad`: off `Ω` every term reads one removed site.
* `SpinGlasses.sum_abs_removedSitesField_sub_le`: off `Ω`,
  `∑_ℓ |w_ℓ(x) - w_ℓ(y)| ≤ ∑_j 2 S_j e^{2 S_j} ∑_{i ∈ I_j ∖ A} |x_i - y_i|` (the estimate before
  (6.91)).
* `SpinGlasses.measurable_removedSitesField`: measurability in the clause data and the means.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.5 and the proof of
  Proposition 6.4.4, (6.82)–(6.91).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

/-- Clamping to `[-1, 1]` does not increase distances. -/
theorem abs_max_neg_one_min_one_sub_le (a b : ℝ) :
    |max (-1) (min 1 a) - max (-1) (min 1 b)| ≤ |a - b| := by
  rw [max_comm (-1) (min 1 a), max_comm (-1) (min 1 b)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := abs_min_sub_min_le_max 1 a 1 b
  simpa using this

/-- The clamp to `[-1, 1]` is bounded by one. -/
theorem abs_max_neg_one_min_one_le (a : ℝ) : |max (-1) (min 1 a)| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The magnetization `w_ℓ` of the removed site `ℓ ∈ A` under independent means `x` (6.82).** The
cavity ratio of the clauses meeting `A`, with counts and parameters `ω₁` (the other clauses are
filled with the default `d` and do not enter), under the product measure of the spin laws with
means `x i` clamped to `[-1, 1]`. -/
noncomputable def removedSitesField (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι)
    (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T))
    (x : {j // j ∉ A} → ℝ) (ℓ : {j // ¬ j ∉ A}) : ℝ :=
  cavityRatio p θ A (not_not.1 ℓ.2) (fun I => (glueDisorder p A (fun _ => d) ω₁ I).1)
    (fun I => (glueDisorder p A (fun _ => d) ω₁ I).2)
    (Measure.pi fun k => spinLaw[max (-1) (min 1 (x k))])

omit [Fintype ι] in
/-- Off the rare event `Ω`, every term (a pair `(I, a)` with `a < r_I`) of a clause meeting `A`
reads exactly one removed site: all the sites of `A` in its clause are one site. -/
theorem exists_label_of_not_mem_removedSitesBad (p : ℕ) (A : Finset ι)
    {ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)} (hω : ω ∉ removedSitesBad p A) :
    ∃ lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (ω I.1).1) →
      {j // ¬ j ∉ A}, ∀ j a, j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A →
        j.1.1.1.orderEmbOfFin j.1.1.2 a = lab j := by
  have hcount : ∀ I : {I : Finset ι // I.card = p}, (ω I).1 ≠ 0 → ¬ 2 ≤ #(I.1 ∩ A) := by
    intro I hI h2
    exact hω (Or.inl ⟨I, hI, h2⟩)
  have hex : ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (ω I.1).1),
      ∃ l : {j // ¬ j ∉ A}, ∀ a, j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A →
        j.1.1.1.orderEmbOfFin j.1.1.2 a = l := by
    intro j
    have hne : (ω j.1.1).1 ≠ 0 := by have := j.2.2; omega
    have h1 := hcount j.1.1 hne
    have hpos : 0 < #(j.1.1.1 ∩ A) := Finset.card_pos.2 (by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact j.1.2 (Finset.disjoint_iff_inter_eq_empty.2 h))
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (by omega : #(j.1.1.1 ∩ A) = 1)
    have hsA : s ∈ A := (Finset.mem_inter.1 (hs ▸ Finset.mem_singleton_self s)).2
    refine ⟨⟨s, not_not.2 hsA⟩, fun a ha => ?_⟩
    have : j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ j.1.1.1 ∩ A :=
      Finset.mem_inter.2 ⟨Finset.orderEmbOfFin_mem _ _ a, ha⟩
    rw [hs, Finset.mem_singleton] at this
    exact this
  choose lab hlab using hex
  exact ⟨lab, hlab⟩

/-- `|w_ℓ| ≤ 1`. -/
theorem abs_removedSitesField_le_one (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι)
    (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T))
    (x : {j // j ∉ A} → ℝ) (ℓ : {j // ¬ j ∉ A}) : |removedSitesField p θ A d ω₁ x ℓ| ≤ 1 := by
  have := fun k => isProbabilityMeasure_spinLaw (abs_max_neg_one_min_one_le (x k))
  exact abs_cavityRatio_le_one p θ A (not_not.1 ℓ.2) _ _ _

/-- **The estimate before (6.91).** Off the rare event, `∑_ℓ |w_ℓ(x) - w_ℓ(y)|` is at most
`∑_j 2 S_j e^{2 S_j} ∑_{i ∈ I_j ∖ A} |x_i - y_i|` over the terms `j = (I, a)`, `a < r_I`. -/
theorem sum_abs_removedSitesField_sub_le (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T))
    (hω : glueDisorder p A (fun _ => d) ω₁ ∉ removedSitesBad p A)
    (x y : {j // j ∉ A} → ℝ) :
    ∑ ℓ, |removedSitesField p θ A d ω₁ x ℓ - removedSitesField p θ A d ω₁ y ℓ| ≤
      ∑ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, ∑ a ∈ range (ω₁ I).1,
        2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a)) *
          ∑ i ∈ I.1.1.subtype (· ∉ A), |x i - y i| := by
  set ωx := glueDisorder p A (fun _ => d) ω₁ with hωx
  have hωx' : ∀ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, ωx I.1 = ω₁ I :=
    fun I => glueDisorder_of_not_disjoint p A _ ω₁ I.1 I.2
  obtain ⟨hdisj, -⟩ := removedSitesBad_blocks p A hω
  obtain ⟨lab, hlab⟩ := exists_label_of_not_mem_removedSitesBad p A hω
  have hx' : ∀ i, |max (-1) (min 1 (x i))| ≤ 1 := fun i => abs_max_neg_one_min_one_le _
  have hy' : ∀ i, |max (-1) (min 1 (y i))| ≤ 1 := fun i => abs_max_neg_one_min_one_le _
  have key := sum_abs_cavityRatio_pi_spinLaw_sub_le p θ hθ A (fun I => (ωx I).1)
    (fun I => (ωx I).2) lab hlab hdisj (x := fun i => max (-1) (min 1 (x i)))
    (y := fun i => max (-1) (min 1 (y i))) hx' hy'
  simp only [removedSitesField]
  refine key.trans ?_
  have hS0 : ∀ I a, 0 ≤ Sθ ((ωx I).2 a) := fun I a => (abs_nonneg _).trans (hθ _ fun _ => 1)
  refine (Finset.sum_le_sum (g := fun j : (Σ I :
      {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (ωx I.1).1) =>
      2 * Sθ ((ωx j.1.1).2 j.2) * exp (2 * Sθ ((ωx j.1.1).2 j.2)) *
        ∑ i ∈ j.1.1.1.subtype (· ∉ A), |x i - y i|) fun j _ => ?_).trans_eq ?_
  · have hc : 0 ≤ 2 * Sθ ((ωx j.1.1).2 j.2) * exp (2 * Sθ ((ωx j.1.1).2 j.2)) :=
      mul_nonneg (mul_nonneg zero_le_two (hS0 j.1.1 j.2)) (exp_pos _).le
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc
    exact abs_max_neg_one_min_one_sub_le (x i) (y i)
  · refine (Finset.sum_sigma_fin_eq_sum_range (M := {I : {I : Finset ι // I.card = p} //
      ¬ Disjoint I.1 A}) (fun I => (ωx I.1).1) (fun I a =>
      2 * Sθ ((ωx I.1).2 a) * exp (2 * Sθ ((ωx I.1).2 a)) *
        ∑ i ∈ I.1.1.subtype (· ∉ A), |x i - y i|)).trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hωx' I]

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

/-- `w_ℓ` is measurable in the clause data and the means. -/
theorem measurable_removedSitesField (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) (A : Finset ι) (d : ℕ × (ℕ → T))
    {ω₁ : Ω → {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T)}
    (hω₁ : ∀ I, Measurable fun z => ω₁ z I) {X : Ω → {j // j ∉ A} → ℝ}
    (hX : ∀ i, Measurable fun z => X z i) (ℓ : {j // ¬ j ∉ A}) :
    Measurable fun z => removedSitesField p θ A d (ω₁ z) (X z) ℓ := by
  have hg : ∀ I : {I : Finset ι // I.card = p},
      Measurable fun z => glueDisorder p A (fun _ => d) (ω₁ z) I := by
    intro I
    by_cases h : Disjoint I.1 A
    · simp [glueDisorder, h]
    · simp only [glueDisorder, h, ↓reduceDIte]
      exact hω₁ _
  have hμ : ∀ z, IsProbabilityMeasure (Measure.pi fun k : {j // j ∉ A} =>
      spinLaw[max (-1) (min 1 (X z k))]) := fun z => by
    have := fun k => isProbabilityMeasure_spinLaw (abs_max_neg_one_min_one_le (X z k))
    infer_instance
  refine measurable_cavityRatio p hθ A (not_not.1 ℓ.2)
    (R := fun z I => (glueDisorder p A (fun _ => d) (ω₁ z) I).1)
    (fun I => measurable_fst.comp (hg I))
    (Tt := fun z I => (glueDisorder p A (fun _ => d) (ω₁ z) I).2)
    (fun I k => (measurable_pi_apply k).comp (measurable_snd.comp (hg I)))
    (fun z => Measure.pi fun k : {j // j ∉ A} => spinLaw[max (-1) (min 1 (X z k))]) ?_
  intro ρ
  have hfac : ∀ (z : Ω) (k : {j // j ∉ A}),
      IsProbabilityMeasure spinLaw[max (-1) (min 1 (X z k))] := fun z k =>
    isProbabilityMeasure_spinLaw (abs_max_neg_one_min_one_le (X z k))
  simp only [Measure.pi_singleton, spinLaw_singleton]
  refine Finset.measurable_prod _ fun k _ => ENNReal.measurable_ofReal.comp ?_
  exact (measurable_const.add ((measurable_const.max (measurable_const.min (hX k))).mul
    measurable_const)).div_const 2

end Measurability

end SpinGlasses
