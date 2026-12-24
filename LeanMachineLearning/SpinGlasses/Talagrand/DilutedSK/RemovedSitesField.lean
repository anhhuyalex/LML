/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure

/-!
# The magnetizations `w_ℓ` of the removed sites as a function of the cavity means

For the clause data `ω₁` of the clauses meeting the removed set `A` and means `x ∈ ℝ^{ι∖A}`,
`removedSitesField` is Talagrand's `w_ℓ` of (6.82): the ratio (6.77) under the product measure with
the means `x` (clamped to `[-1, 1]`, which changes nothing for means in `[-1, 1]` and makes the
function defined, and 1-Lipschitz coordinatewise, for all real `x`).

## Main declarations

* `SpinGlasses.removedSitesField`: `w_ℓ`.
* `SpinGlasses.exists_label_of_not_mem_removedSitesBad`: off `Ω` every term reads one removed site.
* `SpinGlasses.measurable_removedSitesField`: measurability in the clause data and the means.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.4, (6.82).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The magnetization `w_ℓ` of the removed site `ℓ ∈ A` under independent means `x` (6.82).** The
cavity ratio of the clauses meeting `A`, with counts and parameters `ω₁` (the other clauses are
filled with the default `d` and do not enter), under the product measure of the spin laws with
means `x i` clamped to `[-1, 1]`. -/
noncomputable def removedSitesField (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι)
    (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (x : {j // j ∉ A} → ℝ) (ℓ : {j // ¬ j ∉ A}) : ℝ :=
  cavityRatio p θ A (not_not.1 ℓ.property) (fun I => (glueDisorder p A (fun _ => d) ω₁ I).1)
    (fun I => (glueDisorder p A (fun _ => d) ω₁ I).2)
    (Measure.pi fun k => spinLaw[max (-1) (min 1 (x k))])

omit [Fintype ι] in
/-- Off the rare event `Ω`, every term (a pair `(I, a)` with `a < r_I`) of a clause meeting `A`
reads exactly one removed site: all the sites of `A` in its clause are one site. -/
theorem exists_label_of_not_mem_removedSitesBad (p : ℕ) (A : Finset ι)
    {ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)} (hω : ω ∉ removedSitesBad p A) :
    ∃ lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (ω I.val).1) →
      {j // ¬ j ∉ A}, ∀ j a, j.1.val.val.orderEmbOfFin j.1.val.property a ∈ A →
        j.1.val.val.orderEmbOfFin j.1.val.property a = lab j := by
  have hcount : ∀ I : {I : Finset ι // I.card = p}, (ω I).1 ≠ 0 → ¬ 2 ≤ #(I.val ∩ A) := by
    intro I hI h2
    exact hω (Or.inl ⟨I, hI, h2⟩)
  have hex : ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
      Fin (ω I.val).1),
      ∃ l : {j // ¬ j ∉ A}, ∀ a, j.1.val.val.orderEmbOfFin j.1.val.property a ∈ A →
        j.1.val.val.orderEmbOfFin j.1.val.property a = l := by
    intro j
    have hne : (ω j.1.val).1 ≠ 0 := by have := j.2.isLt; omega
    have h1 := hcount j.1.val hne
    have hpos : 0 < #(j.1.val.val ∩ A) := Finset.card_pos.2 (by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      exact j.1.property (Finset.disjoint_iff_inter_eq_empty.2 h))
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (by omega : #(j.1.val.val ∩ A) = 1)
    have hsA : s ∈ A := (Finset.mem_inter.1 (hs ▸ Finset.mem_singleton_self s)).2
    refine ⟨⟨s, not_not.2 hsA⟩, fun a ha => ?_⟩
    have : j.1.val.val.orderEmbOfFin j.1.val.property a ∈ j.1.val.val ∩ A :=
      Finset.mem_inter.2 ⟨Finset.orderEmbOfFin_mem _ _ a, ha⟩
    rw [hs, Finset.mem_singleton] at this
    exact this
  choose lab hlab using hex
  exact ⟨lab, hlab⟩

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

/-- `w_ℓ` is measurable in the clause data and the means. -/
theorem measurable_removedSitesField (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) (A : Finset ι) (d : ℕ × (ℕ → T))
    {ω₁ : Ω → {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)}
    (hω₁ : ∀ I, Measurable fun z => ω₁ z I) {X : Ω → {j // j ∉ A} → ℝ}
    (hX : ∀ i, Measurable fun z => X z i) (ℓ : {j // ¬ j ∉ A}) :
    Measurable fun z => removedSitesField p θ A d (ω₁ z) (X z) ℓ := by
  have hg : ∀ I : {I : Finset ι // I.card = p},
      Measurable fun z => glueDisorder p A (fun _ => d) (ω₁ z) I := by
    intro I
    by_cases h : Disjoint I.val A
    · simp [glueDisorder, h]
    · simp only [glueDisorder, h, ↓reduceDIte]
      exact hω₁ _
  have hμ : ∀ z, IsProbabilityMeasure (Measure.pi fun k : {j // j ∉ A} =>
      spinLaw[max (-1) (min 1 (X z k))]) := fun z => by
    have := fun k => isProbabilityMeasure_spinLaw (abs_max_neg_min_left_le zero_le_one (X z k))
    infer_instance
  refine measurable_cavityRatio p hθ A (not_not.1 ℓ.property)
    (R := fun z I => (glueDisorder p A (fun _ => d) (ω₁ z) I).1)
    (fun I => measurable_fst.comp (hg I))
    (Tt := fun z I => (glueDisorder p A (fun _ => d) (ω₁ z) I).2)
    (fun I k => (measurable_pi_apply k).comp (measurable_snd.comp (hg I)))
    (fun z => Measure.pi fun k : {j // j ∉ A} => spinLaw[max (-1) (min 1 (X z k))]) ?_
  intro ρ
  have hfac : ∀ (z : Ω) (k : {j // j ∉ A}),
      IsProbabilityMeasure spinLaw[max (-1) (min 1 (X z k))] := fun z k =>
    isProbabilityMeasure_spinLaw (abs_max_neg_min_left_le zero_le_one (X z k))
  simp only [Measure.pi_singleton, spinLaw_singleton]
  refine Finset.measurable_prod _ fun k _ => ENNReal.measurable_ofReal.comp ?_
  exact (measurable_const.add ((measurable_const.max (measurable_const.min (hX k))).mul
    measurable_const)).div_const 2

end Measurability

end SpinGlasses
