/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure
import LeanMachineLearning.ForMathlib.Data.Fin.SuccAbovePerm
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSubtypeProd

/-!
# The magnetizations `w_ℓ` of the removed sites as a function of the cavity means

For the clause data `ω₁` of the clauses meeting the removed set `A` and means `x ∈ ℝ^{ι∖A}`,
`removedSitesField` is Talagrand's `w_ℓ` of (6.82): the ratio (6.77) under the product measure with
the means `x` (clamped to `[-1, 1]`, which changes nothing for means in `[-1, 1]` and makes the
function defined, and 1-Lipschitz coordinatewise, for all real `x`).

Off the rare event `Ω`, the variable of a removed site `ℓ` depends only on the terms at `ℓ`. Every
term (a clause `I` meeting `A`, with an index below its count) has exactly one removed site `ℓ` in
its clause, at some slot `u` of the sorted clause, and its block is the other `q` slots. Moving `ℓ`
to the last slot of `ℰ`, as in (6.49), is a permutation `σ_j` of the slots of the parameter of the
term, which is absorbed by a law of the marks that is invariant under it. The cavity means of the
blocks are the coordinates `x ∘ β` of an injection `β` (the blocks are disjoint).

## Main declarations

* `SpinGlasses.removedSitesField`: `w_ℓ`.
* `SpinGlasses.exists_label_of_not_mem_removedSitesBad`: off `Ω` every term reads one removed site.
* `SpinGlasses.measurable_removedSitesField`: measurability in the clause data and the means.
* `SpinGlasses.exists_term_blocks_glue`, `SpinGlasses.exists_term_blocks`: the block coordinates `β`
  and slot permutations `σ_j` (any spin space, and Ising spins).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.4, Lemma 6.4.5
  and the proof of Proposition 6.4.6, (6.49), (6.82)-(6.85).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

section Field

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

end Field

section TermBlocks

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- **A term reads exactly the removed site in its clause.** If the removed site `lab j` of the term
`j` is the unique site of `A` in its clause (`hlab`), then `lab j = ℓ` exactly when `ℓ` belongs to
the clause of `j`. -/
theorem label_eq_iff_mem_clause (q : ℕ) (A : Finset ι) (r : {I : Finset ι // I.card = q + 1} → ℕ)
    (lab : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.val.val.orderEmbOfFin j.1.val.property a ∈ A →
        j.1.val.val.orderEmbOfFin j.1.val.property a = lab j)
    (j : Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val))
    (ℓ : {j // ¬ j ∉ A}) : lab j = ℓ ↔ ℓ.val ∈ j.1.val.val := by
  obtain ⟨a, haI, haA⟩ := Finset.not_disjoint_iff.1 j.1.property
  obtain ⟨u, hu⟩ : a ∈ Set.range (j.1.val.val.orderEmbOfFin j.1.val.property) := by
    rw [Finset.range_orderEmbOfFin]; exact haI
  have hl : (lab j).val = a := (hlab j u (hu ▸ haA)).symm.trans hu
  constructor
  · rintro rfl
    rw [hl]; exact haI
  · intro hℓI
    have hℓA : ℓ.val ∈ A := not_not.1 ℓ.property
    obtain ⟨u', hu'⟩ : ℓ.val ∈ Set.range (j.1.val.val.orderEmbOfFin j.1.val.property) := by
      rw [Finset.range_orderEmbOfFin]; exact hℓI
    exact Subtype.ext ((hlab j u' (hu' ▸ hℓA)).symm.trans hu')

omit [Fintype ι] in
/-- **The blocks of the terms, for any spin space.** If every term `j` of the clauses meeting `A`
reads exactly one removed site `lab j` and the blocks `I_j ∖ A` are pairwise disjoint, there are
an injection `β` reading the coordinate `k < q` of the block of the term `j` as the site
`β (j, k)` outside `A`, and slot permutations `σ j`, such that the glued configuration `(ρ, y)` of
the clause of `j`, with the removed site set to `y`, is the tuple
`(ρ (β (j, 0)), …, ρ (β (j, q - 1)), y)` read through
`σ j`. -/
theorem exists_term_blocks_glue {α : Type*} (q : ℕ) (A : Finset ι)
    (r : {I : Finset ι // I.card = q + 1} → ℕ)
    (lab : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.val.val.orderEmbOfFin j.1.val.property a ∈ A →
        j.1.val.val.orderEmbOfFin j.1.val.property a = lab j)
    (hdisj : Pairwise (Function.onFun Disjoint fun j : (Σ I :
      {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) =>
        j.1.val.val.subtype (· ∉ A))) :
    ∃ (β : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) ×
        Fin q → {j // j ∉ A}) (σ : (Σ I : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A}, Fin (r I.val)) → Equiv.Perm (Fin (q + 1))),
      Function.Injective β ∧ ∀ j (ρ : {j // j ∉ A} → α) (y : α),
        (Equiv.piEquivPiSubtypeProd (· ∉ A) (fun _ : ι => α)).symm (ρ, fun _ => y) ∘
            j.1.val.val.orderEmbOfFin j.1.val.property =
          Fin.snoc (α := fun _ => α) (fun k => ρ (β (j, k))) y ∘ σ j := by
  -- the gluing lemmas of `PiSubtypeProd` are stated for the measurable equivalence
  let _ : MeasurableSpace α := ⊤
  have hu : ∀ j : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
      Fin (r I.val)), ∃ u, j.1.val.val.orderEmbOfFin j.1.val.property u = (lab j).val := by
    intro j
    obtain ⟨a, haI, haA⟩ := Finset.not_disjoint_iff.1 j.1.property
    obtain ⟨u, hu⟩ : a ∈ Set.range (j.1.val.val.orderEmbOfFin j.1.val.property) := by
      rw [Finset.range_orderEmbOfFin]; exact haI
    exact ⟨u, (hlab j u (hu ▸ haA)).symm ▸ rfl⟩
  choose u hu using hu
  have hmem : ∀ (j : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
      Fin (r I.val))) (k : Fin q),
        j.1.val.val.orderEmbOfFin j.1.val.property ((u j).succAbove k) ∉ A := by
    intro j k h
    have := hlab j _ h
    rw [← hu j] at this
    exact Fin.succAbove_ne (u j) k ((j.1.val.val.orderEmbOfFin j.1.val.property).injective this)
  choose σ hσ₁ hσ₂ using fun j => Fin.exists_perm_succAbove_eq_castSucc (u j)
  refine ⟨fun jk => ⟨jk.1.1.val.val.orderEmbOfFin jk.1.1.val.property ((u jk.1).succAbove jk.2),
    hmem jk.1 jk.2⟩, σ, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ h
    have h1 : j.1.val.val.orderEmbOfFin j.1.val.property ((u j).succAbove k) =
        j'.1.val.val.orderEmbOfFin j'.1.val.property ((u j').succAbove k') := congrArg Subtype.val h
    by_cases hj : j = j'
    · subst hj
      exact Prod.ext rfl (Fin.succAbove_right_injective (EmbeddingLike.injective _ h1))
    · exfalso
      have hin₁ : (⟨_, hmem j k⟩ : {j // j ∉ A}) ∈ j.1.val.val.subtype (· ∉ A) :=
        Finset.mem_subtype.2 (Finset.orderEmbOfFin_mem _ _ _)
      have hin₂ : (⟨_, hmem j k⟩ : {j // j ∉ A}) ∈ j'.1.val.val.subtype (· ∉ A) := by
        rw [Finset.mem_subtype]
        simpa only [h1] using Finset.orderEmbOfFin_mem _ _ ((u j').succAbove k')
      exact Finset.disjoint_left.1 (hdisj hj) hin₁ hin₂
  · intro j ρ y
    have h1 : (fun k => ((Equiv.piEquivPiSubtypeProd (· ∉ A) (fun _ : ι => α)).symm
        (ρ, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property) ((u j).succAbove k)) =
          fun k => ρ ⟨j.1.val.val.orderEmbOfFin j.1.val.property ((u j).succAbove k),
            hmem j k⟩ := by
      funext k
      exact piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => α) (· ∉ A) ρ (fun _ => y)
        ⟨_, hmem j k⟩
    have h2 : (Equiv.piEquivPiSubtypeProd (· ∉ A) (fun _ : ι => α)).symm
        (ρ, fun _ => y) (j.1.val.val.orderEmbOfFin j.1.val.property (u j)) = y := by
      have hA : j.1.val.val.orderEmbOfFin j.1.val.property (u j) ∈ A := by
        rw [hu j]; exact not_not.1 (lab j).property
      exact piEquivPiSubtypeProd_symm_apply_of_mem A ρ (fun _ => y) hA
    refine (Fin.eq_snoc_comp_perm (u j) (σ j) (hσ₁ j) (hσ₂ j) _).trans ?_
    rw [h1]
    simp only [Function.comp_apply] at h2 ⊢
    rw [h2]

omit [Fintype ι] in
/-- **The blocks of the terms, for Ising spins** (`exists_term_blocks_glue` for `ℤˣ`). -/
theorem exists_term_blocks (q : ℕ) (A : Finset ι) (r : {I : Finset ι // I.card = q + 1} → ℕ)
    (lab : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.val.val.orderEmbOfFin j.1.val.property a ∈ A →
        j.1.val.val.orderEmbOfFin j.1.val.property a = lab j)
    (hdisj : Pairwise (Function.onFun Disjoint fun j : (Σ I :
      {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) =>
        j.1.val.val.subtype (· ∉ A))) :
    ∃ (β : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) ×
        Fin q → {j // j ∉ A}) (σ : (Σ I : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A}, Fin (r I.val)) → Equiv.Perm (Fin (q + 1))),
      Function.Injective β ∧ ∀ j (ρ : {j // j ∉ A} → ℤˣ) (y : ℤˣ),
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, fun _ => y) ∘
            j.1.val.val.orderEmbOfFin j.1.val.property =
          Fin.snoc (α := fun _ => ℤˣ) (fun k => ρ (β (j, k))) y ∘ σ j :=
  exists_term_blocks_glue q A r lab hlab hdisj

end TermBlocks

end SpinGlasses
