/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesField
public import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityField
public import LeanMachineLearning.ForMathlib.Data.Fin.SuccAbovePerm

/-!
# The magnetizations of the removed sites as fields of their terms

Off the rare event `Ω`, the magnetization `w_ℓ` of a removed site `ℓ` is the field (6.51) of the
terms at `ℓ`: every term (a clause `I` meeting `A`, with an index below its count) has exactly one
removed site `ℓ` in its clause, at some slot `u` of the sorted clause, and its block is the other
`q` slots. Moving `ℓ` to the last slot of `ℰ`, as in (6.49), is a permutation `σ_j` of the slots of
the parameter of the term, which is absorbed by a law of the marks that is invariant under it. The
cavity means of the blocks are the coordinates `x ∘ β` of an injection `β` (the blocks are
disjoint).

## Main declarations

* `SpinGlasses.exists_term_blocks_glue`, `SpinGlasses.exists_term_blocks`: the block coordinates `β`
  and slot permutations `σ_j` (any spin space, and Ising spins).
* `SpinGlasses.cavityRatio_pi_spinLaw_eq_termsCavityField`: `w_ℓ` is `termsCavityField` of the
  terms at `ℓ`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.5 and the proof of
  Proposition 6.4.6, (6.49), (6.83)-(6.85).
-/

@[expose] public section

open Finset MeasureTheory Real

namespace SpinGlasses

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
      have := (j.1.val.val.orderEmbOfFin j.1.val.property).injective h1
      exact Prod.ext rfl ((Fin.succAbove_right_injective this))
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

/-- **(6.85) as the field (6.51) of the terms at `ℓ`.** Under the product of the spin laws with
means `x`, the cavity ratio of the removed site `ℓ` is `termsCavityField` of the terms `j` with
`lab j = ℓ`, with the parameters `s ↦ θ_{t_j} (s ∘ σ_j)` and the cavity means `x (β (j, k))` of
the blocks (`β` and `σ` as in `exists_term_blocks`). -/
theorem cavityRatio_pi_spinLaw_eq_termsCavityField (q : ℕ) (θ : T → (Fin (q + 1) → ℤˣ) → ℝ)
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A)
    (r : {I : Finset ι // I.card = q + 1} → ℕ)
    (t : {I : Finset ι // I.card = q + 1} → ℕ → T)
    (lab : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.val.val.orderEmbOfFin j.1.val.property a ∈ A →
        j.1.val.val.orderEmbOfFin j.1.val.property a = lab j)
    (hdisj : Pairwise (Function.onFun Disjoint fun j : (Σ I :
      {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) =>
        j.1.val.val.subtype (· ∉ A)))
    (β : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) ×
        Fin q → {j // j ∉ A})
    (σ : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A}, Fin (r I.val)) →
      Equiv.Perm (Fin (q + 1))) (hβ : Function.Injective β)
    (hσ : ∀ j (ρ : {j // j ∉ A} → ℤˣ) (y : ℤˣ),
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, fun _ => y) ∘
          j.1.val.val.orderEmbOfFin j.1.val.property =
        Fin.snoc (α := fun _ => ℤˣ) (fun k => ρ (β (j, k))) y ∘ σ j)
    [DecidableEq {j // lab j = ⟨ℓ, not_not.2 hℓ⟩}] {x : {j // j ∉ A} → ℝ}
    (hx : ∀ i, |x i| ≤ 1) :
    cavityRatio (q + 1) θ A hℓ r t (Measure.pi fun i => spinLaw[x i]) =
      termsCavityField (F := {j // lab j = ⟨ℓ, not_not.2 hℓ⟩})
        (fun j s => θ (t j.val.1.val j.val.2) (s ∘ σ j.val)) fun i => x (β (i.1.val, i.2)) := by
  rw [cavityRatio_pi_spinLaw_eq (q + 1) θ hθ A hℓ r t lab hlab
    (fun j j' h => hdisj fun hjj' => h (by rw [hjj'])) hx]
  have hβF : Function.Injective fun i : {j // lab j = ⟨ℓ, not_not.2 hℓ⟩} × Fin q =>
      β (i.1.val, i.2) := fun i i' h => by
    have := hβ h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have hexp : ∀ (ρ : {j // j ∉ A} → ℤˣ) (y : ℤˣ),
      ∑ j ∈ univ.filter (lab · = ⟨ℓ, not_not.2 hℓ⟩),
        θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm
          (ρ, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property) =
      ∑ j : {j // lab j = ⟨ℓ, not_not.2 hℓ⟩}, θ (t j.val.1.val j.val.2)
        (Fin.snoc (α := fun _ => ℤˣ)
          (fun k => (fun c : {j // lab j = ⟨ℓ, not_not.2 hℓ⟩} × Fin q => ρ (β (c.1.val, c.2)))
            (j, k)) y ∘ σ j.val) := by
    intro ρ y
    rw [Finset.sum_subtype (univ.filter (lab · = ⟨ℓ, not_not.2 hℓ⟩))
      (p := fun j => lab j = ⟨ℓ, not_not.2 hℓ⟩) (f := fun j => θ (t j.1.val j.2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm
          (ρ, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property)) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hσ]
  simp only [hexp]
  simp only [termsCavityField]
  refine congrArg₂ (· / ·) ?_ ?_
  · exact sum_prod_one_add_mul_div_two_comp_injective x hβF (fun σ' => ∑ y : ℤˣ,
      ((y : ℤ) : ℝ) * Real.exp (∑ j : {j // lab j = ⟨ℓ, not_not.2 hℓ⟩}, θ (t j.val.1.val j.val.2)
        (Fin.snoc (α := fun _ => ℤˣ) (fun k => σ' (j, k)) y ∘ σ j.val)))
  · exact sum_prod_one_add_mul_div_two_comp_injective x hβF (fun σ' => ∑ y : ℤˣ,
      Real.exp (∑ j : {j // lab j = ⟨ℓ, not_not.2 hℓ⟩}, θ (t j.val.1.val j.val.2)
        (Fin.snoc (α := fun _ => ℤˣ) (fun k => σ' (j, k)) y ∘ σ j.val)))

end SpinGlasses
