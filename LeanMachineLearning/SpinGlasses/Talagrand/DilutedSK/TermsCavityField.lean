/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter

/-!
# The field (6.51) for an arbitrary finite set of terms

`SpinGlasses.dilutedCavityField` is written for the terms `j < r` of a Poisson number `r` of
clauses. Here the terms are indexed by an arbitrary finite type `F` and the clause parameters are
the functions `Θ j = θ (t j)` themselves: `termsCavityField Θ X` is the ratio of (6.51) with
`ℰ(σ, ε) = exp ∑_{j : F} Θ j (σ (j, 0), …, σ (j, q - 1), ε)`. The functions are what the field
depends on, so slot permutations of the clause parameters (for a law of `θ t` that is invariant
under them) can be absorbed (`SpinGlasses.termsCavityField`), and a re-indexing of the terms does
not change the field (`SpinGlasses.termsCavityField_comp_equiv`).

## Main declarations

* `SpinGlasses.termsCavityField`: the field for the terms in `F`.
* `SpinGlasses.dilutedCavityField_eq_termsCavityField`: `F = Fin r` is `dilutedCavityField`.
* `SpinGlasses.termsCavityField_comp_equiv`: invariance under a re-indexing of the terms.
* `SpinGlasses.measurable_termsCavityField`, `SpinGlasses.abs_termsCavityField_le_one`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.3, (6.49)-(6.51).
-/

@[expose] public section

open MeasureTheory Finset

namespace SpinGlasses

variable {q : ℕ} {F F' : Type*} [Fintype F] [Fintype F'] [DecidableEq F] [DecidableEq F']

/-- **The field (6.51) for the terms in a finite type `F`.** For clause parameters
`Θ j : (Fin (q + 1) → ℤˣ) → ℝ` and cavity means `X (j, k)`, the ratio `⟨Av ε ℰ⟩_X / ⟨Av ℰ⟩_X`, where
`⟨·⟩_X` averages over `σ : F × Fin q → ℤˣ` with the product weights `∏ (1 + X i σ i) / 2` and
`ℰ(σ, ε) = exp ∑_{j : F} Θ j (σ (j, 0), …, σ (j, q - 1), ε)`. -/
noncomputable def termsCavityField (Θ : F → (Fin (q + 1) → ℤˣ) → ℝ) (X : F × Fin q → ℝ) : ℝ :=
  (∑ σ : F × Fin q → ℤˣ, (∏ i, (1 + X i * ((σ i : ℤ) : ℝ)) / 2) *
      ∑ ε : ℤˣ, ((ε : ℤ) : ℝ) *
        Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε))) /
    ∑ σ : F × Fin q → ℤˣ, (∏ i, (1 + X i * ((σ i : ℤ) : ℝ)) / 2) *
      ∑ ε : ℤˣ, Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε))

/-- For the terms `j < r`, `termsCavityField` is `dilutedCavityField`. -/
theorem dilutedCavityField_eq_termsCavityField {T : Type*}
    (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (r : ℕ) (t : ℕ → T) (X : ℕ × ℕ → ℝ) :
    dilutedCavityField θ r t X =
      termsCavityField (F := Fin r) (fun j => θ (t j)) fun i => X (i.1, i.2) := rfl

/-- **Re-indexing the terms.** The field does not depend on the enumeration of the terms. -/
theorem termsCavityField_comp_equiv (e : F ≃ F') (Θ : F' → (Fin (q + 1) → ℤˣ) → ℝ)
    (X : F' × Fin q → ℝ) :
    termsCavityField Θ X = termsCavityField (fun j => Θ (e j)) fun i => X (e i.1, i.2) := by
  let E : (F × Fin q → ℤˣ) ≃ (F' × Fin q → ℤˣ) :=
    Equiv.arrowCongr (e.prodCongr (Equiv.refl (Fin q))) (Equiv.refl ℤˣ)
  have hE : ∀ (σ : F × Fin q → ℤˣ) (j : F) (k : Fin q), E σ (e j, k) = σ (j, k) := by
    intro σ j k
    simp [E, Equiv.arrowCongr]
  have hprod : ∀ (σ : F × Fin q → ℤˣ),
      ∏ i : F' × Fin q, (1 + X i * (((E σ) i : ℤ) : ℝ)) / 2 =
        ∏ i : F × Fin q, (1 + X (e i.1, i.2) * ((σ i : ℤ) : ℝ)) / 2 := by
    intro σ
    refine (Fintype.prod_equiv (e.prodCongr (Equiv.refl (Fin q))) _ _ fun i => ?_).symm
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id_eq, hE σ i.1 i.2]
  have hsum : ∀ (σ : F × Fin q → ℤˣ) (ε : ℤˣ),
      ∑ j : F', Θ j (Fin.snoc (fun k => E σ (j, k)) ε) =
        ∑ j : F, Θ (e j) (Fin.snoc (fun k => σ (j, k)) ε) := by
    intro σ ε
    refine (Fintype.sum_equiv e _ _ fun j => ?_).symm
    simp only [hE σ j]
  simp only [termsCavityField]
  rw [← Equiv.sum_comp E, ← Equiv.sum_comp E]
  simp only [hprod, hsum]

/-- The field is measurable in the clause parameters and the cavity means, when these are
measurable functions of a disorder `ω`. -/
theorem measurable_termsCavityField {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Ω → F → (Fin (q + 1) → ℤˣ) → ℝ} {X : Ω → F × Fin q → ℝ}
    (hΘ : ∀ j x, Measurable fun ω => Θ ω j x) (hX : ∀ i, Measurable fun ω => X ω i) :
    Measurable fun ω => termsCavityField (Θ ω) (X ω) := by
  have hE : ∀ (σ : F × Fin q → ℤˣ) (ε : ℤˣ), Measurable fun ω =>
      Real.exp (∑ j : F, Θ ω j (Fin.snoc (fun k => σ (j, k)) ε)) := fun σ ε =>
    Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => hΘ j _)
  have hW : ∀ (σ : F × Fin q → ℤˣ), Measurable fun ω =>
      ∏ i : F × Fin q, (1 + X ω i * ((σ i : ℤ) : ℝ)) / 2 := fun σ =>
    Finset.measurable_prod _ fun i _ =>
      (measurable_const.add ((hX _).mul measurable_const)).div_const _
  simp only [termsCavityField]
  refine Measurable.div (Finset.measurable_sum _ fun σ _ => ?_)
    (Finset.measurable_sum _ fun σ _ => ?_)
  · exact (hW σ).mul (Finset.measurable_sum _ fun ε _ => measurable_const.mul (hE σ ε))
  · exact (hW σ).mul (Finset.measurable_sum _ fun ε _ => hE σ ε)

/-- The field takes values in `[-1, 1]` when the cavity means do. -/
theorem abs_termsCavityField_le_one (Θ : F → (Fin (q + 1) → ℤˣ) → ℝ) {X : F × Fin q → ℝ}
    (hX : ∀ i, |X i| ≤ 1) : |termsCavityField Θ X| ≤ 1 :=
  abs_div_sum_prod_sum_mul_exp_le_one (κ := ℤˣ) (w := fun ε => ((ε : ℤ) : ℝ))
    (fun ε => by rcases Int.units_eq_one_or ε with h | h <;> simp [h])
    (fun σ ε => ∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε)) (x := X) hX

end SpinGlasses
