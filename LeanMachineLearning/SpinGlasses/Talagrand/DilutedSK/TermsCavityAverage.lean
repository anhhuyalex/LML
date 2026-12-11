/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityField
public import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure

/-!
# The average `⟨Av ℰ⟩_X` for an arbitrary finite set of terms

For terms indexed by a finite type `F`, with clause parameters `Θ j : (Fin (q + 1) → ℤˣ) → ℝ` and
cavity means `X (j, k)`, the quantity `⟨Av ℰ⟩_X = Av_ε ⟨exp ∑_j Θ_j(σ_j, ε)⟩_X` of Talagrand's
(6.105) is the denominator of the field `termsCavityField` of (6.51) divided by `2`. Its logarithm
is bounded by the sum of the bounds of the parameters, and it does not depend on the enumeration
of the terms.

## Main declarations

* `SpinGlasses.termsCavityAverage`: `⟨Av ℰ⟩_X` for the terms in `F`.
* `SpinGlasses.termsCavityAverage_comp_equiv`: invariance under a re-indexing of the terms.
* `SpinGlasses.measurable_termsCavityAverage`: measurability in the data.
* `SpinGlasses.abs_log_termsCavityAverage_le`: `|log ⟨Av ℰ⟩_X| ≤ ∑_j S_j` for means in `[-1, 1]`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.105).
-/

@[expose] public section

open MeasureTheory Finset Real ProbabilityTheory

namespace SpinGlasses

variable {q : ℕ} {F F' : Type*} [Fintype F] [Fintype F'] [DecidableEq F] [DecidableEq F']

/-- **`⟨Av ℰ⟩_X` for the terms in a finite type `F`.** For clause parameters
`Θ j : (Fin (q + 1) → ℤˣ) → ℝ` and cavity means `X (j, k)`, the average over `σ : F × Fin q → ℤˣ`
with the product weights `∏ (1 + X i σ i) / 2` of `Av_ε ℰ(σ, ε)`,
`ℰ(σ, ε) = exp ∑_{j : F} Θ j (σ (j, 0), …, σ (j, q - 1), ε)`. -/
noncomputable def termsCavityAverage (Θ : F → (Fin (q + 1) → ℤˣ) → ℝ) (X : F × Fin q → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ σ : F × Fin q → ℤˣ, (∏ i, (1 + X i * ((σ i : ℤ) : ℝ)) / 2) *
    ∑ ε : ℤˣ, Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε))

/-- **Re-indexing the terms.** The average does not depend on the enumeration of the terms. -/
theorem termsCavityAverage_comp_equiv (e : F ≃ F') (Θ : F' → (Fin (q + 1) → ℤˣ) → ℝ)
    (X : F' × Fin q → ℝ) :
    termsCavityAverage Θ X = termsCavityAverage (fun j => Θ (e j)) fun i => X (e i.1, i.2) := by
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
  simp only [termsCavityAverage]
  rw [← Equiv.sum_comp E]
  simp only [hprod, hsum]

/-- The average is measurable in the clause parameters and the cavity means, when these are
measurable functions of a disorder `ω`. -/
theorem measurable_termsCavityAverage {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Ω → F → (Fin (q + 1) → ℤˣ) → ℝ} {X : Ω → F × Fin q → ℝ}
    (hΘ : ∀ j x, Measurable fun ω => Θ ω j x) (hX : ∀ i, Measurable fun ω => X ω i) :
    Measurable fun ω => termsCavityAverage (Θ ω) (X ω) := by
  have hE : ∀ (σ : F × Fin q → ℤˣ) (ε : ℤˣ), Measurable fun ω =>
      Real.exp (∑ j : F, Θ ω j (Fin.snoc (fun k => σ (j, k)) ε)) := fun σ ε =>
    Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => hΘ j _)
  have hW : ∀ (σ : F × Fin q → ℤˣ), Measurable fun ω =>
      ∏ i : F × Fin q, (1 + X ω i * ((σ i : ℤ) : ℝ)) / 2 := fun σ =>
    Finset.measurable_prod _ fun i _ =>
      (measurable_const.add ((hX _).mul measurable_const)).div_const _
  simp only [termsCavityAverage]
  exact measurable_const.mul (Finset.measurable_sum _ fun σ _ =>
    (hW σ).mul (Finset.measurable_sum _ fun ε _ => hE σ ε))

/-- **`⟨Av ℰ⟩_X` lies between `e^{-s}` and `e^{s}`** when the parameters satisfy `|Θ j| ≤ S j`,
`s = ∑_j S j`, and the means are in `[-1, 1]`. -/
theorem exp_neg_le_termsCavityAverage_and_le (Θ : F → (Fin (q + 1) → ℤˣ) → ℝ) (S : F → ℝ)
    (hΘ : ∀ j x, |Θ j x| ≤ S j) {X : F × Fin q → ℝ} (hX : ∀ i, |X i| ≤ 1) :
    Real.exp (-∑ j, S j) ≤ termsCavityAverage Θ X ∧
      termsCavityAverage Θ X ≤ Real.exp (∑ j, S j) := by
  have hE : ∀ (σ : F × Fin q → ℤˣ), Real.exp (-∑ j, S j) ≤ (2 : ℝ)⁻¹ * ∑ ε : ℤˣ,
      Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε)) ∧
      (2 : ℝ)⁻¹ * ∑ ε : ℤˣ, Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε)) ≤
        Real.exp (∑ j, S j) := by
    intro σ
    have hb : ∀ ε : ℤˣ, Real.exp (-∑ j, S j) ≤
        Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε)) ∧
        Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε)) ≤ Real.exp (∑ j, S j) := by
      intro ε
      have h1 : |∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε)| ≤ ∑ j, S j :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hΘ _ _)
      exact ⟨Real.exp_le_exp.2 (abs_le.1 h1).1, Real.exp_le_exp.2 (abs_le.1 h1).2⟩
    have hs : ∑ _ε : ℤˣ, (1 : ℝ) = 2 := by simp
    constructor
    · calc Real.exp (-∑ j, S j) = (2 : ℝ)⁻¹ * ∑ _ε : ℤˣ, Real.exp (-∑ j, S j) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => (hb ε).1) (by norm_num)
    · calc (2 : ℝ)⁻¹ * ∑ ε : ℤˣ, Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε))
          ≤ (2 : ℝ)⁻¹ * ∑ _ε : ℤˣ, Real.exp (∑ j, S j) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => (hb ε).2) (by norm_num)
        _ = _ := by simp
  have hP := fun i => isProbabilityMeasure_spinLaw (hX i)
  have hav : termsCavityAverage Θ X = ∫ σ, (2 : ℝ)⁻¹ * ∑ ε : ℤˣ,
      Real.exp (∑ j : F, Θ j (Fin.snoc (fun k => σ (j, k)) ε))
        ∂Measure.pi (fun i : F × Fin q => spinLaw[X i]) := by
    rw [integral_pi_spinLaw hX]
    simp only [termsCavityAverage]
    rw [Finset.mul_sum]
    exact sum_congr rfl fun σ _ => by ring
  rw [hav]
  constructor
  · calc Real.exp (-∑ j, S j) = ∫ _σ, Real.exp (-∑ j, S j)
          ∂Measure.pi (fun i : F × Fin q => spinLaw[X i]) := by simp
      _ ≤ _ := integral_mono (integrable_const _) Integrable.of_finite fun σ => (hE σ).1
  · calc _ ≤ ∫ _σ, Real.exp (∑ j, S j) ∂Measure.pi (fun i : F × Fin q => spinLaw[X i]) :=
          integral_mono Integrable.of_finite (integrable_const _) fun σ => (hE σ).2
      _ = _ := by simp

/-- **`⟨Av ℰ⟩_X` as an average over all sites.** If the means of the sites outside the blocks of
the terms are arbitrary, the average over all the sites `ι'` of a function of the spins `ρ ∘ β` of
the blocks, `β : F × Fin q → ι'` injective, is the average over the blocks with the means `x ∘ β`:
the weights of the other sites sum to one. -/
theorem sum_prod_mul_eq_termsCavityAverage {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (Θ : F → (Fin (q + 1) → ℤˣ) → ℝ) {x : ι' → ℝ} (hx : ∀ i, |x i| ≤ 1) {β : F × Fin q → ι'}
    (hβ : Function.Injective β) :
    ∑ ρ : ι' → ℤˣ, (∏ i, (1 + x i * ((ρ i : ℤ) : ℝ)) / 2) * ((2 : ℝ)⁻¹ * ∑ y : ℤˣ,
        Real.exp (∑ j : F, Θ j (Fin.snoc (α := fun _ => ℤˣ) (fun k => ρ (β (j, k))) y))) =
      termsCavityAverage Θ fun i => x (β i) := by
  have key := sum_prod_one_add_mul_div_two_comp_injective hx hβ
    (fun σ' : F × Fin q → ℤˣ => (2 : ℝ)⁻¹ * ∑ y : ℤˣ,
      Real.exp (∑ j : F, Θ j (Fin.snoc (α := fun _ => ℤˣ) (fun k => σ' (j, k)) y)))
  beta_reduce at key
  rw [key, termsCavityAverage, Finset.mul_sum]
  exact sum_congr rfl fun σ' _ => mul_left_comm _ _ _

/-- **`|log ⟨Av ℰ⟩_X| ≤ s`.** -/
theorem abs_log_termsCavityAverage_le (Θ : F → (Fin (q + 1) → ℤˣ) → ℝ) (S : F → ℝ)
    (hΘ : ∀ j x, |Θ j x| ≤ S j) {X : F × Fin q → ℝ} (hX : ∀ i, |X i| ≤ 1) :
    |Real.log (termsCavityAverage Θ X)| ≤ ∑ j, S j := by
  obtain ⟨h1, h2⟩ := exp_neg_le_termsCavityAverage_and_le Θ S hΘ hX
  have hpos : 0 < termsCavityAverage Θ X := (Real.exp_pos _).trans_le h1
  rw [abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  · have := Real.log_le_log hpos h2
    rwa [Real.log_exp] at this

end SpinGlasses
