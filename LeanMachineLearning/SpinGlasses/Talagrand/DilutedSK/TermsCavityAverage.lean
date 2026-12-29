/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The average `⟨Av ℰ⟩_X` for a finite set of terms, and its expected logarithm

For terms indexed by a finite type `F`, with clause parameters `Θ j : (Fin (q + 1) → ℤˣ) → ℝ` and
cavity means `X (j, k)`, the quantity `⟨Av ℰ⟩_X = Av_ε ⟨exp ∑_j Θ_j(σ_j, ε)⟩_X` of Talagrand's
(6.105) is the denominator of the field (6.51) divided by `2`. Its logarithm is bounded by the sum
of the bounds of the parameters, and it does not depend on the enumeration of the terms.

For i.i.d. term data `(Θ_j, X_j) ~ κ`, `Θ_j : (Fin (q + 1) → ℤˣ) → ℝ` a clause parameter and
`X_j ∈ ℝ^q` the cavity means of its block, the expectation `h m = E log ⟨Av ℰ⟩_X` over `m` terms
does not depend on how the terms are indexed (`integral_log_termsCavityAverage_eq_fin`), is bounded
by `m` times the mean of `∑_x |Θ x|` (`abs_integral_log_termsCavityAverage_le`), and averaging over
the Poisson number of terms commutes with the total count of independent Poisson counts.

## Main declarations

* `SpinGlasses.termsCavityAverage`: `⟨Av ℰ⟩_X` for the terms in `F`.
* `SpinGlasses.termsCavityAverage_comp_equiv`: invariance under a re-indexing of the terms.
* `SpinGlasses.measurable_termsCavityAverage`: measurability in the data.
* `SpinGlasses.abs_log_termsCavityAverage_le`: `|log ⟨Av ℰ⟩_X| ≤ ∑_j S_j` for means in `[-1, 1]`.
* `SpinGlasses.integral_log_termsCavityAverage_eq_fin`: re-indexing of i.i.d. terms.
* `SpinGlasses.abs_integral_log_termsCavityAverage_le`: `|h m| ≤ m · E ∑_x |Θ x|`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.105).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

section FixedTerms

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
  simp only [termsCavityAverage, ← e.sum_comp]
  exact congrArg _ (sum_prod_one_add_mul_div_two_comp_injective X
    (e.prodCongr (Equiv.refl (Fin q))).injective fun σ => ∑ ε : ℤˣ,
      Real.exp (∑ j : F, Θ (e j) (Fin.snoc (fun k => σ (j, k)) ε)))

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
    (Θ : F → (Fin (q + 1) → ℤˣ) → ℝ) (x : ι' → ℝ) {β : F × Fin q → ι'}
    (hβ : Function.Injective β) :
    ∑ ρ : ι' → ℤˣ, (∏ i, (1 + x i * ((ρ i : ℤ) : ℝ)) / 2) * ((2 : ℝ)⁻¹ * ∑ y : ℤˣ,
        Real.exp (∑ j : F, Θ j (Fin.snoc (α := fun _ => ℤˣ) (fun k => ρ (β (j, k))) y))) =
      termsCavityAverage Θ fun i => x (β i) := by
  have key := sum_prod_one_add_mul_div_two_comp_injective x hβ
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
  exact Real.abs_log_le_of_exp_neg_le_of_le_exp h1 h2

end FixedTerms

section IndependentTerms

variable {q : ℕ}

/-- **The expectation of `log ⟨Av ℰ⟩_X` over i.i.d. terms does not depend on the indexing.** For
i.i.d. term data of law `κ` indexed by a finite type `F`, the expectation is that of `Fin |F|`. -/
theorem integral_log_termsCavityAverage_eq_fin {F : Type*} [Fintype F] [DecidableEq F]
    (κ : Measure (((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ))) [IsProbabilityMeasure κ] :
    ∫ z, Real.log (termsCavityAverage (F := F) (fun j => (z j).1) fun i => (z i.1).2 i.2)
        ∂Measure.pi (fun _ : F => κ) =
      ∫ z, Real.log (termsCavityAverage (F := Fin (Fintype.card F)) (fun j => (z j).1)
        fun i => (z i.1).2 i.2) ∂Measure.pi (fun _ : Fin (Fintype.card F) => κ) := by
  have hΦ := integral_pi_comp_equiv (μ := κ) (Fintype.equivFin F)
    (fun z : F → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) => Real.log (termsCavityAverage
      (F := F) (fun j => (z j).1) fun i => (z i.1).2 i.2))
  rw [hΦ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h := termsCavityAverage_comp_equiv (q := q) (Fintype.equivFin F)
    (fun j => (z j).1) (fun i => (z i.1).2 i.2)
  exact congrArg Real.log h.symm

/-- **`|E log ⟨Av ℰ⟩_X| ≤ m E ∑_x |Θ x|` for `m` i.i.d. terms.** The data have means in `[-1, 1]`
almost surely, and `|log ⟨Av ℰ⟩_X|` is at most the sum over the terms of `∑_x |Θ_j x|`. -/
theorem abs_integral_log_termsCavityAverage_le (m : ℕ)
    (κ : Measure (((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ))) [IsProbabilityMeasure κ]
    (hS : Integrable (fun z : ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) => ∑ x, |z.1 x|) κ)
    (hκ : ∀ᵐ z ∂κ, ∀ k, |z.2 k| ≤ 1) :
    |∫ z, Real.log (termsCavityAverage (F := Fin m) (fun j => (z j).1) fun i => (z i.1).2 i.2)
        ∂Measure.pi (fun _ : Fin m => κ)| ≤ m * ∫ z, ∑ x, |z.1 x| ∂κ := by
  have hev := fun j : Fin m => measurePreserving_eval (fun _ : Fin m => κ) j
  have hae : ∀ᵐ z ∂(Measure.pi fun _ : Fin m => κ), ∀ j k, |(z j).2 k| ≤ 1 := by
    rw [ae_all_iff]
    intro j
    exact (hev j).quasiMeasurePreserving.ae (p := fun w => ∀ k, |w.2 k| ≤ 1) hκ
  have hdom : Integrable (fun z : Fin m → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
      ∑ j, ∑ x, |(z j).1 x|) (Measure.pi fun _ : Fin m => κ) :=
    integrable_finsetSum Finset.univ fun j _ => (hev j).integrable_comp_of_integrable hS
  have hpt : ∀ᵐ z ∂(Measure.pi fun _ : Fin m => κ), ‖Real.log (termsCavityAverage (F := Fin m)
      (fun j => (z j).1) fun i => (z i.1).2 i.2)‖ ≤ ∑ j, ∑ x, |(z j).1 x| := by
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs]
    exact abs_log_termsCavityAverage_le (F := Fin m) (fun j => (z j).1)
      (fun j => ∑ x, |(z j).1 x|) (fun j x => Finset.single_le_sum (f := fun x => |(z j).1 x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) (fun i => hz i.1 i.2)
  have h1 := norm_integral_le_of_norm_le hdom hpt
  have h2 : ∫ z, ∑ j, ∑ x, |(z j).1 x| ∂Measure.pi (fun _ : Fin m => κ) =
      m * ∫ z, ∑ x, |z.1 x| ∂κ := by
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)), Integrable (fun z : Fin m →
        ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) => ∑ x, |(z j).1 x|)
        (Measure.pi fun _ : Fin m => κ) := fun j _ =>
      (hev j).integrable_comp_of_integrable hS
    rw [integral_finsetSum _ hint]
    simp [fun j : Fin m => integral_comp_eval (μ := fun _ : Fin m => κ) (i := j)
      hS.aestronglyMeasurable]
  rw [← h2]
  exact h1

end IndependentTerms

end SpinGlasses
