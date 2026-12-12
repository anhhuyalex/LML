/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate

/-!
# Bounds on integrals by one coordinate or by an average

Two elementary devices of cavity arguments, stated for any probability space.

* `MeasureTheory.integral_pi_le_of_integral_update_le`: if, for every value of the other
  coordinates, the integral of a nonnegative `f` over the `j`-th coordinate of a product measure
  is at most `C`, then `∫ f ≤ C`. No integrability or measurability is assumed: when `f` is not
  integrable both sides are compared through the junk value `0`. ("Take expectation first in the
  variables of row `j`.")
* `MeasureTheory.integral_le_div_card_of_sum_le`: if the integrals of `f j`, `j ∈ s`, all agree
  ("by symmetry") and `∑_{j ∈ s} f j ≤ c` almost everywhere, then each integral is at most
  `c / card s`.
* `MeasureTheory.ae_forall_forall_pi_pi`: almost every matrix with i.i.d. entries has all its
  entries in a set of full measure.
-/

@[expose] public section

open Finset Function

namespace MeasureTheory

/-- **Integrating out one coordinate gives an upper bound.** For a product of probability
measures and a nonnegative `f`, a bound `C` on the integral over the `j`-th coordinate, uniform
in the other coordinates, bounds `∫ f`. -/
theorem integral_pi_le_of_integral_update_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) {f : (∀ i, X i) → ℝ} (hf0 : ∀ x, 0 ≤ f x) {C : ℝ}
    (hC : ∀ x, ∫ t, f (update x j t) ∂μ j ≤ C) :
    ∫ x, f x ∂Measure.pi μ ≤ C := by
  have : Nonempty (∀ i, X i) := (Measure.pi μ).nonempty_of_neZero
  obtain ⟨x₀⟩ := this
  have hC0 : 0 ≤ C := (integral_nonneg fun t => hf0 _).trans (hC x₀)
  by_cases hint : Integrable f (Measure.pi μ)
  · rw [integral_pi_eq_integral_update μ j hint]
    calc ∫ x, ∫ t, f (update x j t) ∂μ j ∂Measure.pi μ ≤ ∫ _x, C ∂Measure.pi μ :=
          integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun t => hf0 _)
            (integrable_const C) (ae_of_all _ hC)
      _ = C := by simp
  · rw [integral_undef hint]
    exact hC0

/-- **Averaging over exchangeable terms.** If the integrals of the functions `f j`, `j ∈ s`, are
all equal to that of `f j₀`, and `∑_{j ∈ s} f j ≤ c` almost everywhere, then
`∫ f j₀ ≤ c / card s`. Typical use: `f j` is the square of a cavity quantity indexed by a
column `j`, and the symmetry comes from the exchangeability of the columns. -/
theorem integral_le_div_card_of_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P)
    {j₀ : ι} (hj₀ : j₀ ∈ s) (hsymm : ∀ j ∈ s, ∫ ω, f j ω ∂P = ∫ ω, f j₀ ω ∂P) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∑ j ∈ s, f j ω ≤ c) :
    ∫ ω, f j₀ ω ∂P ≤ c / #s := by
  have hs : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 ⟨j₀, hj₀⟩)
  rw [le_div_iff₀ hs, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl hsymm,
    ← integral_finsetSum s hf]
  calc ∫ ω, ∑ j ∈ s, f j ω ∂P ≤ ∫ _ω, c ∂P :=
        integral_mono_ae (integrable_finsetSum s hf) (integrable_const c) hc
    _ = c := by simp

/-- Almost every matrix with i.i.d. entries of law `ρ` has every entry in a set of full
`ρ`-measure. -/
theorem ae_forall_forall_pi_pi {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    {ρ : Measure α} [IsProbabilityMeasure ρ] {p : α → Prop} (h : ∀ᵐ t ∂ρ, p t) :
    ∀ᵐ g ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ), ∀ k l, p (g k l) :=
  ae_all_iff.2 fun k => (Measure.tendsto_eval_ae_ae (i := k)).eventually
    (p := fun r : κ → α => ∀ l, p (r l))
    (ae_all_iff.2 fun l => (Measure.tendsto_eval_ae_ae (i := l)).eventually h)

end MeasureTheory
