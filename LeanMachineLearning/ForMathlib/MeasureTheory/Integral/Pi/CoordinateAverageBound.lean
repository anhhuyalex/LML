/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import TauCeti.MeasureTheory.Integral.Pi

/-!
# Bounds on integrals by one coordinate or by an average

Two elementary devices of cavity arguments, stated for any probability space.

* `MeasureTheory.integral_pi_le_of_integral_update_le`: if, for every value of the other
  coordinates, the integral of a nonnegative `f` over the `j`-th coordinate of a product measure
  is at most `C`, then `∫ f ≤ C`. No integrability or measurability is assumed: when `f` is not
  integrable both sides are compared through the junk value `0`. ("Take expectation first in the
  variables of row `j`.")
* `MeasureTheory.integral_pi_le_integral_of_ae_integral_update_le`,
  `MeasureTheory.measureReal_pi_le_integral_of_ae_update_le`: if, for almost every value `t` of the
  `j`-th coordinate, the integral of a nonnegative `f` over the other coordinates is at most `g t`,
  then `∫ f ≤ ∫ g`. The second form is for the probability of an event.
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

/-- **Integrating out all coordinates but one gives an upper bound.** For a product of probability
measures and a nonnegative `f`, let the integral of `f` with the `j`-th coordinate set to `t` be at
most `g t`, for almost every `t`. Then `∫ f ≤ ∫ g`. No integrability of `f` is assumed. The bound
`integral_pi_le_of_integral_update_le` integrates over the `j`-th coordinate first. -/
theorem integral_pi_le_integral_of_ae_integral_update_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) {f : (∀ i, X i) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    {g : X j → ℝ} (hg : Integrable g (μ j))
    (h : ∀ᵐ t ∂μ j, ∫ x, f (update x j t) ∂Measure.pi μ ≤ g t) :
    ∫ x, f x ∂Measure.pi μ ≤ ∫ t, g t ∂μ j := by
  have h0 (t : X j) : 0 ≤ ∫ x, f (update x j t) ∂Measure.pi μ := integral_nonneg fun x => hf0 _
  by_cases hint : Integrable f (Measure.pi μ)
  · have h1 := TauCeti.integral_integral_update_pi_swap μ j hint
    rw [probReal_univ, one_smul] at h1
    rw [← h1]
    exact integral_mono_of_nonneg (ae_of_all _ h0) hg h
  · rw [integral_undef hint]
    exact integral_nonneg_of_ae (h.mono fun t ht => (h0 t).trans ht)

/-- **Conditioning on one coordinate bounds a probability.** If, for almost every value `t` of the
`j`-th coordinate, an event has probability at most `g t` after this coordinate is set to `t`, then
its probability is at most `∫ g`. -/
theorem measureReal_pi_le_integral_of_ae_update_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) {S : Set (∀ i, X i)} (hS : MeasurableSet S)
    {g : X j → ℝ} (hg : Integrable g (μ j))
    (h : ∀ᵐ t ∂μ j, (Measure.pi μ).real {x | update x j t ∈ S} ≤ g t) :
    (Measure.pi μ).real S ≤ ∫ t, g t ∂μ j := by
  rw [← integral_indicator_one hS]
  refine integral_pi_le_integral_of_ae_integral_update_le μ j
    (Set.indicator_nonneg fun _ _ => zero_le_one) hg (h.mono fun t ht => ?_)
  have hm : Measurable fun x : ∀ i, X i => update x j t := measurable_update_left
  exact (integral_indicator_one (hm hS)).trans_le ht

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
`ρ`-measure. The statement holds for every measure `ρ`, not only for probability measures. -/
theorem ae_forall_forall_pi_pi {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    {ρ : Measure α} {p : α → Prop} (h : ∀ᵐ t ∂ρ, p t) :
    ∀ᵐ g ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ), ∀ k l, p (g k l) :=
  Measure.ae_forall_pi_of_ae _ (Measure.ae_forall_pi_of_ae _ h)

end MeasureTheory
