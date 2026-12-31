/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-!
# Integrability of a series of integrable functions

If the `fᵢ`, indexed by a countable type, are integrable with `∑ᵢ ∫ ‖fᵢ‖ < ∞`, then the series
`∑ᵢ fᵢ a` converges for almost every `a` and its sum is integrable. Tau Ceti has these two statements
(`MeasureTheory.ae_summable_norm_of_summable_integral_norm` and
`MeasureTheory.integrable_tsum_of_summable_integral_norm`). This file has the case of nonnegative
functions and a criterion for the hypothesis.

## Main declarations

* `MeasureTheory.ae_summable_and_integrable_tsum_of_nonneg`: the case of nonnegative functions.
* `MeasureTheory.summable_integral_norm_smul_of_integral_norm_le`: the hypothesis holds for
  `cᵢ • fᵢ` when the scalars `cᵢ` are absolutely summable and the `fᵢ` are bounded in `L¹`.
-/

@[expose] public section

namespace MeasureTheory

/-- **A convergent series of nonnegative integrable functions** converges almost everywhere to an
integrable function, with nonnegativity almost everywhere. -/
theorem ae_summable_and_integrable_tsum_of_ae_nonneg {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [Countable ι] {f : ι → α → ℝ} (h0 : ∀ i, 0 ≤ᵐ[μ] f i)
    (hint : ∀ i, Integrable (f i) μ) (hsum : Summable fun i => ∫ a, f i a ∂μ) :
    (∀ᵐ a ∂μ, Summable fun i => f i a) ∧ Integrable (fun a => ∑' i, f i a) μ :=
  ⟨ae_summable_of_summable_integral h0 hint hsum,
    integrable_tsum_of_summable_integral_norm hint <| hsum.congr fun i =>
      integral_congr_ae <| (h0 i).mono fun _ h => (Real.norm_of_nonneg h).symm⟩

/-- **A convergent series of nonnegative integrable functions** converges almost everywhere to an
integrable function. -/
theorem ae_summable_and_integrable_tsum_of_nonneg {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [Countable ι] {f : ι → α → ℝ} (h0 : ∀ i a, 0 ≤ f i a)
    (hint : ∀ i, Integrable (f i) μ)
    (hsum : Summable fun i => ∫ a, f i a ∂μ) :
    (∀ᵐ a ∂μ, Summable fun i => f i a) ∧ Integrable (fun a => ∑' i, f i a) μ :=
  ae_summable_and_integrable_tsum_of_ae_nonneg (fun i => ae_of_all _ (h0 i)) hint hsum

/-- **A weighted series of functions that are bounded in `L¹`**: if `∑ᵢ ‖cᵢ‖ < ∞` and
`∫ ‖fᵢ‖ ≤ B` for every `i`, then `∑ᵢ ∫ ‖cᵢ • fᵢ‖ < ∞`. -/
theorem summable_integral_norm_smul_of_integral_norm_le {α ι 𝕜 E : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {c : ι → 𝕜}
    (hc : Summable fun i => ‖c i‖) {f : ι → α → E} {B : ℝ} (hB : ∀ i, ∫ a, ‖f i a‖ ∂μ ≤ B) :
    Summable fun i => ∫ a, ‖c i • f i a‖ ∂μ := by
  simp only [norm_smul, integral_const_mul]
  exact .of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)) (hc.mul_right B)

end MeasureTheory
