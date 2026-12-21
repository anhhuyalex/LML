/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Jensen's inequality for powers of a lower integral, and comparison of moments

For a probability measure and `p ≥ 1`, `(∫⁻ f)^p ≤ ∫⁻ f^p`, the `ℝ≥0∞`-valued Jensen inequality for
the convex function `x ↦ x^p`. It follows from Hölder's inequality against the constant `1`, so no
finiteness or integrability is needed (only a.e. measurability of `f`).

On a finite measure space the moments `∫⁻ f ^ p` are also compared through the pointwise bound
`x ^ p ≤ 1 + x ^ q` for `0 ≤ p ≤ q`; this needs no measurability at all.

## Main declarations

* `MeasureTheory.rpow_lintegral_le_lintegral_rpow`: real exponents `p ≥ 1`.
* `MeasureTheory.pow_lintegral_le_lintegral_pow`: natural exponents `n ≠ 0`.
* `ENNReal.rpow_le_one_add_rpow`: `x ^ p ≤ 1 + x ^ q` for `0 ≤ p ≤ q`.
* `MeasureTheory.lintegral_rpow_lt_top_of_exponent_le`: a finite moment of order `q` gives finite
  moments of every order `0 ≤ p ≤ q` on a finite measure space.
* `MeasureTheory.integrable_of_lintegral_enorm_rpow_ne_top`: a function with a finite moment of
  order `q ≥ 1` is integrable on a finite measure space.
* `MeasureTheory.lintegral_enorm_rpow_le_one_of_measure_Icc`: the moments of a law on `[0, 1]` are
  at most `1`.
* `MeasureTheory.integrable_id_of_measure_Icc`: a law on a bounded interval has a first moment.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

/-- Comparison of powers with different exponents: `x ^ p ≤ 1 + x ^ q` for `0 ≤ p ≤ q`. -/
theorem ENNReal.rpow_le_one_add_rpow {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (x : ℝ≥0∞) :
    x ^ p ≤ 1 + x ^ q := by
  rcases le_total x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx hp).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hpq).trans le_add_self

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- **Jensen's inequality for the lower integral and a power `p ≥ 1`**, for a probability
measure: `(∫⁻ f)^p ≤ ∫⁻ f^p`. -/
theorem rpow_lintegral_le_lintegral_rpow {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂μ) ^ p ≤ ∫⁻ x, f x ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf aemeasurable_const (g := fun _ => 1)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h
  calc (∫⁻ x, f x ∂μ) ^ p ≤ ((∫⁻ x, f x ^ p ∂μ) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h (by linarith)
    _ = ∫⁻ x, f x ^ p ∂μ := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]

/-- The natural-power case of `rpow_lintegral_le_lintegral_rpow`. -/
theorem pow_lintegral_le_lintegral_pow {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {n : ℕ} (hn : n ≠ 0) :
    (∫⁻ x, f x ∂μ) ^ n ≤ ∫⁻ x, f x ^ n ∂μ := by
  have := rpow_lintegral_le_lintegral_rpow hf (p := n)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
  simpa [ENNReal.rpow_natCast] using this

/-- **Comparison of moments:** `∫⁻ f ^ p ≤ μ univ + ∫⁻ f ^ q` for `0 ≤ p ≤ q`. The function `f` need
not be measurable. -/
theorem lintegral_rpow_le_measure_univ_add (μ : Measure α) (f : α → ℝ≥0∞) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) : ∫⁻ x, f x ^ p ∂μ ≤ μ univ + ∫⁻ x, f x ^ q ∂μ :=
  (lintegral_mono fun x => ENNReal.rpow_le_one_add_rpow hp hpq (f x)).trans_eq (by
    rw [lintegral_add_left measurable_const, lintegral_one])

/-- On a finite measure space, a finite moment of order `q` gives finite moments of every order
`0 ≤ p ≤ q`. -/
theorem lintegral_rpow_lt_top_of_exponent_le {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ≥0∞}
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hf : ∫⁻ x, f x ^ q ∂μ < ⊤) : ∫⁻ x, f x ^ p ∂μ < ⊤ :=
  (lintegral_rpow_le_measure_univ_add μ f hp hpq).trans_lt
    (ENNReal.add_lt_top.2 ⟨measure_lt_top μ univ, hf⟩)

/-- On a finite measure space, a function with a finite moment of order `q ≥ 1` is integrable. -/
theorem integrable_of_lintegral_enorm_rpow_ne_top {E : Type*} [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : AEStronglyMeasurable f μ) {q : ℝ}
    (hq : 1 ≤ q) (h : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≠ ⊤) : Integrable f μ :=
  ⟨hf, by simpa only [HasFiniteIntegral, ENNReal.rpow_one] using
    lintegral_rpow_lt_top_of_exponent_le zero_le_one hq h.lt_top⟩

/-- All moments of nonnegative order of a probability law on `[0, 1]` are at most `1`. -/
theorem lintegral_enorm_rpow_le_one_of_measure_Icc {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Icc 0 1) = 1) {p : ℝ} (hp : 0 ≤ p) : ∫⁻ x, ‖x‖ₑ ^ p ∂ρ ≤ 1 := by
  have hae : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1 := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hρ
  refine (lintegral_mono_ae (hae.mono fun x hx => ?_)).trans_eq
    (lintegral_one.trans measure_univ)
  rw [Real.eNorm_eq_ofReal hx.1]
  exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 hx.2) hp

/-- A probability measure on a bounded interval has an integrable first moment. -/
theorem integrable_id_of_measure_Icc {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a b : ℝ}
    (hρ : ρ (Icc a b) = 1) : Integrable (fun x : ℝ => x) ρ :=
  Integrable.of_mem_Icc a b measurable_id.aemeasurable
    ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hρ)

end MeasureTheory
