/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Affine pointwise bounds pass through an integral

If `F ≤ a G + c` almost everywhere and both `F` and `G` are integrable for a finite measure `μ`,
then `∫ F ≤ a ∫ G + μ(univ) c`; for a probability measure this is `∫ F ≤ a ∫ G + c`.

## Main declarations

* `MeasureTheory.integral_le_mul_integral_add_mul_measureReal`: the finite-measure, almost
  everywhere statement;
* `MeasureTheory.integral_le_mul_integral_add`: the probability-measure case;
* `MeasureTheory.integral_integral_le_mul_integral_integral_add`: the same for an iterated mean over
  random probability measures;
* `MeasureTheory.integral_integral_le_add_mul_measureReal`: for random probability measures `κ ω`
  and `0 ≤ f ω ≤ a + b 1_{A ω}`, `𝔼 ∫ f ω ∂(κ ω) ≤ a + b 𝔼 κ ω (A ω)`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Affine bounds pass through an integral.** For a finite measure `μ`, integrable `F, G` and
`F x ≤ a * G x + c` almost everywhere, one has `∫ F ≤ a * ∫ G + μ.real univ * c`. -/
theorem integral_le_mul_integral_add_mul_measureReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F G : α → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) {a c : ℝ} (h : ∀ᵐ x ∂μ, F x ≤ a * G x + c) :
    ∫ x, F x ∂μ ≤ a * ∫ x, G x ∂μ + μ.real Set.univ * c := by
  have h1 := integral_mono_ae hF ((hG.const_mul a).add (integrable_const c)) h
  have h2 := integral_add (hG.const_mul a) (integrable_const c)
  simp only [Pi.add_apply, integral_const_mul, integral_const, smul_eq_mul] at h1 h2
  rw [h2] at h1
  exact h1

/-- **Affine bounds pass through an integral.** For a probability measure `μ`, integrable
`F, G` and `F x ≤ a * G x + c` for all `x`, one has `∫ F ≤ a * ∫ G + c`. -/
theorem integral_le_mul_integral_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F G : α → ℝ} (hF : Integrable F μ) (hG : Integrable G μ) {a c : ℝ}
    (h : ∀ x, F x ≤ a * G x + c) : ∫ x, F x ∂μ ≤ a * ∫ x, G x ∂μ + c := by
  simpa only [probReal_univ, one_mul] using
    integral_le_mul_integral_add_mul_measureReal hF hG (ae_of_all _ h)

/-- **Affine bounds pass through an iterated integral.** For random probability measures `κ ω` and
`F ω x ≤ a * G ω x + c` for all `ω`, `x`, one has `𝔼 ∫ F ω ∂(κ ω) ≤ a * 𝔼 ∫ G ω ∂(κ ω) + c`. -/
theorem integral_integral_le_mul_integral_integral_add {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {κ : Ω → Measure X}
    [∀ ω, IsProbabilityMeasure (κ ω)] {F G : Ω → X → ℝ} (hF : ∀ ω, Integrable (F ω) (κ ω))
    (hG : ∀ ω, Integrable (G ω) (κ ω)) (hF' : Integrable (fun ω => ∫ x, F ω x ∂κ ω) P)
    (hG' : Integrable (fun ω => ∫ x, G ω x ∂κ ω) P) {a c : ℝ}
    (h : ∀ ω x, F ω x ≤ a * G ω x + c) :
    ∫ ω, ∫ x, F ω x ∂κ ω ∂P ≤ a * ∫ ω, ∫ x, G ω x ∂κ ω ∂P + c :=
  integral_le_mul_integral_add hF' hG' fun ω => integral_le_mul_integral_add (hF ω) (hG ω) (h ω)

/-- **An iterated mean from an exceptional event.** Let `κ ω` be random probability measures and
`A ω` random events. If `0 ≤ f ω x ≤ a + b 1_{A ω}(x)` for all `ω`, `x`, then
`𝔼 ∫ f ω ∂(κ ω) ≤ a + b 𝔼 κ ω (A ω)`. No measurability of `f` is needed. -/
theorem integral_integral_le_add_mul_measureReal {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {κ : Ω → Measure X}
    [∀ ω, IsProbabilityMeasure (κ ω)] {A : Ω → Set X}
    (hAm : ∀ ω, NullMeasurableSet (A ω) (κ ω))
    (hA : Integrable (fun ω => (κ ω).real (A ω)) P) {f : Ω → X → ℝ} {a b : ℝ}
    (hf0 : ∀ ω x, 0 ≤ f ω x) (hf : ∀ ω x, f ω x ≤ a + b * (A ω).indicator 1 x) :
    ∫ ω, ∫ x, f ω x ∂κ ω ∂P ≤ a + b * ∫ ω, (κ ω).real (A ω) ∂P := by
  have hin (ω : Ω) : ∫ x, f ω x ∂κ ω ≤ a + b * (κ ω).real (A ω) := by
    have hi : Integrable (fun x => b * (A ω).indicator (1 : X → ℝ) x) (κ ω) :=
      ((integrable_const (1 : ℝ)).indicator₀ (hAm ω)).const_mul b
    refine (integral_mono_of_nonneg (ae_of_all _ (hf0 ω)) ((integrable_const a).add hi)
      (ae_of_all _ (hf ω))).trans_eq ?_
    rw [integral_add' (integrable_const _) hi, integral_const_mul, Pi.one_def,
      integral_indicator₀ (hAm ω)]
    simp
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg (hf0 ω))
    ((integrable_const a).add (hA.const_mul b)) (ae_of_all _ hin)).trans_eq ?_
  rw [integral_add' (integrable_const _) (hA.const_mul b), integral_const_mul]
  simp

end MeasureTheory
