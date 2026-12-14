/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi

/-!
# A quenched replica average dominated by a sum of single-replica observables

If a nonnegative replica observable `T(p, σ)` is at most `a ∑_{r, j ∈ J} h_j(p, σ_r) + b`, the
quenched average (over `p ∼ P`) of its average under the product `⊗_r μ_p` of probability laws is
at most `a n |J| S + b` whenever each `h_j` has quenched one-replica average at most `S`. Used for
the second moment of the energy speed in Talagrand's Proposition 5.5.1, (5.75).

* `MeasureTheory.integral_integral_pi_le_mul_sum_add_of_integrable`: the bound for integrable
  observables;
* `MeasureTheory.integral_integral_pi_le_mul_sum_add`: the case of bounded measurable observables.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Quenched replica average dominated by a sum of single-replica observables.** Let `μ p` be
probability laws, `h j p` observables integrable for `μ p`, and `T p σ ≥ 0` a replica observable
with `T p σ ≤ a ∑_{r, j ∈ J} h_j(p, σ_r) + b`, `a ≥ 0`. If every `h_j` has an integrable
one-replica average `∫ h_j(p, ·) dμ_p` whose quenched average is at most `S`, then the quenched
average of `∫ T(p, ·) d(⊗_r μ_p)` is at most `a (|R| (|J| S)) + b`. No measurability, sign or
bound is needed for `h`. -/
theorem integral_integral_pi_le_mul_sum_add_of_integrable {Ω X R κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Fintype R] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure X} [∀ p, IsProbabilityMeasure (μ p)] {J : Finset κ} {h : κ → Ω → X → ℝ}
    (hI : ∀ j p, Integrable (h j p) (μ p)) {T : Ω → (R → X) → ℝ} (hT0 : ∀ p σ, 0 ≤ T p σ)
    {a b : ℝ} (ha : 0 ≤ a) (hT : ∀ p σ, T p σ ≤ a * ∑ r, ∑ j ∈ J, h j p (σ r) + b)
    (hint : ∀ j ∈ J, Integrable (fun p => ∫ x, h j p x ∂μ p) P) {S : ℝ}
    (hS : ∀ j ∈ J, ∫ p, ∫ x, h j p x ∂μ p ∂P ≤ S) :
    ∫ p, ∫ σ, T p σ ∂(Measure.pi fun _ : R => μ p) ∂P ≤
      a * ((Fintype.card R : ℝ) * (J.card * S)) + b := by
  have hIr : ∀ j p (r : R), Integrable (fun σ : R → X => h j p (σ r))
      (Measure.pi fun _ : R => μ p) := fun j p r =>
    integrable_comp_eval (μ := fun _ : R => μ p) (i := r) (hI j p)
  have hinner : ∀ p, ∫ σ, T p σ ∂(Measure.pi fun _ : R => μ p) ≤
      a * ((Fintype.card R : ℝ) * ∑ j ∈ J, ∫ x, h j p x ∂μ p) + b := fun p => by
    have hb : Integrable (fun σ : R → X => a * ∑ r, ∑ j ∈ J, h j p (σ r) + b)
        (Measure.pi fun _ : R => μ p) :=
      ((integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun j _ =>
        hIr j p r).const_mul a).add (integrable_const b)
    refine (integral_mono_of_nonneg (ae_of_all _ (hT0 p)) hb (ae_of_all _ (hT p))).trans ?_
    rw [integral_add ((integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun j _ =>
      hIr j p r).const_mul a) (integrable_const b), integral_const_mul,
      integral_finsetSum _ fun r _ => integrable_finsetSum _ fun j _ => hIr j p r]
    simp only [integral_finsetSum _ fun j _ => hIr j p _,
      integral_comp_eval (μ := fun _ : R => μ p) (hI _ p).aestronglyMeasurable]
    simp
  have hF : Integrable (fun p => a * ((Fintype.card R : ℝ) * ∑ j ∈ J, ∫ x, h j p x ∂μ p) + b) P :=
    (((integrable_finsetSum _ hint).const_mul _).const_mul a).add (integrable_const b)
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => integral_nonneg (hT0 p)) hF
    (ae_of_all _ hinner)).trans ?_
  rw [integral_add (((integrable_finsetSum _ hint).const_mul _).const_mul a) (integrable_const b),
    integral_const_mul, integral_const_mul, integral_finsetSum _ hint]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have : ∑ j ∈ J, ∫ p, ∫ x, h j p x ∂μ p ∂P ≤ J.card * S := by
    calc _ ≤ ∑ j ∈ J, S := Finset.sum_le_sum hS
      _ = J.card * S := by simp
  gcongr

/-- **Quenched replica average dominated by a sum of bounded observables.** The case of bounded
nonnegative measurable observables `h j p`, for which integrability under the probability laws
`μ p` is automatic. -/
theorem integral_integral_pi_le_mul_sum_add {Ω X R κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Fintype R] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure X} [∀ p, IsProbabilityMeasure (μ p)] {J : Finset κ} {h : κ → Ω → X → ℝ}
    (hm : ∀ j p, Measurable (h j p)) {C : ℝ} (h0 : ∀ j p x, 0 ≤ h j p x)
    (hC : ∀ j p x, h j p x ≤ C) {T : Ω → (R → X) → ℝ} (hT0 : ∀ p σ, 0 ≤ T p σ) {a b : ℝ}
    (ha : 0 ≤ a) (hT : ∀ p σ, T p σ ≤ a * ∑ r, ∑ j ∈ J, h j p (σ r) + b)
    (hint : ∀ j ∈ J, Integrable (fun p => ∫ x, h j p x ∂μ p) P) {S : ℝ}
    (hS : ∀ j ∈ J, ∫ p, ∫ x, h j p x ∂μ p ∂P ≤ S) :
    ∫ p, ∫ σ, T p σ ∂(Measure.pi fun _ : R => μ p) ∂P ≤
      a * ((Fintype.card R : ℝ) * (J.card * S)) + b :=
  integral_integral_pi_le_mul_sum_add_of_integrable
    (fun j p => Integrable.of_bound (C := C) (hm j p).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 _ _ _)]; exact hC _ _ _))
    hT0 ha hT hint hS

end MeasureTheory
