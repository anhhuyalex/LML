/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.TripleSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Expected replica averages of triple sums

The expected `R`-replica Gibbs average of `r ∑_a ∑_{b ≠ a} ∑_{c ≠ a} f a b c` for bounded jointly
measurable observables `f a b c` is `r` times the triple sum of the expected averages of the
`f a b c`.

* `MeasureTheory.integral_integral_pi_tilted_const_mul_sum_sum_erase_sum_erase`.
* `MeasureTheory.integral_integral_pi_tilted_sub`: additivity of the expected replica average.
-/

@[expose] public section

open Finset MeasureTheory

namespace MeasureTheory

/-- **Expected replica averages commute with triple sums.** -/
theorem integral_integral_pi_tilted_const_mul_sum_sum_erase_sum_erase {Ω α ι R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [Fintype R]
    {μ : Measure α} [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ι → ι → ι → Ω → (R → α) → ℝ}
    (hf : ∀ a b c, Measurable fun p : Ω × (R → α) => f a b c p.1 p.2) {C : ℝ}
    (hfb : ∀ a b c ω σ, |f a b c ω σ| ≤ C) (r : ℝ) :
    ∫ ω, ∫ σ, r * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a, f a b c ω σ
        ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P =
      r * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a,
        ∫ ω, ∫ σ, f a b c ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  have hint (ω : Ω) (a b c : ι) :
      Integrable (fun σ => f a b c ω σ) (Measure.pi fun _ : R => μ.tilted (E ω)) := by
    exact integrable_of_measurable_bound
      ((hf a b c).comp (measurable_const.prodMk measurable_id)) (hfb a b c ω)
  have e1 (ω : Ω) : ∫ σ, r * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a, f a b c ω σ
        ∂(Measure.pi fun _ : R => μ.tilted (E ω)) =
      r * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a,
        ∫ σ, f a b c ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) := by
    rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => hint ω a b c]
    refine congrArg (r * ·) (sum_congr rfl fun a _ => ?_)
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint ω a b c]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => hint ω a b c]
  have hint' (a b c : ι) : Integrable (fun ω => ∫ σ, f a b c ω σ
      ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P :=
    integrable_integral_pi_tilted hE (hf a b c) (hfb a b c)
  simp_rw [e1]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => hint' a b c]
  refine congrArg (r * ·) (sum_congr rfl fun a _ => ?_)
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint' a b c]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => hint' a b c]

/-- **Additivity of the expected replica average** for bounded jointly measurable observables
of `R` replicas (the `R`-replica form of `integral_integral_tilted_sub`). -/
theorem integral_integral_pi_tilted_sub {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype R] {μ : Measure α} [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P] {F G : Ω → (R → α) → ℝ}
    (hF : Measurable fun p : Ω × (R → α) => F p.1 p.2)
    (hG : Measurable fun p : Ω × (R → α) => G p.1 p.2) {MF MG : ℝ}
    (hFb : ∀ ω σ, |F ω σ| ≤ MF) (hGb : ∀ ω σ, |G ω σ| ≤ MG) :
    ∫ ω, ∫ σ, (F ω σ - G ω σ) ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P =
      ∫ ω, ∫ σ, F ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P -
        ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  have hint {H : Ω → (R → α) → ℝ} (hH : Measurable fun p : Ω × (R → α) => H p.1 p.2) {C : ℝ}
      (hb : ∀ ω σ, |H ω σ| ≤ C) (ω : Ω) :
      Integrable (H ω) (Measure.pi fun _ : R => μ.tilted (E ω)) :=
    integrable_of_measurable_bound (hH.comp (measurable_const.prodMk measurable_id)) (hb ω)
  simp_rw [integral_sub (hint hF hFb _) (hint hG hGb _)]
  exact integral_sub (integrable_integral_pi_tilted hE hF hFb)
    (integrable_integral_pi_tilted hE hG hGb)

end MeasureTheory
