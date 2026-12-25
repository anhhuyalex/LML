/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurability of the logarithm of an exponential moment under a random measure

Let `G ω` be a probability measure that depends measurably on `ω`, and let `u s y` be a jointly
measurable function. Then `log ∫ s, exp (u s y) ∂G ω` is jointly measurable in `ω` and `y`, and its
mean over `y` is a measurable function of `ω`. For a Gibbs measure `G ω`, this is the change of the
free energy if a term `u · y` with an independent disorder `y` is added to the energy.

## Main results

* `ProbabilityTheory.measurable_log_integral_exp_of_measurable_measure`
* `ProbabilityTheory.integrable_log_integral_exp_prod`
* `ProbabilityTheory.measurable_integral_log_integral_exp`
* `ProbabilityTheory.abs_integral_log_integral_exp_le`
* `ProbabilityTheory.integral_log_integral_exp_prod_eq`: conditioning on one of two independent
  components of `y`.
* `ProbabilityTheory.tendsto_integral_log_integral_exp_prod`: the limit of the means, if it is
  known for each value of the first component.
-/

@[expose] public section

open MeasureTheory Function Filter
open scoped Topology

namespace ProbabilityTheory

variable {S Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Y]
  {G : Ω → Measure S} [∀ ω, IsProbabilityMeasure (G ω)] (hG : Measurable G) {u : S → Y → ℝ}
  (hu : Measurable (uncurry u))
include hG hu

/-- The logarithm of the exponential moment of `u · y` under a random probability measure `G ω` is
jointly measurable in `ω` and `y`. -/
theorem measurable_log_integral_exp_of_measurable_measure :
    Measurable fun p : Ω × Y => Real.log (∫ s, Real.exp (u s p.2) ∂G p.1) := by
  have : IsMarkovKernel (Kernel.mk G hG) := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (G ω))⟩
  exact (StronglyMeasurable.integral_kernel_prod_right'
    (κ := (Kernel.mk G hG).comap Prod.fst measurable_fst)
    (f := fun p : (Ω × Y) × S => Real.exp (u p.2 p.1.2))
    (hu.comp (by fun_prop : Measurable fun p : (Ω × Y) × S =>
      (p.2, p.1.2))).exp.stronglyMeasurable).measurable.log

/-- The logarithm of the exponential moment of a bounded function `u · y` under a random probability
measure is integrable in the pair of the measure and `y`. -/
theorem integrable_log_integral_exp_prod {C : ℝ} (hC : ∀ s y, |u s y| ≤ C) (μ : Measure (Ω × Y))
    [IsFiniteMeasure μ] :
    Integrable (fun p : Ω × Y => Real.log (∫ s, Real.exp (u s p.2) ∂G p.1)) μ :=
  .of_bound (measurable_log_integral_exp_of_measurable_measure hG hu).aestronglyMeasurable C
    (ae_of_all _ fun p => abs_log_integral_exp_le_of_ae_abs_le hu.of_uncurry_right.aemeasurable
      (ae_of_all _ fun s => hC s p.2))

/-- The mean over `y` of the logarithm of the exponential moment of `u · y` is a measurable function
of the random measure. -/
theorem measurable_integral_log_integral_exp (ρ : Measure Y) [SFinite ρ] :
    Measurable fun ω => ∫ y, Real.log (∫ s, Real.exp (u s y) ∂G ω) ∂ρ :=
  (measurable_log_integral_exp_of_measurable_measure hG hu).stronglyMeasurable.integral_prod_right'
    |>.measurable

omit [MeasurableSpace Ω] [∀ ω, IsProbabilityMeasure (G ω)] hG in
/-- The mean over `y` of the logarithm of the exponential moment of `u · y` is at most `sup |u|` in
absolute value. -/
theorem abs_integral_log_integral_exp_le (P : Measure S) [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ s y, |u s y| ≤ C) (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    |∫ y, Real.log (∫ s, Real.exp (u s y) ∂P) ∂ρ| ≤ C := by
  simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := fun y => Real.log (∫ s, Real.exp (u s y) ∂P))
      (ae_of_all ρ fun y => abs_log_integral_exp_le_of_ae_abs_le hu.of_uncurry_right.aemeasurable
        (ae_of_all _ fun s => hC s y))

omit hG hu in
/-- **Conditioning on the type.** Let `y = (θ, x)` have independent components with the laws `ν` and
`κ`. The mean of `log ∫ s, exp (u s (θ, x)) ∂G ω` over all variables is the mean over `θ` of the
means over `ω` and `x`, and these are bounded and depend measurably on `θ`. -/
theorem integral_log_integral_exp_prod_eq {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (hG : Measurable G) {u : S → Θ × X → ℝ} (hu : Measurable (uncurry u)) {C : ℝ}
    (hC : ∀ s y, |u s y| ≤ C) (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (κ : Measure X) [IsProbabilityMeasure κ] :
    ∫ ω, ∫ y, Real.log (∫ s, Real.exp (u s y) ∂G ω) ∂ν.prod κ ∂μ =
      ∫ θ, ∫ ω, ∫ x, Real.log (∫ s, Real.exp (u s (θ, x)) ∂G ω) ∂κ ∂μ ∂ν ∧
    AEStronglyMeasurable
      (fun θ => ∫ ω, ∫ x, Real.log (∫ s, Real.exp (u s (θ, x)) ∂G ω) ∂κ ∂μ) ν ∧
    ∀ θ, |∫ ω, ∫ x, Real.log (∫ s, Real.exp (u s (θ, x)) ∂G ω) ∂κ ∂μ| ≤ C := by
  have hm := measurable_log_integral_exp_of_measurable_measure hG hu
  let J (q : Θ × Ω) : ℝ := ∫ x, Real.log (∫ s, Real.exp (u s (q.1, x)) ∂G q.2) ∂κ
  have hJ : StronglyMeasurable J := StronglyMeasurable.integral_prod_right'
    (f := fun q : (Θ × Ω) × X => Real.log (∫ s, Real.exp (u s (q.1.1, q.2)) ∂G q.1.2))
    (hm.comp (by fun_prop : Measurable fun q : (Θ × Ω) × X =>
      (q.1.2, (q.1.1, q.2)))).stronglyMeasurable
  have hu' θ : Measurable (uncurry fun s x => u s (θ, x)) :=
    hu.comp (by fun_prop : Measurable fun p : S × X => (p.1, (θ, p.2)))
  have hJb (q : Θ × Ω) : |J q| ≤ C :=
    abs_integral_log_integral_exp_le (hu' q.1) (G q.2) (fun s x => hC s (q.1, x)) κ
  refine ⟨?_, hJ.integral_prod_right'.aestronglyMeasurable, fun θ => by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => J (θ, ω))
      (ae_of_all _ fun ω => hJb (θ, ω))⟩
  rw [integral_integral_swap (f := fun θ ω => J (θ, ω))
    (.of_bound hJ.aestronglyMeasurable C (ae_of_all _ hJb))]
  exact integral_congr_ae (ae_of_all _ fun ω => integral_prod _
    (.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable C (ae_of_all _ fun y =>
      abs_log_integral_exp_le_of_ae_abs_le hu.of_uncurry_right.aemeasurable
        (ae_of_all _ fun s => hC s y))))

omit hG hu in
/-- **The limit for a random type.** In the situation of `integral_log_integral_exp_prod_eq`, let
the measures and the functions depend on an index. If the means for almost every fixed type `θ`
converge to `V θ`, then the means over all variables converge to the mean of `V`. -/
theorem tendsto_integral_log_integral_exp_prod {ι Θ : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {S Ω X : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)] [MeasurableSpace Θ]
    {G : ∀ i, Ω i → Measure (S i)} [∀ i ω, IsProbabilityMeasure (G i ω)]
    (hG : ∀ i, Measurable (G i)) {u : ∀ i, S i → Θ × X i → ℝ}
    (hu : ∀ i, Measurable (uncurry (u i))) {C : ℝ} (hC : ∀ i s y, |u i s y| ≤ C)
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {κ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (κ i)] {V : Θ → ℝ}
    (hV : ∀ᵐ θ ∂ν, Tendsto (fun i => ∫ ω, ∫ x, Real.log (∫ s, Real.exp (u i s (θ, x)) ∂G i ω)
      ∂κ i ∂μ i) l (𝓝 (V θ))) :
    Tendsto (fun i => ∫ ω, ∫ y, Real.log (∫ s, Real.exp (u i s y) ∂G i ω) ∂ν.prod (κ i) ∂μ i) l
      (𝓝 (∫ θ, V θ ∂ν)) := by
  have h (i : ι) := integral_log_integral_exp_prod_eq (hG i) (hu i) (hC i) (μ i) ν (κ i)
  simp only [(h _).1]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun i => (h i).2.1) (.of_forall fun i => ae_of_all _ (h i).2.2)
    (integrable_const C) hV

end ProbabilityTheory
