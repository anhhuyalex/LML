/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.BoundedContinuous
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
public import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The mean free energy as a continuous functional of the law of the overlap array

Theorem 1.3 of Panchenko approximates a free energy `𝔼 log ∫ φ (g s) dG(s)`, for a fixed measure `G`
and a centered Gaussian process `g`, by the average of a bounded continuous function of finitely
many overlaps of a sample from `G`. For a random measure `G` that is independent of `g`, the average
of the free energy is therefore a continuous functional of the law of the infinite overlap array of
a sample from `G`. The functional depends only on `φ` and on the covariance function of `g`.

## Main declarations

* `ProbabilityTheory.exists_continuousMap_integral_log_integral_comp`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 1.3, 3.6 and 3.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Topology
open scoped NNReal BoundedContinuousFunction

universe u u' v

namespace ProbabilityTheory

/-- **The mean free energy is a continuous functional of the law of the overlap array.** Let `C` be
a continuous function of the overlap and let `φ > 0` be continuous with `φ x ≤ K e^{|x|}` and
`(φ x)⁻¹ ≤ K' e^{|x|}`. There is a continuous function `Φ` on the laws of infinite arrays with the
following property. Let `G` be a random probability measure on a space `S` with an overlap
`q : S → S → X`, and let `g` be a centered Gaussian process on `S`, independent of `G`, with the
covariance `C (q s t)`. Then the average over `G` of `𝔼 log ∫ φ (g s) dG(s)` is the value of `Φ` at
the law of the array `q (σ l) (σ l')`, where `σ` is a sample from `G`.

This is Theorem 1.3 of Panchenko, applied conditionally on `G`, for all `ε` at the same time. The
book uses the functionals of `φ = 2 cosh` and `φ = exp` in this way in Lemma 3.4 and in the proof of
the Parisi formula (Section 3.6). -/
theorem exists_continuousMap_integral_log_integral_comp {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {C : X → ℝ} (hC : Continuous C) (v : ℝ≥0) {φ : ℝ → ℝ}
    {K K' : ℝ} (hφc : Continuous φ) (hφ : ∀ x, 0 < φ x) (hK : ∀ x, φ x ≤ K * Real.exp |x|)
    (hK' : ∀ x, (φ x)⁻¹ ≤ K' * Real.exp |x|) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (A : Type v) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P →
        (∀ s, ∫ ω, g s ω ∂P = 0) → (∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = C (q s t)) →
        Integrable (fun a => ∫ ω, Real.log (∫ s, φ (g s ω) ∂G a) ∂P) μ ∧
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ∫ ω, Real.log (∫ s, φ (g s ω) ∂G a) ∂P ∂μ := by
  choose m F hF using fun n : ℕ =>
    exists_boundedContinuousFunction_gram_approx_comp_measure.{u, u'} hC v hφc hφ hK hK'
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let F' : ∀ n, (ℕ → ℕ → X) →ᵇ ℝ := fun n =>
    (F n).compContinuous ⟨fun R l l' => R l l', by fun_prop⟩
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → X))
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_forall_eq_of_dist_le
    (fun n => ⟨_, ProbabilityMeasure.continuous_integral_boundedContinuousFunction (F' n)⟩)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨Φ, fun S _ q hq A _ μ _ G _ hG Ω _ P g hgm hg h0 hv hc => ?_⟩
  have hP := hg.isProbabilityMeasure
  let κ : Kernel A S := ⟨G, hG⟩
  have : IsMarkovKernel κ := ⟨fun a => inferInstanceAs (IsProbabilityMeasure (G a))⟩
  have hD : StronglyMeasurable fun a => ∫ ω, Real.log (∫ s, φ (g s ω) ∂G a) ∂P :=
    StronglyMeasurable.integral_comp_integral_kernel (κ := κ) (f := fun _ ω s => φ (g s ω))
      Real.measurable_log.stronglyMeasurable
      (hφc.measurable.comp (hgm.comp (f := fun p : (A × Ω) × S => (p.2, p.1.2))
        (by fun_prop))).stronglyMeasurable
  have hle := fun n a => hF n S (G a) q Ω P g hgm.aemeasurable hg h0 hv hc
  have hJi : ∀ n, Integrable (fun a => ∫ σ : Fin (m n) → S, F n (fun l l' => q (σ l) (σ l'))
      ∂Measure.pi fun _ => G a) μ := fun n => by
    let κ' : Kernel A (Fin (m n) → S) := ⟨fun a => Measure.pi fun _ => G a,
      Measure.measurable_pi_const hG⟩
    have : IsMarkovKernel κ' := ⟨fun a => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩
    refine .of_bound (StronglyMeasurable.integral_kernel (κ := κ')
      ((F n).continuous.stronglyMeasurable.comp_measurable
        (measurable_array_of_uncurry hq))).aestronglyMeasurable ‖F n‖ (ae_of_all _ fun a => ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin (m n) => G a)
      (ae_of_all _ fun σ => (F n).norm_coe_le_norm fun l l' => q (σ l) (σ l'))
  have hDi : Integrable (fun a => ∫ ω, Real.log (∫ s, φ (g s ω) ∂G a) ∂P) μ :=
    ((hJi 0).add (.of_bound (hD.aestronglyMeasurable.sub (hJi 0).aestronglyMeasurable) _
      (ae_of_all μ (hle 0)))).congr (ae_of_all _ fun a => add_sub_cancel _ _)
  refine ⟨hDi, fun Λ hΛ => hΦ _ _ fun n => ?_⟩
  change |_ - ∫ R, F n (fun l l' => R l l') ∂(Λ : Measure (ℕ → ℕ → X))| ≤ _
  rw [integral_map_bind_infinitePi hG hq hΛ (g := F n) (F n).continuous.stronglyMeasurable
    (C := ‖F n‖) fun σ => (F n).norm_coe_le_norm _, ← integral_sub hDi (hJi n)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ fun a =>
    (Real.norm_eq_abs _).trans_le (hle n a))

end ProbabilityTheory
