/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.BoundedContinuous
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Two free energies as a continuous functional of the law of the overlap array

Theorem 1.3 of Panchenko approximates the difference
`𝔼 log ∫ 2 cosh (z s) dG(s) - 𝔼 log ∫ exp (y s) dG(s)` for a fixed measure `G` by the average of a
bounded continuous function of finitely many overlaps of a sample from `G`. For a random measure `G`
that is independent of the Gaussian fields `z` and `y`, the average of this difference is therefore
a continuous functional of the law of the infinite overlap array of a sample from `G`. The
functional depends only on the covariance functions of the fields.

## Main declarations

* `ProbabilityTheory.measurable_integral_log_integral_comp`: the mean free energy is a measurable
  function of the measure.
* `ProbabilityTheory.exists_continuousMap_integral_log_two_cosh_sub_integral_log_exp`: the
  continuous functional.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 1.3, 3.6 and 3.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Topology
open scoped NNReal BoundedContinuousFunction

universe u u' v

namespace ProbabilityTheory

/-- The mean free energy `𝔼 log ∫ φ (g s) dG(s)` depends measurably on the measure `G`. -/
theorem measurable_integral_log_integral_comp {A S Ω : Type*} [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {G : A → Measure S}
    [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {g : S → Ω → ℝ} (hg : Measurable (uncurry g)) :
    Measurable fun a => ∫ ω, Real.log (∫ s, φ (g s ω) ∂G a) ∂P := by
  let κ : Kernel (A × Ω) S := ⟨fun p => G p.1, hG.comp measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (G p.1))⟩
  have h : StronglyMeasurable fun p : A × Ω => ∫ s, φ (g s p.2) ∂κ p :=
    StronglyMeasurable.integral_kernel_prod_right (f := fun (p : A × Ω) s => φ (g s p.2))
      (hφ.comp (hg.comp (f := fun q : (A × Ω) × S => (q.2, q.1.2))
        (by fun_prop))).stronglyMeasurable
  exact (Measurable.stronglyMeasurable (f := fun p : A × Ω => Real.log (∫ s, φ (g s p.2) ∂κ p))
    (Real.measurable_log.comp h.measurable)).integral_prod_right'.measurable

/-- **The difference of the two free energies is a continuous functional of the law of the overlap
array.** Let `Cz`, `Cy` be continuous functions of the overlap. There is a continuous function `Φ`
on the laws of infinite arrays with the following property. Let `G` be a random probability measure
on a space `S` with an overlap `q : S → S → X`, and let `z`, `y` be centered Gaussian processes on
`S`, independent of `G`, with the covariances `Cz (q s t)` and `Cy (q s t)`. Then
`𝔼 log ∫ 2 cosh (z s) dG(s) - 𝔼 log ∫ exp (y s) dG(s)` is the value of `Φ` at the law of the array
`q (σ l) (σ l')`, where `σ` is a sample from `G`.

This is Theorem 1.3 of Panchenko, applied conditionally on `G`, for all `ε` at the same time. The
book uses it in this way in Lemma 3.4 and in the proof of the Parisi formula (Section 3.6). -/
theorem exists_continuousMap_integral_log_two_cosh_sub_integral_log_exp {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {Cz Cy : X → ℝ} (hCz : Continuous Cz) (hCy : Continuous Cy)
    (vz vy : ℝ≥0) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (A : Type v) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (z : S → Ω → ℝ)
          (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') (y : S → Ω' → ℝ),
        Measurable (uncurry z) → IsGaussianProcess z P →
        (∀ s, ∫ ω, z s ω ∂P = 0) → (∀ s, ∫ ω, z s ω ^ 2 ∂P ≤ vz) →
        (∀ s t, ∫ ω, z s ω * z t ω ∂P = Cz (q s t)) →
        Measurable (uncurry y) → IsGaussianProcess y P' →
        (∀ s, ∫ ω, y s ω ∂P' = 0) → (∀ s, ∫ ω, y s ω ^ 2 ∂P' ≤ vy) →
        (∀ s t, ∫ ω, y s ω * y t ω ∂P' = Cy (q s t)) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ((∫ ω, Real.log (∫ s, 2 * Real.cosh (z s ω) ∂G a) ∂P) -
            ∫ ω, Real.log (∫ s, Real.exp (y s ω) ∂G a) ∂P') ∂μ := by
  choose m F hF using fun n : ℕ =>
    exists_boundedContinuousFunction_gram_approx_two_cosh_exp_measure.{u, u'} hCz hCy vz vy
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let F' : ∀ n, (ℕ → ℕ → X) →ᵇ ℝ := fun n =>
    (F n).compContinuous ⟨fun R l l' => R l l', by fun_prop⟩
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → X))
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_forall_eq_of_abs_sub_le
    (fun n => ⟨_, ProbabilityMeasure.continuous_integral_boundedContinuousFunction (F' n)⟩)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨Φ, fun S _ q hq A _ μ _ G _ hG Ω _ P z Ω' _ P' y hzm hz hz0 hzv hzc hym hy hy0 hyv hyc Λ
    hΛ => hΦ _ _ fun n => ?_⟩
  have hP := hz.isProbabilityMeasure
  have hP' := hy.isProbabilityMeasure
  have hD := (measurable_integral_log_integral_comp (P := P) hG (φ := fun x => 2 * Real.cosh x)
    (by fun_prop) hzm).sub (measurable_integral_log_integral_comp (P := P') hG
      Real.measurable_exp hym)
  have hint := integral_map_bind_infinitePi hG hq hΛ (g := F n)
    (F n).continuous.stronglyMeasurable (C := ‖F n‖) fun σ => (F n).norm_coe_le_norm _
  have hle := fun a => hF n S (G a) q Ω P z Ω' P' y hzm.aemeasurable hz hz0 hzv hzc
    hym.aemeasurable hy hy0 hyv hyc
  have hJ : Measurable fun a => ∫ σ : Fin (m n) → S, F n (fun l l' => q (σ l) (σ l'))
      ∂Measure.pi fun _ => G a := by
    let κ : Kernel A (Fin (m n) → S) := ⟨fun a => Measure.pi fun _ => G a,
      Measure.measurable_pi_const hG⟩
    have : IsMarkovKernel κ := ⟨fun a => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩
    exact (StronglyMeasurable.integral_kernel (κ := κ)
      ((F n).continuous.stronglyMeasurable.comp_measurable
        (measurable_array_of_uncurry hq))).measurable
  have hJi : Integrable (fun a => ∫ σ : Fin (m n) → S, F n (fun l l' => q (σ l) (σ l'))
      ∂Measure.pi fun _ => G a) μ := .of_bound hJ.aestronglyMeasurable ‖F n‖
    (ae_of_all _ fun a => by
      simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin (m n) => G a)
        (ae_of_all _ fun σ => (F n).norm_coe_le_norm fun l l' => q (σ l) (σ l')))
  have hDi := (hJi.add (.of_bound (hD.sub hJ).aestronglyMeasurable _ (ae_of_all μ hle))).congr
    (ae_of_all _ fun a => add_sub_cancel _ _)
  change |_ - ∫ R, F n (fun l l' => R l l') ∂(Λ : Measure (ℕ → ℕ → X))| ≤ _
  rw [hint]
  refine (congrArg abs (integral_sub hDi hJi).symm).trans_le ?_
  refine (norm_integral_le_of_norm_le_const (ae_of_all μ fun a =>
    (Real.norm_eq_abs _).trans_le (hle a))).trans_eq ?_
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]

end ProbabilityTheory
