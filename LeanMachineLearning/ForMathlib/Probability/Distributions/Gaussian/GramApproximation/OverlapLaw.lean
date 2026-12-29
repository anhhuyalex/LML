/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.UniformLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.BoundedContinuous
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Topology.TietzeExtension
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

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

/-- The case `c = 1` of `exists_continuousMap_integral_log_integral_comp`. -/
private theorem exists_continuousMap_integral_log_integral_comp_of_le_exp_abs {X : Type*}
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
    (fun n => ⟨_, ProbabilityMeasure.continuous_integral (F' n)⟩)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨Φ, fun S _ q hq A _ μ _ G _ hG Ω _ P g hgm hg h0 hv hc => ?_⟩
  have hle := fun n a => hF n S (G a) q Ω P g hgm.aemeasurable hg h0 hv hc
  have hJi : ∀ n, Integrable (fun a => ∫ σ : Fin (m n) → S, F n (fun l l' => q (σ l) (σ l'))
      ∂Measure.pi fun _ => G a) μ := fun n => by
    let κ' : Kernel A (Fin (m n) → S) := ⟨fun a => Measure.pi fun _ => G a,
      Measure.measurable_pi_family fun _ => hG⟩
    have : IsMarkovKernel κ' := ⟨fun a => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩
    refine .of_bound (StronglyMeasurable.integral_kernel (κ := κ')
      ((F n).continuous.stronglyMeasurable.comp_measurable
        (measurable_array_of_uncurry hq))).aestronglyMeasurable ‖F n‖ (ae_of_all _ fun a => ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin (m n) => G a)
      (ae_of_all _ fun σ => (F n).norm_coe_le_norm fun l l' => q (σ l) (σ l'))
  have hε := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨integrable_of_forall_norm_sub_le hε hJi fun n => ae_of_all μ (hle n),
    fun Λ hΛ => hΦ _ _ fun n => ?_⟩
  change |_ - ∫ R, F n (fun l l' => R l l') ∂(Λ : Measure (ℕ → ℕ → X))| ≤ _
  rw [integral_map_bind_infinitePi hG hq hΛ (g := F n) (F n).continuous.stronglyMeasurable
    (C := ‖F n‖) fun σ => (F n).norm_coe_le_norm _]
  exact norm_integral_sub_le_of_forall_norm_sub_le hε hJi (fun n => ae_of_all μ (hle n)) n

/-- **The mean free energy is a continuous functional of the law of the overlap array.** Let `C` be
a continuous function of the overlap and let `φ > 0` be continuous with `φ x ≤ K e^{c |x|}` and
`(φ x)⁻¹ ≤ K' e^{c |x|}`. There is a continuous function `Φ` on the laws of infinite arrays with the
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
    {K K' c : ℝ} (hφc : Continuous φ) (hφ : ∀ x, 0 < φ x) (hK : ∀ x, φ x ≤ K * Real.exp (c * |x|))
    (hK' : ∀ x, (φ x)⁻¹ ≤ K' * Real.exp (c * |x|)) :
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
  -- the field `(max c 1) * g` reduces the growth to the exponent `1`
  set d := max c 1
  have hd : 0 < d := one_pos.trans_le (le_max_right _ _)
  have hK0 : 0 ≤ K := le_of_mul_le_mul_right
    ((zero_mul _).trans_le ((hφ 0).le.trans (hK 0))) (Real.exp_pos _)
  have hK0' : 0 ≤ K' := le_of_mul_le_mul_right
    ((zero_mul _).trans_le ((inv_pos.2 (hφ 0)).le.trans (hK' 0))) (Real.exp_pos _)
  have hexp (x : ℝ) : Real.exp (c * |d⁻¹ * x|) ≤ Real.exp |x| := Real.exp_le_exp.2 <| by
    rw [abs_mul, abs_of_pos (inv_pos.2 hd), ← mul_assoc]
    exact mul_le_of_le_one_left (abs_nonneg x)
      ((mul_inv_le_iff₀ hd).2 ((le_max_left c 1).trans_eq (one_mul d).symm))
  have hdx (x : ℝ) : d⁻¹ * (d * x) = x := inv_mul_cancel_left₀ hd.ne' x
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_integral_log_integral_comp_of_le_exp_abs.{u, u', v}
    (hC.const_mul (d ^ 2)) (⟨d ^ 2, sq_nonneg d⟩ * v) (φ := fun x => φ (d⁻¹ * x)) (by fun_prop)
    (fun _ => hφ _) (fun x => (hK _).trans (mul_le_mul_of_nonneg_left (hexp x) hK0))
    fun x => (hK' _).trans (mul_le_mul_of_nonneg_left (hexp x) hK0')
  refine ⟨Φ, fun S _ q hq A _ μ _ G _ hG Ω _ P g hgm hg h0 hv hc => ?_⟩
  have h := hΦ S q hq A μ G hG Ω P (fun s ω => d * g s ω) (hgm.const_mul d)
    (hg.smul fun _ => d) (fun s => by rw [integral_const_mul, h0, mul_zero])
    (fun s => by
      simp only [mul_pow, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hv s) (sq_nonneg d))
    fun s t => (integral_congr_ae (ae_of_all _ fun ω => by ring)).trans
      ((integral_const_mul (d ^ 2) fun ω => g s ω * g t ω).trans (congrArg _ (hc s t)))
  simpa only [hdx] using h

end ProbabilityTheory
