/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedContinuousComp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CovarianceArrayLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeFieldOverlap
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationEntropy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Topology.TietzeExtension
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SquareIntegrableReweighting
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.ComonotonePair
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PartitionInvariantVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.OverlapLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafField
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence
import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.GaussianCascadeDensity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The mean free energy of one fresh spin

Add one spin `z = ±1` to a perceptron with `N` spins. The new spin meets an external field `e` and a
Gaussian cavity field `g` on the old configurations, and the free energy changes by
`log ⟨cosh (e + g)⟩` and by terms which depend only on the variance of the field. This file computes
the limit of the mean of this number. If the mean of the new spin converges to `m`, then the limit
is the conjugate at the overlap of the field functional with the magnetization `m`, up to `e m` and
the terms of the variance. Without external field the conjugate is the Ising entropy.

In a model with a teacher the new spin enters the linear energy as `(z - m) g`, where `m` is the
overlap with the teacher. So all results are stated for the weight `cosh (e + g) exp (b g)` with a
real number `b`, and `b = 0` is the case above. In the limit the factor `exp (b g)` acts as an
additional external field `b s`, where `s` is the variance of `g` minus the mean covariance of two
replicas.

## Main results

* `SpinGlasses.exists_continuousMap_integral_log_integral_exp`: `𝔼 log ⟨exp (f g)⟩` is a continuous
  function of the law of the arrays (overlap, covariance of `g`), for any Lipschitz function `f`.
* `SpinGlasses.exists_continuousMap_integral_log_integral_cosh`: this function for the weight
  `cosh (e + g) exp (b g)`. Its value at a Ruelle cascade is, up to explicit terms, the field
  functional of the covariance path with the external field `e + b s`.
* `SpinGlasses.exists_continuousMap_integral_exp_tilt`: the same for the averages over replicas
  with the density `exp (f g)`, for any Lipschitz function `f` that is bounded below.
* `SpinGlasses.exists_continuousMap_integral_cosh_tilt_pair`: the same for the average of
  `D(R₁₂) z₁ z₂`, where `z₁` and `z₂` are the new spins of two replicas. Its value at a cascade is
  the integral of `D` against the path of the second moments of the field.
* `SpinGlasses.exists_continuousMap_integral_cosh_tilt_mean`: the same for the mean of the new spin.
  Its value at a cascade is the slope at `e + b s` of the recursion of `log cosh`.
* `SpinGlasses.exists_continuousMap_integral_exp_tilt_overlap`: the same for the average of a
  function of the overlap, for any Lipschitz weight that is bounded below. The weight does not
  change its value at a cascade.
* `SpinGlasses.exists_tendsto_cascade_pair_overlapLaw`: Ruelle cascades approximate the law of the
  pair of an overlap `R` and a nondecreasing function `a(R)`.
* `SpinGlasses.exists_tendsto_stepPathConjugate_eq_of_fresh_spin`: if the covariance of `g` is in
  the limit a nondecreasing function `a` of the overlap `R`, if the new spin is in the limit
  exchangeable with the old ones, and if its mean converges to `m`, then
  `𝔼 log ⟨cosh (e + g) exp (b g)⟩` converges to a number `L`, and the conjugate at the
  magnetization `m` is `L - b² s / 2 - (e + b s) m + (𝔼 R₁₂ a(R₁₂) - a(1)) / 2` at the quantile path
  of `R₁₂`.
* `SpinGlasses.exists_tendsto_stepPathConjugate_eq_of_fresh_spin_dotProduct`: the same for the
  linear field `v z s ⬝ᵥ t` of a standard Gaussian vector `t`, for any disorder `z` and any random
  measure on the states `s`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SpinGlasses

/-- **The mean free energy of a Gaussian field as a functional of the overlap arrays.** Let `f` be a
Lipschitz function. There is a continuous function `Φ` on the laws of arrays of pairs with two
properties.

* Let `G` be a random probability measure on a space `S`, and let `g` be a centered Gaussian process
  on `S`, independent of `G`, whose covariance is the second component of `q` and whose variance is
  at most `v`. Then `𝔼 log ∫ exp (f (g s)) dG(s)` is the value of `Φ` at the law of the array
  `q (σ l) (σ l')`, where `σ` is a sample from `G`.
* If the second component is the overlap `h` of a Ruelle cascade, then the value is the Parisi
  recursion of `f` along the step path of `h`. -/
theorem exists_continuousMap_integral_log_integral_exp (v : ℝ≥0) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ∫ ω, Real.log (∫ s, Real.exp (f (g s ω)) ∂G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Φ Λ = stepPathRecursion f (h r) (r + 1) cascadePartition[r, ζ] fun i => h (i - 1) := by
  have hexp (x y : ℝ) (hy : |y| ≤ |f x|) :
      Real.exp y ≤ Real.exp |f 0| * Real.exp (L * |x|) := by
    have h := (Real.norm_eq_abs _).symm.trans_le (hf.norm_sub_le x 0)
    rw [sub_zero, Real.norm_eq_abs] at h
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [le_abs_self y, abs_sub_abs_le_abs_sub (f x) (f 0)])
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_integral_log_integral_comp.{0, 0, 0}
    (X := ℝ × ℝ) continuous_snd v (φ := fun x => Real.exp (f x))
    (Real.continuous_exp.comp hf.continuous) (fun _ => Real.exp_pos _) (fun x => hexp x _ le_rfl)
    fun x => by rw [← Real.exp_neg]; exact hexp x _ (abs_neg _).le
  have hΦ' := fun (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ) (hqm : Measurable (uncurry q))
      (hq1 : ∀ s, (q s s).2 ≤ v) (A : Type) [MeasurableSpace A] (μ : Measure A)
      [IsProbabilityMeasure μ]
      (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ) (hgm : Measurable (uncurry g))
      (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
      (hgq : ∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) =>
    (hΦ S q hqm A μ G hG Ω P g hgm hg hg0 (fun s => by simpa [sq, hgq] using hq1 s) hgq).2
  refine ⟨Φ, hΦ', fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv G _ hGm hG Λ hΛ => ?_⟩
  have hinc : ∀ p < r, h p ≤ h (p + 1) := fun p hp => hh hp.le hp p.le_succ
  rw [hΦ' _
    (fun α β : Fin r → ℕ => (q (Fin.prefixOverlap α β), h (Fin.prefixOverlap α β)))
    (measurable_of_countable _) (fun α => by
      simpa only [Fin.prefixOverlap_self, Fin.val_last] using hhv) _ cascadeLaw(ζ) G hGm _
    labelLaw(fun _ => gaussianReal 0 1) _ (measurable_from_prod_countable_right fun α => by
      simp only [leafLabel_def, uncurry]; fun_prop)
    (isGaussianProcess_leafField fun p => √(h (p + 1) - h p))
    (integral_leafField fun p => √(h (p + 1) - h p)) (fun α β => by
      simpa [hh0] using integral_sqrt_mul_leafField_mul (q := h) (ψ := id) zero_le_one hinc α β)
    Λ hΛ]
  exact integral_integral_log_integral_exp_cascade hζ0 hζ1 hmono hh hh0 hf hG

/-- The logarithm of the weight `cosh (e + x) * exp (b * x)` of a fresh spin is Lipschitz. -/
private theorem lipschitzWith_log_cosh_add_mul (e b : ℝ) :
    LipschitzWith (1 + ‖b‖₊) fun x => Real.log (Real.cosh (e + x)) + b * x := by
  have h : LipschitzWith 1 fun x => Real.log (Real.cosh (e + x)) := .of_dist_le_mul fun x y => by
    simpa using Real.lipschitzWith_log_cosh.dist_le_mul (e + x) (e + y)
  simpa only [add_zero] using h.add_affine b 0

/-- The weight `cosh (e + x) * exp (b * x)` is bounded below by a positive number if `|b| ≤ 1`. -/
private theorem neg_le_log_cosh_add_mul (e : ℝ) {b : ℝ} (hb : |b| ≤ 1) (x : ℝ) :
    -(Real.log 2 + |e|) ≤ Real.log (Real.cosh (e + x)) + b * x := by
  have h1 := Real.abs_le_log_two_mul_cosh (e + x)
  rw [Real.log_mul two_ne_zero (Real.cosh_pos _).ne'] at h1
  have h2 := (abs_mul b x).trans_le (mul_le_of_le_one_left (abs_nonneg x) hb)
  have h3 := abs_sub_abs_le_abs_sub x (-e)
  rw [sub_neg_eq_add, add_comm x, abs_neg] at h3
  linarith [neg_abs_le (b * x)]

private theorem exp_log_cosh_add_mul (e b x : ℝ) :
    Real.exp (Real.log (Real.cosh (e + x)) + b * x) = Real.cosh (e + x) * Real.exp (b * x) := by
  rw [Real.exp_add, Real.exp_log (Real.cosh_pos _)]

/-- **The mean free energy of a fresh spin as a functional of the overlap arrays.** There is a
continuous function `Φ` on the laws of arrays of pairs with two properties.

* Let `G` be a random probability measure on a space `S`, and let `g` be a centered Gaussian process
  on `S`, independent of `G`, whose covariance is the second component of `q` and whose variance is
  at most `v`. Then `𝔼 log ∫ cosh(e + g s) exp(b g s) dG(s)` is the value of `Φ` at the law of the
  array `q (σ l) (σ l')`, where `σ` is a sample from `G`.
* If the second component is the overlap `h` of a Ruelle cascade with the top value `h r`, then the
  value is the field functional of `h` with the external field `e + b s`, plus `(h r + b² s) / 2`,
  where `s = h r - ∫₀¹ h`. So the factor `exp(b g)` acts as an additional external field. -/
theorem exists_continuousMap_integral_log_integral_cosh (v : ℝ≥0) (e b : ℝ) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ∫ ω, Real.log (∫ s, Real.cosh (e + g s ω) * Real.exp (b * g s ω) ∂G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Φ Λ = isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1))
            (e + b * (h r - ∫ u in (0 : ℝ)..1,
              stepPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u)) +
          (h r + b ^ 2 * (h r - ∫ u in (0 : ℝ)..1,
            stepPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u)) / 2 := by
  obtain ⟨Φ, hΦ, hΦc⟩ :=
    exists_continuousMap_integral_log_integral_exp v (lipschitzWith_log_cosh_add_mul e b)
  simp only [exp_log_cosh_add_mul] at hΦ
  refine ⟨Φ, hΦ, fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv G _ hGm hG Λ hΛ => ?_⟩
  refine (hΦc hζ0 hζ1 hmono hh hh0 hhv hGm hG Λ hΛ).trans ?_
  have hL : LipschitzWith 1 fun x => Real.log (Real.cosh (x + e)) := .of_dist_le_mul fun x y => by
    simpa using Real.lipschitzWith_log_cosh.dist_le_mul (x + e) (y + e)
  have hLb := hL.add_affine b 0
  have hf : (fun x => Real.log (Real.cosh (e + x)) + b * x) =
      fun x => Real.log (Real.cosh (x + e)) + (b * x + 0) := by simp only [add_comm e, add_zero]
  rw [hf, stepPathRecursion_cascade hLb.continuous.measurable hLb.isBigO_one_add_abs hζ0 hζ1 hmono
    hh hh0, parisiRecursion_add_affine hL.continuous.measurable hL.isBigO_one_add_abs,
    parisiRecursion_comp_add_const (fun x => Real.log (Real.cosh x))]
  rw [isingFieldFunctionalWithField_cascade,
    sum_mul_sq_sqrt_sub_eq_sub_integral_stepPath hζ0 hζ1 hmono hh hh0]
  ring_nf

/-- **Replicas with a Gaussian weight.** Let `f` be a Lipschitz function that is bounded below. The
average of a bounded continuous function `F` of the first components of `q` and of the fields at
finitely many replicas, under the density `exp (f g)`, is a continuous function of the law of the
arrays. At a cascade, the field is a sum over the levels. -/
theorem exists_continuousMap_integral_exp_tilt (v : ℝ≥0) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {κ : ℝ} (hκ : ∀ x, κ ≤ f x) {n : ℕ}
    {F : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ a, ∫ ω, (∫ s, Real.exp (f (g s ω)) ∂G a)⁻¹ ^ n *
            ∫ σ : Fin n → S, F (fun k l => (q (σ k) (σ l)).1, fun k => g (σ k) ω) *
              ∏ k, Real.exp (f (g (σ k) ω)) ∂Measure.pi (fun _ => G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Ψ Λ = ∫ u, ∫ ℓ, (∫ α, ∏ i : Unit, Real.exp (f (∑ p : Fin r, √(h (p + 1) - h p) *
            leafLabel ℓ α p i)) ∂G u)⁻¹ ^ Fintype.card (Fin n) *
          ∫ σ : Fin n → Fin r → ℕ, F (fun k l => q (Fin.prefixOverlap (σ k) (σ l)),
            fun k => ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p ()) *
            ∏ k, ∏ i : Unit, Real.exp (f (∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i))
              ∂Measure.pi (fun _ => G u)
          ∂labelLaw(fun _ => Measure.pi fun _ : Unit => gaussianReal 0 1) ∂cascadeLaw(ζ) := by
  have hfc := hf.continuous
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_integral_tilted_pi_gaussian_of_integral_sq_le.{0, 0, 0}
    (X := ℝ × ℝ) (O := ℝ) (κ := Unit) (R := Fin n) continuous_fst
    (covK := fun x _ _ => x.2) (by fun_prop) (A := fun y => Real.exp (f (y ()))) (by fun_prop)
    (Real.exp_pos κ) (fun y => Real.exp_le_exp.2 (hκ _))
    (Real.exp |f 0| ^ 2 * (2 * Real.exp (v * (2 * L) ^ 2 / 2)))
    (F := fun p => F (p.1, fun k => p.2 k ())) (by fun_prop)
    ((abs_nonneg _).trans (hM 0)) fun p => hM _
  have hsq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
      (h0 : ∫ ω, Z ω ∂P = 0) (hv : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
      Integrable (fun ω => Real.exp (f (Z ω)) ^ 2) P ∧ ∫ ω, Real.exp (f (Z ω)) ^ 2 ∂P ≤
        Real.exp |f 0| ^ 2 * (2 * Real.exp (v * (2 * L) ^ 2 / 2)) := by
    have := (hZ.hasSubgaussianMGF_of_integral_sq_le h0 hv).integrable_and_integral_abs_comp_pow_le
      (g := fun x => Real.exp (f x)) (by fun_prop) (Real.exp_pos |f 0|).le (c := L) (fun x => by
        rw [← Real.exp_add, Real.abs_exp]
        have h := (Real.norm_eq_abs _).symm.trans_le (hf.norm_sub_le x 0)
        rw [sub_zero, Real.norm_eq_abs] at h
        exact Real.exp_le_exp.2 (by linarith [le_abs_self (f x - f 0), le_abs_self (f 0)])) 2
    simpa only [Real.abs_exp, Nat.cast_ofNat, Real.toNNReal_coe] using this
  have hΨ' := fun (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ) (hqm : Measurable (uncurry q))
      (hq1 : ∀ s, (q s s).2 ≤ v) (A : Type) [MeasurableSpace A] (μ : Measure A)
      [IsProbabilityMeasure μ]
      (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S × Unit → Ω → ℝ)
      (hgm : Measurable (uncurry g))
      (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
      (hgq : ∀ s t i j, ∫ ω, g (s, i) ω * g (t, j) ω ∂P = (q s t).2) =>
    have h2 (s : S) : ∫ ω, g (s, ()) ω ^ 2 ∂P ≤ v := by simpa [sq, hgq] using hq1 s
    hΨ S q hqm A μ G hG Ω P g hgm hg hg0 hgq
      (fun s => (hsq (hg.hasGaussianLaw_eval _) (hg0 _) (h2 s)).1)
      fun s => (hsq (hg.hasGaussianLaw_eval _) (hg0 _) (h2 s)).2
  refine ⟨Ψ, fun S _ q hqm hq1 A _ μ _ G _ hG Ω _ P g hgm hg hg0 hgq Λ hΛ => ?_,
    fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv G _ hGm hG Λ hΛ => ?_⟩
  · simpa using hΨ' S q hqm hq1 A μ G hG Ω P (fun x => g x.1) (by
      exact hgm.comp (measurable_fst.fst.prodMk measurable_snd)) (hg.comp_right Prod.fst)
      (fun x => hg0 x.1) (fun s t _ _ => hgq s t) Λ hΛ
  · rw [hΨ' _
      (fun α β : Fin r → ℕ => (q (Fin.prefixOverlap α β), h (Fin.prefixOverlap α β)))
      (measurable_of_countable _) (fun α => by
        simpa only [Fin.prefixOverlap_self, Fin.val_last] using hhv) _ cascadeLaw(ζ) G hGm _
      labelLaw(fun _ => Measure.pi fun _ : Unit => gaussianReal 0 1)
      (fun x ℓ => ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ x.1 p x.2)
      (measurable_from_prod_countable_right fun x => by
        simp only [leafLabel_def, uncurry]; fun_prop)
      (isGaussianProcess_leafField_pi fun p => √(h (p + 1) - h p))
      (integral_leafField_pi fun p => √(h (p + 1) - h p))
      (fun α β i j => by simpa using integral_sqrt_leafField_pi_mul hh hh0 α β i j) Λ hΛ]
    simp

/-- **The product of two fresh spins as a functional of the overlap arrays.** Let `D` be a bounded
continuous function. There is a continuous function `Ψ` on the laws of arrays of pairs with two
properties.

* For `G` and `g` as in `exists_continuousMap_integral_log_integral_cosh`, the value of `Ψ` at the
  law of the array `q (σ l) (σ l')` is the mean of `D(q₁₂) tanh(e + g σ₁) tanh(e + g σ₂)` under two
  replicas with the density proportional to `cosh (e + g) exp (b g)`. This is the mean of
  `D(q₁₂) z₁ z₂` for the spins `z₁` and `z₂` of the two replicas at the new coordinate.
* For a Ruelle cascade with the pair of overlaps `(q, h)`, the value is the integral of `D` of the
  path of `q` against the path of the second moments of `h` with the external field
  `e + b (h r - ∫₀¹ h)`. -/
theorem exists_continuousMap_integral_cosh_tilt_pair (v : ℝ≥0) (e : ℝ) {b : ℝ} (hb : |b| ≤ 1)
    (D : ℝ →ᵇ ℝ) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ a, ∫ ω, (∫ s, Real.cosh (e + g s ω) * Real.exp (b * g s ω) ∂G a)⁻¹ ^ 2 *
            ∫ σ : Fin 2 → S, D (q (σ 0) (σ 1)).1 *
              (Real.tanh (e + g (σ 0) ω) * Real.tanh (e + g (σ 1) ω)) *
                ∏ k, (Real.cosh (e + g (σ k) ω) * Real.exp (b * g (σ k) ω))
                  ∂Measure.pi (fun _ => G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        MonotoneOn q (Iic r) → q 0 = 0 →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Ψ Λ = ∫ u in (0 : ℝ)..1,
          D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) *
            stepPathVariation (fieldDerivSecondMomentWithField (e + b * (h r - ∫ u in (0 : ℝ)..1,
              stepPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u)))
                (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u := by
  have ht (x : ℝ) : |Real.tanh x| ≤ 1 := (Real.abs_tanh_lt_one x).le
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_continuousMap_integral_exp_tilt v
    (lipschitzWith_log_cosh_add_mul e b) (neg_le_log_cosh_add_mul e hb) (n := 2)
    (F := fun x => D (x.1 0 1) * (Real.tanh (e + x.2 0) * Real.tanh (e + x.2 1))) (M := ‖D‖)
    (by have := Real.continuous_tanh; fun_prop) fun x => by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (D.norm_coe_le_norm _) (mul_le_mul (ht _) (ht _) (abs_nonneg _) zero_le_one)
        (by positivity) (norm_nonneg D)).trans_eq (by ring)
  simp only [exp_log_cosh_add_mul] at hΨ hΨc
  exact ⟨Ψ, hΨ, fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv hq hq0 G _ hGm hG Λ hΛ =>
    (hΨc hζ0 hζ1 hmono hh hh0 hhv hGm hG Λ hΛ).trans
      (integral_cascade_tilt_cosh_pair_eq hζ0 hζ1 hmono hh hh0 hq hq0 hGm
        hG (K := Fin 2) D e b (k := 0) (l := 1) (by simp) ())⟩

/-- **The mean of a fresh spin as a functional of the overlap arrays.** There is a continuous
function `Ψ` on the laws of arrays of pairs with two properties.

* For `G` and `g` as in `exists_continuousMap_integral_log_integral_cosh`, the value of `Ψ` at the
  law of the array `q (σ l) (σ l')` is the mean of
  `∫ sinh(e + g) exp(b g) dG / ∫ cosh(e + g) exp(b g) dG`. This is the mean of the new spin.
* For a Ruelle cascade with the covariance `h`, the value is the slope at `e + b (h r - ∫₀¹ h)`
  of the recursion of `log cosh` along `h`. -/
theorem exists_continuousMap_integral_cosh_tilt_mean (v : ℝ≥0) (e : ℝ) {b : ℝ} (hb : |b| ≤ 1) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ a, ∫ ω, (∫ s, Real.sinh (e + g s ω) * Real.exp (b * g s ω) ∂G a) /
            ∫ s, Real.cosh (e + g s ω) * Real.exp (b * g s ω) ∂G a ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Ψ Λ = deriv (parisiRecursion (fun x => Real.log (Real.cosh x)) (r + 1)
          cascadePartition[r, ζ] fun i => √(h (i + 1 - 1) - h (i - 1)))
            (e + b * (h r - ∫ u in (0 : ℝ)..1,
              stepPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u)) := by
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_continuousMap_integral_exp_tilt v
    (lipschitzWith_log_cosh_add_mul e b) (neg_le_log_cosh_add_mul e hb) (n := 1)
    (F := fun x => Real.tanh (e + x.2 0)) (M := 1)
    (by have := Real.continuous_tanh; fun_prop) fun x => (Real.abs_tanh_lt_one _).le
  simp only [exp_log_cosh_add_mul] at hΨ hΨc
  refine ⟨Ψ, fun S _ q hqm hq1 A _ μ _ G _ hG Ω _ P g hgm hg hg0 hgq Λ hΛ => ?_,
    fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv G _ hGm hG Λ hΛ =>
      (hΨc hζ0 hζ1 hmono hh hh0 hhv hGm hG Λ hΛ).trans
        (integral_cascade_tilt_cosh_mean_eq hζ0 hζ1 hmono hh hh0 hGm hG (K := Fin 1) e b 0 ())⟩
  rw [hΨ S q hqm hq1 A μ G hG Ω P g hgm hg hg0 hgq Λ hΛ]
  refine integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun ω => ?_))
  have h1 := (measurePreserving_funUnique (G a) (Fin 1)).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) S).measurableEmbedding
      fun s => Real.sinh (e + g s ω) * Real.exp (b * g s ω)
  simp only [pow_one, div_eq_inv_mul, Fin.prod_univ_one, ← h1]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (Real.tanh_mul_cosh _))

/-- **A Gaussian weight does not change the law of the overlap.** Let `D` be a bounded continuous
function, and let `f` be a Lipschitz function that is bounded below, for example the function
`x ↦ log cosh (e + x)` of a fresh spin. The average of `D` of the overlap of two replicas, under the
density `exp (f g)`, is a continuous function of the law of the arrays. At a Ruelle cascade the
value is the average without the density, which is the integral of `D` of the overlap path. -/
theorem exists_continuousMap_integral_exp_tilt_overlap (v : ℝ≥0) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {κ : ℝ} (hκ : ∀ x, κ ≤ f x) (D : ℝ →ᵇ ℝ) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ a, ∫ ω, (∫ s, Real.exp (f (g s ω)) ∂G a)⁻¹ ^ 2 *
            ∫ σ : Fin 2 → S, D (q (σ 0) (σ 1)).1 *
              ∏ k, Real.exp (f (g (σ k) ω)) ∂Measure.pi (fun _ => G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        MonotoneOn q (Iic r) → q 0 = 0 →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Ψ Λ = ∫ u in (0 : ℝ)..1,
          D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) := by
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_continuousMap_integral_exp_tilt v hf hκ (n := 2)
    (F := fun x => D (x.1 0 1)) (M := ‖D‖) (by fun_prop) fun x => D.norm_coe_le_norm _
  refine ⟨Ψ, hΨ, fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv hq hq0 G _ hGm hG Λ hΛ =>
    (hΨc hζ0 hζ1 hmono hh hh0 hhv hGm hG Λ hΛ).trans ?_⟩
  have key := integral_cascade_tilt_gaussian_overlap_eq hζ0 hζ1 (fun p => √(h (p + 1) - h p))
    (f := fun _ : Unit => f) (hf.continuous.measurable.comp measurable_snd) (fun _ => hf) hmono
    (fun _ : Unit => ()) hG
    (K := Fin 2) (F := fun Q => D (q (Q 0 1)))
    (C := ‖D‖) fun Q => D.norm_coe_le_norm _
  simp only [Real.exp_sum] at key
  rw [Fintype.card_fin]
  exact key.trans (integral_cascade_overlap_eq_integral_stepPath hζ0 hζ1 hmono hq hq0 hGm hG
    (K := Fin 2) D (by simp))

/-- If step paths converge almost everywhere to a path `p` with values in `[0, 1]`, and `E` is a
bounded continuous function with `E x = x D x` on `[-1, 1]`, then the integrals of `E` along the
step paths converge to `∫ D(p) p`. -/
theorem tendsto_integral_stepPath_of_eq_mul_self {D E : ℝ →ᵇ ℝ}
    (hE : ∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) {k : ℕ → ℕ}
    {ζ q : ℕ → ℕ → ℝ} (hq : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n => stepPath (k n) (ζ n) (q n) u) atTop (𝓝 (p u))) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, E (stepPath (k n) (ζ n) (q n) u)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, D (p u) * p u)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [← setIntegral_congr_fun measurableSet_Ioo fun u hu =>
    hE _ (Icc_subset_Icc_left (by norm_num) (hp.mem_Icc u hu))]
  exact E.tendsto_integral_comp_of_ae_tendsto (.of_forall fun n =>
    (measurable_stepPath _ _ _).aestronglyMeasurable) hq

/-- If step paths with the same last value `C` converge almost everywhere, then the differences of
the last value and of the integral converge. -/
theorem tendsto_sub_integral_stepPath_of_ae_tendsto {k : ℕ → ℕ} {ζ h : ℕ → ℕ → ℝ} {C : ℝ}
    (hh : ∀ n, IsStepPath (k n) (ζ n) (h n)) (hC : ∀ n, h n (k n) = C) {f : ℝ → ℝ}
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n => stepPath (k n) (ζ n) (h n) u) atTop (𝓝 (f u))) :
    Tendsto (fun n => h n (k n) - ∫ u in (0 : ℝ)..1, stepPath (k n) (ζ n) (h n) u) atTop
      (𝓝 (C - ∫ u in (0 : ℝ)..1, f u)) := by
  simp only [hC, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact (tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (measurable_stepPath _ _ _).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun u => (Real.norm_of_nonneg ((hh n).stepPath_nonneg u)).trans_le
      (((hh n).stepPath_le u).trans_eq (hC n))) hlim).const_sub C

/-- **Ruelle cascades approximate a pair of synchronized overlaps.** Let `Λ'` be the law of an array
of pairs. Suppose that the first component `R` has a law `Γ` with the Ghirlanda–Guerra identities
and the diagonal `1`, and that the second component is positive semidefinite and equal to `a(R)` off
the diagonal and to `a 1` on it, where `a` is nondecreasing and `0 ≤ a 0`. Then `Λ'` is the limit of
the laws of the pairs `(q₁, q₂)` of overlaps in cascades. The step paths of `q₁` and `q₂` converge
almost everywhere to the quantile path `p` of `Γ` and to `a ∘ p`. The function `a` need not be
continuous. -/
theorem exists_tendsto_cascade_pair_overlapLaw {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    (hpsd2 : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)),
      (Matrix.of fun k k' => (X k k').2).PosSemidef)
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ (r : ℕ → ℕ) (ζ q₁ q₂ : ℕ → ℕ → ℝ)
      (G : ∀ n, Kernel ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) (Fin (r n) → ℕ))
      (Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)),
      (∀ n, IsMarkovKernel (G n)) ∧ (∀ n, ∀ p < r n, 0 < ζ n p) ∧ (∀ n, ∀ p < r n, ζ n p < 1) ∧
      (∀ n, StrictMonoOn (ζ n) (Iio (r n))) ∧ (∀ n, MonotoneOn (q₁ n) (Iic (r n))) ∧
      (∀ n, q₁ n 0 = 0) ∧ (∀ n, MonotoneOn (q₂ n) (Iic (r n))) ∧ (∀ n, q₂ n 0 = 0) ∧
      (∀ n, q₂ n (r n) = a 1) ∧
      (∀ n, ∀ᵐ u ∂cascadeLaw(ζ n), ∀ α, G n u {α} = (∏ p, leafLabel u α p) /
        ∑' β : Fin (r n) → ℕ, ∏ p, leafLabel u β p) ∧
      (∀ n, (Λ n : Measure (ℕ → ℕ → ℝ × ℝ)) =
        ((cascadeLaw(ζ n)).bind fun u => Measure.infinitePi fun _ : ℕ => G n u).map
          (fun σ k k' => (q₁ n (Fin.prefixOverlap (σ k) (σ k')),
            q₂ n (Fin.prefixOverlap (σ k) (σ k'))))) ∧
      Tendsto Λ atTop (𝓝 Λ') ∧
      (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => stepPath (r n + 1)
        cascadePartition[r n, ζ n] (fun i => q₁ n (i - 1)) u) atTop (𝓝 (p u))) ∧
      ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => stepPath (r n + 1)
        cascadePartition[r n, ζ n] (fun i => q₂ n (i - 1)) u) atTop (𝓝 (a (p u))) := by
  obtain ⟨ΓS, θ₁, θ₂, hGG, hθ₁c, hθ₂c, hθ₁m, hθ₂m, hθ₁0, hθ₂0, hθ₁1, hθ₂1, hΘΓ'⟩ :=
    exists_isGhirlandaGuerraOverlapLaw_map_prodMk_eq hΓ hΛΓ ha ha0 haΛ hpsd2
  let Θ : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ × ℝ := fun R k k' => (θ₁ (R k k'), θ₂ (R k k'))
  have hΘ : Continuous Θ := by fun_prop
  have hΘΓ : ΓS.map Θ = Λ' := ProbabilityMeasure.toMeasure_injective hΘΓ'
  have h01 : Measurable fun R : ℕ → ℕ → ℝ => R 0 1 := by fun_prop
  -- the quantile paths of `S` and of `R = θ₁(S)`
  obtain ⟨P', hP'⟩ := exists_isQuantilePath hGG
  have hpP : p =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u => θ₁ (P' u) := by
    refine hp.ae_eq (hP'.comp hθ₁m hθ₁0.ge hθ₁1.le ?_)
    rw [← hΛΓ, ← hΘΓ', Measure.map_map (by fun_prop) hΘ.measurable,
      Measure.map_map h01 (by fun_prop)]
    rfl
  have haP : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), θ₂ (P' u) = a (p u) := by
    have h1 : ∀ᵐ R ∂(ΓS : Measure (ℕ → ℕ → ℝ)), θ₂ (R 0 1) = a (θ₁ (R 0 1)) :=
      (ae_of_ae_map hΘ.measurable.aemeasurable (hΘΓ'.symm ▸ haΛ)).mono fun R hR =>
        (hR 0).1 1 zero_ne_one
    filter_upwards [hP'.ae_comp (measurableSet_eq_fun hθ₂c.measurable
      (ha.measurable.comp hθ₁c.measurable)) h1, hpP] with u hu hu'
    exact hu.trans (congrArg a hu'.symm)
  -- approximation by cascades
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hGG
  choose hΓg r ζ q' hζ0 hζ1 hmono hq hq0 hqr hq01 using h
  have hqm' := fun n => (hq n).monotoneOn
  have hstep := fun n => isStepPath_cascade (hζ0 n) (hζ1 n) (hmono n) (hqm' n) (hq0 n)
  have hquant := fun n => isQuantilePath_cascade (hζ0 n) (hζ1 n) (hmono n) (hqm' n) (hq0 n) (hqr n)
    (hq01 n)
  have hlimP := IsQuantilePath.ae_tendsto hΓ' hquant hP'
  have hΓΘ : Tendsto (fun n => (Γ' n).map Θ) atTop (𝓝 Λ') := by
    rw [← hΘΓ]
    exact ((ProbabilityMeasure.continuous_map hΘ).tendsto ΓS).comp hΓ'
  have hker (n : ℕ) := exists_kernel_cascade_of_map_apply_zero_one_eq (hζ0 n) (hζ1 n) (hmono n)
    (hqm' n) (hq0 n) (by simpa only [hqr n] using hΓg n) (hq01 n)
  choose G' hGp hG' hΓeq using hker
  have hlaw (n : ℕ) : ((Γ' n).map Θ : Measure (ℕ → ℕ → ℝ × ℝ)) =
      ((cascadeLaw(ζ n)).bind fun u => Measure.infinitePi fun _ : ℕ => G' n u).map
        (fun σ k k' => ((θ₁ ∘ q' n) (Fin.prefixOverlap (σ k) (σ k')),
          (θ₂ ∘ q' n) (Fin.prefixOverlap (σ k) (σ k')))) := by
    change (Γ' n : Measure (ℕ → ℕ → ℝ)).map Θ = _
    rw [hΓeq n, Measure.map_map hΘ.measurable (measurable_array_of_uncurry
      (K := fun α β : Fin (r n) → ℕ => q' n (Fin.prefixOverlap α β)) (measurable_of_countable _))]
    rfl
  have hq'P := ae_tendsto_stepPath_comp hstep hθ₁m hθ₁c hθ₁0 hlimP
  have ha_p := ae_tendsto_stepPath_comp hstep hθ₂m hθ₂c hθ₂0 hlimP
  exact ⟨r, ζ, fun n => θ₁ ∘ q' n, fun n => θ₂ ∘ q' n, G', fun n => (Γ' n).map Θ, hGp, hζ0, hζ1,
    hmono, fun n => hθ₁m.comp_monotoneOn (hqm' n), fun n => by simp only [comp_apply, hq0, hθ₁0],
    fun n => hθ₂m.comp_monotoneOn (hqm' n), fun n => by simp only [comp_apply, hq0, hθ₂0],
    fun n => by simp only [comp_apply, hqr, hθ₂1], hG', hlaw, hΓΘ,
    by filter_upwards [hq'P, hpP] with u h1 h2 using h2 ▸ h1,
    by filter_upwards [ha_p, haP] with u h1 h2 using h2 ▸ h1⟩

/-- **The increment of the free energy at a fresh spin is at least the entropy.** Let `G i` be
random probability measures, and let `g i` be centered Gaussian processes with bounded variances.
Let `Λ i` be the law of the array of the pairs (overlap, covariance of `g i`) of a sample from
`G i`. Assume:

* `Λ i` converges to `Λ'`, and the first component `R` of `Λ'` has a law `Γ` with the
  Ghirlanda–Guerra identities and the diagonal `1`;
* under `Λ'`, the second component is `a(R)` off the diagonal and `a 1` on it, where `a` is
  nondecreasing and `0 ≤ a 0`;
* the mean of the new spin with the weight `cosh (e + g i) exp (b g i)` converges to `m`;
* under the law of two replicas with the density `cosh (e + g i) exp (b g i)`, the difference of the
  means of `D(R₁₂) z₁ z₂`, for the new spins `z₁` and `z₂`, and of `E(R₁₂)` tends to `0`, for all
  bounded continuous `D` and `E` with `E x = x D x` on `[-1, 1]`. This is the exchangeability of the
  new spin with the old ones.

Then `𝔼 log ∫ cosh(e + g i s) exp(b g i s) dG i(s)` converges to a number `L`. Let
`s = a 1 - 𝔼 a(R₁₂)`. The conjugate of the field functional at the magnetization `m` is
`L - b² s / 2 - (e + b s) m + (𝔼 R₁₂ a(R₁₂) - a 1) / 2` at the quantile path of the overlap. For
`e = b = 0` and `m = 0` this conjugate is the Ising entropy. A model with a teacher has `b = -m`. -/
theorem exists_tendsto_stepPathConjugate_eq_of_fresh_spin {ι : Type*} {l : Filter ι} [l.NeBot]
    {S A Ω : ι → Type} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (Ω i)] {q : ∀ i, S i → S i → ℝ × ℝ}
    (hqm : ∀ i, Measurable (uncurry (q i))) {v : ℝ≥0} (hv : ∀ i s, (q i s s).2 ≤ v)
    {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i)) {P : ∀ i, Measure (Ω i)}
    {g : ∀ i, S i → Ω i → ℝ} (hgm : ∀ i, Measurable (uncurry (g i)))
    (hg : ∀ i, IsGaussianProcess (g i) (P i)) (hg0 : ∀ i s, ∫ ω, g i s ω ∂P i = 0)
    (hgq : ∀ i s t, ∫ ω, g i s ω * g i t ω ∂P i = (q i s t).2)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => q i (σ k) (σ k'))
    {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} (hlim : Tendsto Λ l (𝓝 Λ'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    {e b m : ℝ} (hb : |b| ≤ 1) (hmean : Tendsto (fun i => ∫ a, ∫ ω, (∫ s, Real.sinh (e + g i s ω) *
      Real.exp (b * g i s ω) ∂G i a) /
      ∫ s, Real.cosh (e + g i s ω) * Real.exp (b * g i s ω) ∂G i a
        ∂P i ∂μ i) l (𝓝 m))
    (hexch : ∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
      Tendsto (fun i => (∫ a, ∫ ω, (∫ s, Real.cosh (e + g i s ω) *
          Real.exp (b * g i s ω) ∂G i a)⁻¹ ^ 2 *
        ∫ σ : Fin 2 → S i, D (q i (σ 0) (σ 1)).1 *
          (Real.tanh (e + g i (σ 0) ω) * Real.tanh (e + g i (σ 1) ω)) *
            ∏ k, (Real.cosh (e + g i (σ k) ω) * Real.exp (b * g i (σ k) ω))
              ∂Measure.pi (fun _ => G i a) ∂P i ∂μ i) -
        ∫ a, ∫ ω, (∫ s, Real.cosh (e + g i s ω) *
          Real.exp (b * g i s ω) ∂G i a)⁻¹ ^ 2 *
          ∫ σ : Fin 2 → S i, E (q i (σ 0) (σ 1)).1 *
            ∏ k, (Real.cosh (e + g i (σ k) ω) * Real.exp (b * g i (σ k) ω))
              ∂Measure.pi (fun _ => G i a) ∂P i ∂μ i) l (𝓝 0))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ L : ℝ, Tendsto (fun i => ∫ a, ∫ ω, Real.log (∫ s, Real.cosh (e + g i s ω) *
        Real.exp (b * g i s ω) ∂G i a) ∂P i ∂μ i) l
        (𝓝 L) ∧
      stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p =
        ((L - b ^ 2 * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ))) / 2 -
          (e + b * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)))) * m +
            (∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1) / 2 : ℝ) : EReal) := by
  have hpsd2 := ae_posSemidef_of_tendsto_gaussian_covariance_array continuous_snd hqm hg hgq hΛ hlim
  -- approximation by cascades
  obtain ⟨r, ζ, q₁, q₂, G', Λn, hGp, hζ0, hζ1, hmono, hm₁, hq₁0, hm₂, hq₂0, htop, hG', hlaw, hΛn,
    hq₁P, hq₂P⟩ := exists_tendsto_cascade_pair_overlapLaw hΓ hΛΓ ha ha0 haΛ hpsd2 hp
  have hL (F : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ)) := (F.continuous.tendsto Λ').comp hlim
  have hLn (F : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ)) := (F.continuous.tendsto Λ').comp hΛn
  -- the values of the two functionals
  set V : ℝ≥0 := max v (a 1).toNNReal
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_continuousMap_integral_log_integral_cosh V e b
  obtain ⟨Ψ₁, hΨ₁, hΨ₁c⟩ := exists_continuousMap_integral_cosh_tilt_mean V e hb
  choose Ψ hΨ hΨc using exists_continuousMap_integral_cosh_tilt_pair V e hb
  choose Ψ' hΨ' hΨc' using exists_continuousMap_integral_exp_tilt_overlap V
    (lipschitzWith_log_cosh_add_mul e b) (neg_le_log_cosh_add_mul e hb)
  simp only [exp_log_cosh_add_mul] at hΨ'
  have hvV (i : ι) (s) : (q i s s).2 ≤ V := (hv i s).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  have haV (n : ℕ) : q₂ n (r n) ≤ V := (htop n).trans_le (by simp [V, Real.coe_toNNReal'])
  have hΨΛ (D : ℝ →ᵇ ℝ) : Ψ D Λ' = ∫ u in (0 : ℝ)..1, D (p u) * p u := by
    obtain ⟨E, hE⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_boundedContinuousFunction_eqOn
      (f := fun x => D x * x) (by fun_prop)
    have h1 : Ψ D Λ' = Ψ' E Λ' := sub_eq_zero.1 <| tendsto_nhds_unique ((hL _).sub (hL _)) <|
      (hexch D E hE).congr fun i => (congrArg₂ (· - ·)
        (hΨ D _ _ (hqm i) (hvV i) _ _ _ (hG i) _ _ _ (hgm i) (hg i) (hg0 i) (hgq i) _ (hΛ i))
        (hΨ' E _ _ (hqm i) (hvV i) _ _ _ (hG i) _ _ _ (hgm i) (hg i) (hg0 i) (hgq i) _ (hΛ i))).symm
    exact h1.trans (tendsto_nhds_unique (hLn _)
      ((tendsto_integral_stepPath_of_eq_mul_self hE hp.isMonotonePath hq₁P).congr fun n =>
        (hΨc' E (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n) (haV n) (hm₁ n) (hq₁0 n)
          (G' n).measurable (hG' n) _ (hlaw n)).symm))
  refine ⟨Φ Λ', (hL Φ).congr fun i =>
    hΦ _ _ (hqm i) (hvV i) _ _ _ (hG i) _ _ _ (hgm i) (hg i) (hg0 i) (hgq i) _ (hΛ i), ?_⟩
  have hm : Ψ₁ Λ' = m := tendsto_nhds_unique (hL Ψ₁) (hmean.congr fun i =>
    (hΨ₁ _ _ (hqm i) (hvV i) _ _ _ (hG i) _ _ _ (hgm i) (hg i) (hg0 i) (hgq i) _ (hΛ i)).symm)
  -- the external fields of the cascades
  have hstep := fun n => isStepPath_cascade (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n)
  have hs := tendsto_sub_integral_stepPath_of_ae_tendsto hstep htop hq₂P
  simp only [Nat.add_sub_cancel, hp.integral_comp (φ := a) ha.measurable.stronglyMeasurable] at hs
  have hc := (hLn Φ).sub (((hs.const_mul (b ^ 2)).const_add (a 1)).div_const 2)
  refine (stepPathConjugate_magnetizationFieldFunctional_eq_of_tendsto
    ((hs.const_mul b).const_add e) hstep (fun n => (htop n).le) hp.isMonotonePath
    (p' := fun n => stepPath (r n + 1) cascadePartition[r n, ζ n] fun i => q₁ n (i - 1))
    (fun n => (measurable_stepPath _ _ _).aemeasurable) hq₁P (fun D => ?_) ha.measurable hq₂P
    ?_ (hc.congr fun n => ?_)).trans ?_
  · exact hΨΛ D ▸ (hLn (Ψ D)).congr fun n => hΨc D (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n)
      (haV n) (hm₁ n) (hq₁0 n) (G' n).measurable (hG' n) _ (hlaw n)
  · exact hm ▸ (hLn Ψ₁).congr fun n =>
      hΨ₁c (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n) (haV n) (G' n).measurable (hG' n) _ (hlaw n)
  · rw [comp_apply, hΦc (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n) (haV n)
      (G' n).measurable (hG' n) _ (hlaw n), htop, add_sub_cancel_right]
  · rw [hp.integral_comp (φ := fun x => a x * x)
      (ha.measurable.mul measurable_id).stronglyMeasurable]
    exact congrArg _ (by simp only [mul_comm (a _)]; ring)

/-- **The fresh spin in a linear Gaussian field.** This is
`exists_tendsto_stepPathConjugate_eq_of_fresh_spin` for the field `v z s ⬝ᵥ t` of a state `s`,
where the disorder `z` has any law `μ i`, the state has any random law `G i z`, and `t` is a
standard Gaussian vector independent of `z` and `s`. The array consists of the overlaps `R z s s'`
and of the products `v z s ⬝ᵥ v z s'`, which are the covariances of the field for the same
disorder. -/
theorem exists_tendsto_stepPathConjugate_eq_of_fresh_spin_dotProduct {ι : Type*} {l : Filter ι}
    [l.NeBot] {S A K : ι → Type} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, Fintype (K i)] {R : ∀ i, A i → S i → S i → ℝ}
    (hR : ∀ i, Measurable fun x : (A i × S i) × S i => R i x.1.1 x.1.2 x.2)
    {v : ∀ i, A i → S i → K i → ℝ} (hv : ∀ i, Measurable (uncurry (v i))) {V : ℝ≥0}
    (hV : ∀ i z s, v i z s ⬝ᵥ v i z s ≤ V) {μ : ∀ i, Measure (A i)}
    [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i z, IsProbabilityMeasure (G i z)] (hG : ∀ i, Measurable (G i))
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
      (μ i).bind fun z => (Measure.infinitePi fun _ : ℕ => G i z).map
        fun σ k k' => (R i z (σ k) (σ k'), v i z (σ k) ⬝ᵥ v i z (σ k')))
    {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} (hlim : Tendsto Λ l (𝓝 Λ'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    {e b m : ℝ} (hb : |b| ≤ 1)
    (hmean : Tendsto (fun i => ∫ z, ∫ t,
      (∫ s, Real.sinh (e + v i z s ⬝ᵥ t) * Real.exp (b * v i z s ⬝ᵥ t) ∂G i z) /
      ∫ s, Real.cosh (e + v i z s ⬝ᵥ t) * Real.exp (b * v i z s ⬝ᵥ t) ∂G i z
        ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 m))
    (hexch : ∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
      Tendsto (fun i => (∫ z, ∫ t, (∫ s, Real.cosh (e + v i z s ⬝ᵥ t) *
          Real.exp (b * v i z s ⬝ᵥ t) ∂G i z)⁻¹ ^ 2 *
        ∫ σ : Fin 2 → S i, D (R i z (σ 0) (σ 1)) *
          (Real.tanh (e + v i z (σ 0) ⬝ᵥ t) * Real.tanh (e + v i z (σ 1) ⬝ᵥ t)) *
            ∏ k, (Real.cosh (e + v i z (σ k) ⬝ᵥ t) * Real.exp (b * v i z (σ k) ⬝ᵥ t))
              ∂Measure.pi (fun _ => G i z)
              ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) -
        ∫ z, ∫ t, (∫ s, Real.cosh (e + v i z s ⬝ᵥ t) *
          Real.exp (b * v i z s ⬝ᵥ t) ∂G i z)⁻¹ ^ 2 *
          ∫ σ : Fin 2 → S i, E (R i z (σ 0) (σ 1)) *
            ∏ k, (Real.cosh (e + v i z (σ k) ⬝ᵥ t) * Real.exp (b * v i z (σ k) ⬝ᵥ t))
              ∂Measure.pi (fun _ => G i z)
              ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 0))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ L : ℝ, Tendsto (fun i => ∫ z, ∫ t, Real.log (∫ s, Real.cosh (e + v i z s ⬝ᵥ t) *
        Real.exp (b * v i z s ⬝ᵥ t) ∂G i z)
        ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 L) ∧
      stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p =
        ((L - b ^ 2 * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ))) / 2 -
          (e + b * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)))) * m +
            (∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1) / 2 : ℝ) : EReal) := by
  -- the state of the fresh spin is the pair of the disorder and of the state
  let q : ∀ i, A i × S i → A i × S i → ℝ × ℝ := fun i x x' =>
    (R i x.1 x.2 x'.2, v i x.1 x.2 ⬝ᵥ v i x'.1 x'.2)
  have hvs (i : ι) (z : A i) : Measurable (v i z) := (hv i).comp measurable_prodMk_left
  have hRs (i : ι) (z : A i) : Measurable (uncurry (R i z)) :=
    (hR i).comp (by fun_prop : Measurable fun x : S i × S i => ((z, x.1), x.2))
  have hvm (i : ι) : Measurable fun x : A i × S i => v i x.1 x.2 := hv i
  have hqm (i : ι) : Measurable (uncurry (q i)) := by
    have h1 : Measurable fun x : (A i × S i) × A i × S i => R i x.1.1 x.1.2 x.2.2 :=
      (hR i).comp (by fun_prop : Measurable fun x : (A i × S i) × A i × S i => (x.1, x.2.2))
    have h2 (k : K i) : Measurable fun x : A i × S i => v i x.1 x.2 k :=
      (measurable_pi_apply k).comp (hv i)
    exact h1.prodMk (Finset.measurable_fun_sum _ fun k _ =>
      ((h2 k).comp measurable_fst).mul ((h2 k).comp measurable_snd))
  have hGm (i : ι) := Measure.measurable_map_of_measurable_of_measurable_uncurry (hG i)
    (Φ := Prod.mk) measurable_id
  have hGp (i : ι) (z : A i) : IsProbabilityMeasure ((G i z).map (Prod.mk z)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 inferInstance
  -- averages for the law of the pair are averages for the law of the state
  have hcosh (i : ι) (z : A i) (t : K i → ℝ) :
      ∫ x, Real.cosh (e + v i x.1 x.2 ⬝ᵥ t) * Real.exp (b * v i x.1 x.2 ⬝ᵥ t)
          ∂(G i z).map (Prod.mk z) =
        ∫ s, Real.cosh (e + v i z s ⬝ᵥ t) * Real.exp (b * v i z s ⬝ᵥ t) ∂G i z :=
    integral_map measurable_prodMk_left.aemeasurable
      (Measurable.aestronglyMeasurable (by simp only [dotProduct]; fun_prop))
  have hsinh (i : ι) (z : A i) (t : K i → ℝ) :
      ∫ x, Real.sinh (e + v i x.1 x.2 ⬝ᵥ t) * Real.exp (b * v i x.1 x.2 ⬝ᵥ t)
          ∂(G i z).map (Prod.mk z) =
        ∫ s, Real.sinh (e + v i z s ⬝ᵥ t) * Real.exp (b * v i z s ⬝ᵥ t) ∂G i z :=
    integral_map measurable_prodMk_left.aemeasurable
      (Measurable.aestronglyMeasurable (by simp only [dotProduct]; fun_prop))
  have fresh := exists_tendsto_stepPathConjugate_eq_of_fresh_spin (l := l) hqm (v := V)
    (fun i x => hV i x.1 x.2) (μ := μ) hGm (g := fun i x t => v i x.1 x.2 ⬝ᵥ t)
    (P := fun i => Measure.pi fun _ : K i => gaussianReal 0 1)
    (fun i => by simp only [dotProduct]; fun_prop)
    (fun i => ⟨fun I => hasGaussianLaw_dotProduct_family fun x : I => v i x.val.1 x.val.2⟩)
    (fun i x => integral_dotProduct_pi_gaussianReal _)
    (fun i x x' => integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _)
    (fun i => (hΛ i).trans (Measure.bind_map_array_infinitePi_prodMk (hGm i) (hqm i))) hlim hΓ hΛΓ
    ha ha0 haΛ (e := e) (b := b) (m := m) hb (by simpa only [hcosh, hsinh] using hmean)
    (fun D E hE => (hexch D E hE).congr fun i => ?_) hp
  · simpa only [hcosh] using fresh
  · simp only [hcosh]
    congr! 7 with z t z t
    all_goals
      rw [integral_pi_map (fun _ => measurable_prodMk_left) (Measurable.aestronglyMeasurable ?_)]
      have h1 : Measurable fun σ : Fin 2 → A i × S i => (q i (σ 0) (σ 1)).1 :=
        ((hqm i).comp (by fun_prop : Measurable fun σ : Fin 2 → A i × S i => (σ 0, σ 1))).fst
      simp only [dotProduct]
      fun_prop

end SpinGlasses
