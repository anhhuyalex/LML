/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAverageContinuity
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Random log-partition functions along a square-root path

Let `ρ ω` be random probability measures, `A ω` and `C ω` integrable functions, and `u` a
function which is bounded above and has a bounded derivative. Consider
`φ t = 𝔼 log ∫ exp (u (√t A + √(1 - t) C)) dρ`. This is the interpolation of the cavity method,
where `ρ` is a Gibbs measure and `A`, `C` are Gaussian fields.

The derivative at a fixed `ω` is proved for a potential on a normed space. The energies of the
interpolating systems of the perceptron are of this form: the potential is `(S, y) ↦ V S + y` for
the fields `S` of the constraints and the energy `y` of the spins in the external field.

## Main results

* `MeasureTheory.hasDerivAt_log_integral_exp_comp_sqrt_path`: the derivative of
  `log ∫ exp (U (√t A + √(1 - t) C)) dμ` for a potential `U` on a normed space.
* `MeasureTheory.hasDerivAt_log_integral_exp_sqrt_path`: the case of a potential on `ℝ`.
* `MeasureTheory.continuousOn_integral_log_integral_exp_sqrt_path`: `φ` is continuous on `[0, 1]`,
  if the log-partition functions have an integrable bound.
* `MeasureTheory.integrable_and_hasDerivAt_integral_log_integral_exp_sqrt_path`: the derivative of
  `φ` on `(0, 1)`, if the tilted averages of `|A| + |C|` have an integrable bound.
-/

public section

open Filter Topology Set

namespace MeasureTheory

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- **Derivative of a log-partition function along a square-root path.** Let `U` be a differentiable
potential on a normed space with `‖U'‖ ≤ D`, let `μ` be a nonzero finite measure and let `A`, `C` be
integrable. If `U ≤ B` along the path `√s A + √(1 - s) C`, then
`s ↦ log ∫ exp (U (√s A + √(1 - s) C)) ∂μ` has at `t ∈ (0, 1)` the derivative
`∫ U'(√t A + √(1 - t) C) (A / (2 √t) - C / (2 √(1 - t)))` against the Gibbs measure. -/
theorem hasDerivAt_log_integral_exp_comp_sqrt_path {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {U : F → ℝ}
    {U' : F → F →L[ℝ] ℝ} {B D : ℝ} (hU : ∀ x, HasFDerivAt U (U' x) x) (hD : ∀ x, ‖U' x‖ ≤ D)
    {A C : α → F} (hA : Integrable A μ) (hC : Integrable C μ)
    (hB : ∀ᵐ a ∂μ, ∀ s ∈ Ioo (0 : ℝ) 1, U (√s • A a + √(1 - s) • C a) ≤ B) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => Real.log (∫ a, Real.exp (U (√s • A a + √(1 - s) • C a)) ∂μ))
      (∫ a, U' (√t • A a + √(1 - t) • C a) ((1 / (2 * √t)) • A a - (1 / (2 * √(1 - t))) • C a)
        ∂μ.tilted (fun a => U (√t • A a + √(1 - t) • C a))) t := by
  obtain ⟨δ, hδ, hδt⟩ := exists_Ioo_nhds_bound ht
  have hI {s : ℝ} (hs : s ∈ Ioo (t - δ) (t + δ)) : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨hδ.trans_le (hδt s hs).1, by linarith [(hδt s hs).2]⟩
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun x => (hU x).continuousAt
  have hm (s : ℝ) : AEStronglyMeasurable (fun a => U (√s • A a + √(1 - s) • C a)) μ :=
    hUc.comp_aestronglyMeasurable
      ((hA.aestronglyMeasurable.const_smul _).add (hC.aestronglyMeasurable.const_smul _))
  have hd (a : α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :=
    (hU (√s • A a + √(1 - s) • C a)).comp_hasDerivAt s
      (hasDerivAt_sqrt_smul_add_sqrt_one_sub_smul hs.1.ne' hs.2.ne (A a) (C a))
  refine hasDerivAt_log_integral_exp_of_dominated (μ := μ)
    (Ioo_mem_nhds (by linarith) (by linarith : t < t + δ))
    (.of_forall fun s => (hm s).aemeasurable.exp.aestronglyMeasurable)
    (integrable_exp_of_ae_le (hm t).aemeasurable (hB.mono fun a h => h t ht))
    ((((hA.norm.add hC.norm).div_const (2 * √δ)).const_mul D).mul_const (Real.exp B)) ?_
    (ae_of_all _ fun a s hs => hd a (hI hs))
  filter_upwards [hB] with a ha s hs
  exact abs_mul_exp_le ((U' _).le_of_opNorm_le_of_le (hD _)
    (norm_one_div_two_sqrt_smul_sub_le hδ (hδt s hs).1 (hδt s hs).2 _ _)) (ha s (hI hs))

/-- **Derivative of a square-root interpolation log-partition function.** For a differentiable
potential `u ≤ B` with `|u'| ≤ D₁`, a nonzero finite measure `μ` and integrable `A, C`, the function
`s ↦ log ∫ exp (u (√s A + √(1 - s) C)) ∂μ` has at `t ∈ (0, 1)` the derivative
`∫ (A / (2 √t) - C / (2 √(1 - t))) u' (√t A + √(1 - t) C)` against the corresponding Gibbs
measure. -/
theorem hasDerivAt_log_integral_exp_sqrt_path {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {u : ℝ → ℝ} {B D₁ : ℝ} (hu : Differentiable ℝ u) (hB : ∀ x, u x ≤ B)
    (hD : ∀ x, |deriv u x| ≤ D₁) {A C : α → ℝ} (hA : Integrable A μ) (hC : Integrable C μ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => Real.log (∫ x, Real.exp (u (√s * A x + √(1 - s) * C x)) ∂μ))
      (∫ x, (A x / (2 * √t) - C x / (2 * √(1 - t))) * deriv u (√t * A x + √(1 - t) * C x)
        ∂μ.tilted (fun x => u (√t * A x + √(1 - t) * C x))) t := by
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_div_mul_eq_div] using
    hasDerivAt_log_integral_exp_comp_sqrt_path (fun x => (hu x).hasDerivAt.hasFDerivAt)
      (fun x => (ContinuousLinearMap.norm_toSpanSingleton _).trans_le (hD x)) hA hC
      (ae_of_all _ fun _ _ _ => hB _) ht

/-- **Continuity of a random log-partition function along a square-root path**, including the
endpoints, if the logarithms of the partition functions have an integrable bound. No integrability
of `A` and `C` is needed. -/
theorem continuousOn_integral_log_integral_exp_sqrt_path {P : Measure Ω} {ρ : Ω → Measure α}
    [∀ ω, IsProbabilityMeasure (ρ ω)] {A C : Ω → α → ℝ} {u : ℝ → ℝ} {B : ℝ} (hu : Continuous u)
    (hB : ∀ x, u x ≤ B) (hAm : ∀ ω, Measurable (A ω)) (hCm : ∀ ω, Measurable (C ω))
    {s : Set ℝ} (hm : ∀ t ∈ s, AEStronglyMeasurable (fun ω =>
      Real.log (∫ x, Real.exp (u (√t * A ω x + √(1 - t) * C ω x)) ∂ρ ω)) P)
    {b : Ω → ℝ} (hb : Integrable b P) (hbd : ∀ t ∈ s, ∀ᵐ ω ∂P,
      |Real.log (∫ x, Real.exp (u (√t * A ω x + √(1 - t) * C ω x)) ∂ρ ω)| ≤ b ω) :
    ContinuousOn (fun t => ∫ ω, Real.log
      (∫ x, Real.exp (u (√t * A ω x + √(1 - t) * C ω x)) ∂ρ ω) ∂P) s :=
  continuousOn_of_dominated hm hbd hb (ae_of_all _ fun ω => Continuous.continuousOn <|
    continuous_iff_continuousAt.2 fun t => tendsto_log_integral_exp_of_dominated
      (g := fun _ => Real.exp B) (.of_forall fun t => (hu.measurable.comp
        (((hAm ω).const_mul _).add ((hCm ω).const_mul _))).exp.aestronglyMeasurable)
      (integrable_const _) (.of_forall fun t => ae_of_all _ fun x => Real.exp_le_exp.2 (hB _))
      (ae_of_all _ fun x => Continuous.tendsto (by fun_prop) t))

/-- **Differentiation of a random log-partition function along a square-root path.** Let `u` be
bounded above with a bounded derivative and `A ω`, `C ω` integrable for the probability measures
`ρ ω`. Suppose that the averages of `|A ω| + |C ω|` under the tilted measures are at most `b ω`,
uniformly in the time, with `b` integrable. Then the mean of
`log ∫ exp (u (√t A + √(1 - t) C)) dρ` may be differentiated under the expectation. -/
theorem integrable_and_hasDerivAt_integral_log_integral_exp_sqrt_path {P : Measure Ω}
    {ρ : Ω → Measure α} [∀ ω, IsProbabilityMeasure (ρ ω)] {A C : Ω → α → ℝ} {u : ℝ → ℝ} {B D₁ : ℝ}
    (hu : Differentiable ℝ u) (hB : ∀ x, u x ≤ B) (hD : ∀ x, |deriv u x| ≤ D₁)
    (hAm : ∀ ω, Measurable (A ω)) (hCm : ∀ ω, Measurable (C ω))
    (hA : ∀ ω, Integrable (A ω) (ρ ω)) (hC : ∀ ω, Integrable (C ω) (ρ ω))
    {b : Ω → ℝ} (hb : Integrable b P)
    (hbd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ ω, ∫ x, (|A ω x| + |C ω x|)
      ∂(ρ ω).tilted (fun x => u (√s * A ω x + √(1 - s) * C ω x)) ≤ b ω)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ s ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable (fun ω =>
      Real.log (∫ x, Real.exp (u (√s * A ω x + √(1 - s) * C ω x)) ∂ρ ω)) P)
    (hi : Integrable (fun ω =>
      Real.log (∫ x, Real.exp (u (√t * A ω x + √(1 - t) * C ω x)) ∂ρ ω)) P) :
    Integrable (fun ω => ∫ x, (A ω x / (2 * √t) - C ω x / (2 * √(1 - t))) *
      deriv u (√t * A ω x + √(1 - t) * C ω x)
      ∂(ρ ω).tilted (fun x => u (√t * A ω x + √(1 - t) * C ω x))) P ∧
    HasDerivAt (fun s => ∫ ω, Real.log
        (∫ x, Real.exp (u (√s * A ω x + √(1 - s) * C ω x)) ∂ρ ω) ∂P)
      (∫ ω, ∫ x, (A ω x / (2 * √t) - C ω x / (2 * √(1 - t))) *
        deriv u (√t * A ω x + √(1 - t) * C ω x)
        ∂(ρ ω).tilted (fun x => u (√t * A ω x + √(1 - t) * C ω x)) ∂P) t := by
  obtain ⟨δ, hδ, hδt⟩ := exists_Ioo_nhds_bound ht
  have hI {s : ℝ} (hs : s ∈ Ioo (t - δ) (t + δ)) : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨hδ.trans_le (hδt s hs).1, by linarith [(hδt s hs).2]⟩
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD 0)
  have hmt := eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hm
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t - δ) (t + δ))
    (bound := fun ω => D₁ / (2 * √δ) * b ω) (F' := fun s ω => ∫ x,
      (A ω x / (2 * √s) - C ω x / (2 * √(1 - s))) * deriv u (√s * A ω x + √(1 - s) * C ω x)
      ∂(ρ ω).tilted (fun x => u (√s * A ω x + √(1 - s) * C ω x)))
    (Ioo_mem_nhds (by linarith) (by linarith))
    hmt hi (aestronglyMeasurable_of_hasDerivAt_param_of_eventually
      (ae_of_all _ fun ω => hasDerivAt_log_integral_exp_sqrt_path hu hB hD (hA ω) (hC ω) ht) hmt)
    (ae_of_all _ fun ω s hs => ?_) (hb.const_mul _) (ae_of_all _ fun ω s hs =>
      hasDerivAt_log_integral_exp_sqrt_path hu hB hD (hA ω) (hC ω) (hI hs))
  have hSm : Measurable fun x => u (√s * A ω x + √(1 - s) * C ω x) :=
    hu.continuous.measurable.comp (((hAm ω).const_mul _).add ((hCm ω).const_mul _))
  have hint : Integrable (fun x => |A ω x| + |C ω x|)
      ((ρ ω).tilted fun x => u (√s * A ω x + √(1 - s) * C ω x)) :=
    integrable_tilted_of_ae_le hSm.aemeasurable (ae_of_all _ fun _ => hB _)
      ((hA ω).abs.add (hC ω).abs)
  refine (norm_integral_le_of_norm_le (hint.const_mul (D₁ / (2 * √δ)))
    (ae_of_all _ fun x => ?_)).trans ?_
  · rw [norm_mul]
    refine (mul_le_mul (abs_div_two_sqrt_sub_le hδ (hδt s hs).1 (hδt s hs).2) (hD _)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hbd s (hI hs) ω) (by positivity)

end MeasureTheory
