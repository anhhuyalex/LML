/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAverageContinuity
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo

/-!
# Random log-partition functions along a square-root path

Let `ρ ω` be random probability measures, `A ω` and `C ω` integrable functions, and `u` a
function which is bounded above and has a bounded derivative. Consider
`φ t = 𝔼 log ∫ exp (u (√t A + √(1 - t) C)) dρ`. This is the interpolation of the cavity method,
where `ρ` is a Gibbs measure and `A`, `C` are Gaussian fields.

## Main results

* `MeasureTheory.abs_log_integral_exp_le_integral_abs`: `|log ∫ exp f| ≤ ∫ |f|` for `f ≤ 0` and a
  probability measure.
* `MeasureTheory.continuousOn_integral_log_integral_exp_sqrt_path`: `φ` is continuous on `[0, 1]`,
  if the log-partition functions have an integrable bound.
* `MeasureTheory.integrable_and_hasDerivAt_integral_log_integral_exp_sqrt_path`: the derivative of
  `φ` on `(0, 1)`, if the tilted averages of `|A| + |C|` have an integrable bound.
-/

public section

open Filter Topology Set

namespace MeasureTheory

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- For `f ≤ 0` and a probability measure, the logarithm of `∫ exp f` is at most `∫ |f|` in
absolute value. The bound from below is Jensen's inequality. -/
theorem abs_log_integral_exp_le_integral_abs {ρ : Measure α} [IsProbabilityMeasure ρ] {f : α → ℝ}
    (hf : Integrable f ρ) (hf0 : ∀ᵐ x ∂ρ, f x ≤ 0) :
    |Real.log (∫ x, Real.exp (f x) ∂ρ)| ≤ ∫ x, |f x| ∂ρ := by
  have he : Integrable (fun x => Real.exp (f x)) ρ := integrable_exp_of_ae_le hf.aemeasurable hf0
  have h1 : ∫ x, Real.exp (f x) ∂ρ ≤ 1 := (integral_mono_ae he (integrable_const 1)
    (hf0.mono fun x hx => Real.exp_le_one_iff.2 hx)).trans_eq (by simp)
  rw [abs_of_nonpos (Real.log_nonpos (integral_exp_pos he).le h1), neg_le]
  exact (neg_le_of_abs_le abs_integral_le_integral_abs).trans (integral_le_log_integral_exp hf he)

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
      Real.log (∫ x, Real.exp (u (√t * A ω x + √(1 - t) * C ω x)) ∂ρ ω)) P)
    (hm' : AEStronglyMeasurable (fun ω => ∫ x, (A ω x / (2 * √t) - C ω x / (2 * √(1 - t))) *
      deriv u (√t * A ω x + √(1 - t) * C ω x)
      ∂(ρ ω).tilted (fun x => u (√t * A ω x + √(1 - t) * C ω x))) P) :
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
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t - δ) (t + δ))
    (bound := fun ω => D₁ / (2 * √δ) * b ω) (F' := fun s ω => ∫ x,
      (A ω x / (2 * √s) - C ω x / (2 * √(1 - s))) * deriv u (√s * A ω x + √(1 - s) * C ω x)
      ∂(ρ ω).tilted (fun x => u (√s * A ω x + √(1 - s) * C ω x)))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hm) hi hm'
    (ae_of_all _ fun ω s hs => ?_) (hb.const_mul _) (ae_of_all _ fun ω s hs =>
      hasDerivAt_log_integral_exp_sqrt_path hu hB hD (hAm ω) (hCm ω) (hA ω) (hC ω) (hI hs))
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
